use crate::contract::json::{AnyItem, JsonProperty, get_std_contracts_from_json};
use crate::util::mir_scan::get_fn_safety;
use rustc_hir::{
    Expr, ExprKind, Safety,
    def::DefKind,
    def_id::{CRATE_DEF_ID, DefId, LOCAL_CRATE, LocalDefId},
    intravisit::{self, Visitor},
};
use rustc_middle::ty::{TyCtxt, TyKind};
use rustc_span::sym;
use std::{
    collections::{BTreeMap, HashMap},
    env,
};

use super::{
    Api, ApiDoc, Call, CrateReport, ItemReference, NavigationItem, ScopeDoc, Text, docs,
    source::Sources,
};

pub(super) fn collect(tcx: TyCtxt<'_>) -> CrateReport {
    let visibility = tcx.effective_visibilities(());
    let mut apis = HashMap::new();
    let mut scopes = BTreeMap::new();
    let sources = Sources::new(tcx);
    for owner in tcx.hir_crate_items(()).owners() {
        let local = owner.def_id;
        let def_id = local.to_def_id();
        let Some(is_unsafe) = api_safety(tcx, def_id) else {
            continue;
        };
        // The trait declaration owns the contract of an implemented trait method.
        let public_api = visibility.is_exported(local) && declaration(tcx, def_id) == def_id;
        if public_api {
            apis.insert(local, api(&sources, def_id, is_unsafe, true, &mut scopes));
        }
    }

    let mut collector = Calls {
        sources,
        callee_ids: HashMap::new(),
        callees: Vec::new(),
        calls: Vec::new(),
    };
    for owner in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(owner) else {
            continue;
        };
        collector.visit_body(body);
        if collector.calls.is_empty() {
            continue;
        }
        let caller = enclosing_item(tcx, owner);
        apis.entry(caller)
            .or_insert_with(|| {
                let id = caller.to_def_id();
                api(
                    &collector.sources,
                    id,
                    api_safety(tcx, id).unwrap_or(false),
                    false,
                    &mut scopes,
                )
            })
            .calls
            .append(&mut collector.calls);
    }
    for &id in collector.callee_ids.keys() {
        if let Some(local) = id.as_local() {
            apis.entry(local)
                .or_insert_with(|| api(&collector.sources, id, true, false, &mut scopes));
        }
    }
    let mut apis: Vec<_> = apis.into_values().collect();
    apis.sort_by(|left, right| {
        let position = |api: &Api| api.item.location.as_ref().map(|loc| (loc.line, loc.column));
        left.item
            .path
            .cmp(&right.item.path)
            .then_with(|| position(left).cmp(&position(right)))
    });

    let crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
    let package = env::var("CARGO_PKG_NAME").unwrap_or_else(|_| crate_name.clone());
    let mut features: Vec<_> = tcx
        .sess
        .config
        .iter()
        .filter_map(|(name, value)| {
            (*name == sym::feature)
                .then(|| value.map(|feature| feature.to_string()))
                .flatten()
        })
        .collect();
    features.sort_unstable();
    CrateReport {
        package,
        crate_name,
        target: tcx.sess.opts.target_triple.to_string(),
        crate_types: tcx
            .crate_types()
            .iter()
            .map(|kind| format!("{kind:?}"))
            .collect(),
        features,
        documentation: docs::render(
            docs::read(tcx, CRATE_DEF_ID.to_def_id())
                .as_deref()
                .unwrap_or_default(),
        ),
        scopes,
        apis,
        callees: collector.callees,
    }
}

fn api_safety(tcx: TyCtxt<'_>, id: DefId) -> Option<bool> {
    let safety = match tcx.def_kind(id) {
        DefKind::Fn | DefKind::AssocFn => get_fn_safety(tcx, id),
        DefKind::Trait => tcx.trait_def(id).safety,
        _ => return None,
    };
    Some(safety == Safety::Unsafe)
}

fn declaration(tcx: TyCtxt<'_>, id: DefId) -> DefId {
    tcx.opt_associated_item(id)
        .and_then(|item| item.trait_item_def_id())
        .unwrap_or(id)
}

fn enclosing_item(tcx: TyCtxt<'_>, mut id: LocalDefId) -> LocalDefId {
    while matches!(tcx.def_kind(id), DefKind::Closure | DefKind::AnonConst) {
        let Some(parent) = tcx.opt_parent(id.to_def_id()).and_then(DefId::as_local) else {
            break;
        };
        id = parent;
    }
    id
}

fn api(
    sources: &Sources<'_>,
    id: DefId,
    is_unsafe: bool,
    public_api: bool,
    scopes: &mut BTreeMap<String, ScopeDoc>,
) -> Api {
    let tcx = sources.tcx;
    let origin = declaration(tcx, id);
    let origin_doc = docs::read(tcx, origin);
    let own_doc = (origin != id).then(|| docs::read(tcx, id)).flatten();
    Api {
        item: api_doc(sources, id, origin, origin_doc.as_deref()),
        parents: parents(sources, id, scopes),
        documentation: docs::render(
            own_doc
                .as_deref()
                .or(origin_doc.as_deref())
                .unwrap_or_default(),
        ),
        trait_documentation: own_doc
            .and(origin_doc)
            .map(|markdown| docs::render(&markdown)),
        is_unsafe,
        public_api,
        calls: Vec::new(),
    }
}

fn parents(
    sources: &Sources<'_>,
    id: DefId,
    scopes: &mut BTreeMap<String, ScopeDoc>,
) -> Vec<NavigationItem> {
    let tcx = sources.tcx;
    let mut parents = Vec::new();
    let mut item = id;
    while let Some(parent) = tcx.opt_parent(item) {
        if parent.is_crate_root() {
            break;
        }
        let mut scope = parent;
        if let DefKind::Impl { of_trait } = tcx.def_kind(parent)
            && let Some(adt) = tcx.type_of(parent).skip_binder().ty_adt_def()
            && adt.did().is_local()
        {
            if of_trait {
                parents.push(scope_item(sources, parent, scopes));
            }
            scope = adt.did();
        }
        parents.push(scope_item(sources, scope, scopes));
        item = scope;
    }
    parents.reverse();
    parents
}

fn scope_item(
    sources: &Sources<'_>,
    id: DefId,
    scopes: &mut BTreeMap<String, ScopeDoc>,
) -> NavigationItem {
    let tcx = sources.tcx;
    let navigation = navigation(tcx, id);
    scopes.entry(navigation.key.clone()).or_insert_with(|| {
        let span = tcx.def_span(id);
        ScopeDoc {
            signature: source_signature(tcx, id).unwrap_or_default(),
            location: sources.location(span.source_callsite()),
            documentation: docs::render(docs::read(tcx, id).as_deref().unwrap_or_default()),
        }
    });
    navigation
}

fn item_key(tcx: TyCtxt<'_>, id: DefId) -> String {
    let hash = tcx.def_path_hash(id);
    format!(
        "{:016x}{:016x}",
        hash.stable_crate_id().as_u64(),
        hash.local_hash().as_u64()
    )
}

fn navigation(tcx: TyCtxt<'_>, id: DefId) -> NavigationItem {
    let kind = tcx.def_kind(id);
    let name = match kind {
        DefKind::Impl { of_trait: true } => {
            let trait_id = tcx.impl_trait_ref(id).skip_binder().def_id;
            format!("impl {}", tcx.item_name(trait_id))
        }
        DefKind::Impl { of_trait: false } => {
            format!("impl {}", tcx.type_of(id).skip_binder())
        }
        DefKind::ForeignMod => "extern block".to_owned(),
        _ => tcx
            .opt_item_name(id)
            .map_or_else(|| tcx.def_path_str(id), |name| name.to_string()),
    };
    NavigationItem {
        key: item_key(tcx, id),
        name,
        kind: tcx.def_kind_descr(kind, id).to_owned(),
    }
}

fn source_signature(tcx: TyCtxt<'_>, id: DefId) -> Option<String> {
    let span = tcx.def_span(id);
    if !id.is_local() || span.is_dummy() || span.from_expansion() {
        return None;
    }
    // rustc's definition span usually covers the declaration, including function parameters.
    // A module defined in a different file has no equivalent source header span.
    if matches!(tcx.def_kind(id), DefKind::Mod | DefKind::ForeignMod) {
        return None;
    }
    let signature = tcx.sess.source_map().span_to_snippet(span).ok()?;
    // Keep multiline signatures in source order without their surrounding item indentation.
    let mut lines = signature.trim_end().lines();
    let first = lines.next()?;
    let trailing: Vec<_> = lines.collect();
    let indent = trailing
        .iter()
        .filter(|line| !line.trim().is_empty())
        .map(|line| line.len() - line.trim_start_matches([' ', '\t']).len())
        .min()
        .unwrap_or_default();
    let mut result = first.to_owned();
    for line in trailing {
        result.push('\n');
        result.push_str(if line.trim().is_empty() {
            ""
        } else {
            &line[indent..]
        });
    }
    Some(result)
}

fn api_doc(sources: &Sources<'_>, id: DefId, origin: DefId, markdown: Option<&str>) -> ApiDoc {
    let tcx = sources.tcx;
    let safety = docs::safety_section(markdown, origin.is_local());
    let contract = if matches!(safety, Text::Unavailable | Text::Missing)
        && matches!(tcx.crate_name(id.krate).as_str(), "core" | "alloc" | "std")
    {
        get_std_contracts_from_json(tcx, id)
            .unwrap_or_default()
            .iter()
            .map(contract_text)
            .collect()
    } else {
        Vec::new()
    };
    let kind = tcx.def_kind(id);
    let foreign_declaration = kind == DefKind::Fn
        && tcx
            .opt_parent(id)
            .is_some_and(|parent| tcx.def_kind(parent) == DefKind::ForeignMod);
    let signature = match source_signature(tcx, id) {
        Some(source) if foreign_declaration => {
            // In an extern block, a bare fn declaration is implicitly unsafe.
            let abi = tcx.fn_sig(id).skip_binder().abi();
            let mut signature = format!("unsafe extern {abi} {{\n");
            for line in source.lines() {
                signature.push_str("    ");
                signature.push_str(line);
                signature.push('\n');
            }
            signature.push('}');
            signature
        }
        Some(source) => source,
        None => match kind {
            DefKind::Fn | DefKind::AssocFn => tcx.fn_sig(id).skip_binder().to_string(),
            DefKind::Trait if tcx.trait_def(id).safety == Safety::Unsafe => {
                format!("unsafe trait {}", tcx.item_name(id))
            }
            DefKind::Trait => format!("trait {}", tcx.item_name(id)),
            _ => String::new(),
        },
    };
    ApiDoc {
        navigation: navigation(tcx, id),
        path: tcx.def_path_str(id),
        signature,
        foreign_declaration,
        location: sources.location(tcx.def_span(id).source_callsite()),
        inherited_from: (origin != id).then(|| ItemReference {
            key: item_key(tcx, origin),
            path: tcx.def_path_str(origin),
        }),
        safety,
        contract,
    }
}

fn contract_text(entry: &JsonProperty) -> String {
    if let Some(alternatives) = &entry.any {
        return alternatives
            .iter()
            .map(|item| match item {
                AnyItem::Single(property) => contract_text(property),
                AnyItem::And(properties) => {
                    let text = properties
                        .iter()
                        .map(contract_text)
                        .collect::<Vec<_>>()
                        .join(" and ");
                    format!("({text})")
                }
            })
            .collect::<Vec<_>>()
            .join(" or ");
    }
    format!("{}({})", entry.tag, entry.args.join(", "))
}

struct Calls<'tcx> {
    sources: Sources<'tcx>,
    callee_ids: HashMap<DefId, usize>,
    callees: Vec<ApiDoc>,
    calls: Vec<Call>,
}

impl<'tcx> Visitor<'tcx> for Calls<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        let tcx = self.sources.tcx;
        let direct = match expr.kind {
            ExprKind::Call(callee, _) => {
                let types = tcx.typeck(expr.hir_id.owner.def_id);
                match types.expr_ty(callee).kind() {
                    TyKind::FnDef(id, _) if get_fn_safety(tcx, *id) == Safety::Unsafe => {
                        Some(Some(*id))
                    }
                    TyKind::FnPtr(_, header) if header.safety() == Safety::Unsafe => Some(None),
                    _ => None,
                }
            }
            ExprKind::MethodCall(..) => tcx
                .typeck(expr.hir_id.owner.def_id)
                .type_dependent_def_id(expr.hir_id)
                .filter(|id| get_fn_safety(tcx, *id) == Safety::Unsafe)
                .map(Some),
            _ => None,
        };
        if let Some(callee) = direct {
            let callee = callee.map(|id| {
                *self.callee_ids.entry(id).or_insert_with(|| {
                    let index = self.callees.len();
                    let origin = declaration(tcx, id);
                    let markdown = docs::read(tcx, origin);
                    self.callees
                        .push(api_doc(&self.sources, id, origin, markdown.as_deref()));
                    index
                })
            });
            self.calls.push(self.sources.call(expr, callee));
        }
        intravisit::walk_expr(self, expr);
    }
}
