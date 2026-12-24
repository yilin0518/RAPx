use crate::{
    agent::{
        hazards::{analyze_mir_hazards, build_canonical_slots_with_obligations},
        model::{
            ApiSafetyContext, BatchIndex, BatchIndexEntry, BoundOperand, DocInfo, FieldFingerprint,
            GuardConditionInfo, InventoryEntry, InventoryReport, InventorySummary, MirSiteInfo,
            ParamInfo, ParentTraitContext, QueryReport, SiblingInfo, TraitMethodSummary,
            TypeFingerprint,
        },
        spec::AgentSafetySpec,
        stage2,
        ub_rules,
    },
    analysis::safety_flow::root::{function_has_trait_ensurance, hir_contains_unsafe},
    audit::safety_doc::{
        collector::{ParsedSafetyDoc, parse_safety_doc},
        model::{DocStatus, UnsafeApiKind, VisibilityKind},
    },
    compat,
    util::{
        fn_info::{get_cons, get_muts},
        name::{parse_signature, public_def_path},
        source::get_adt_name,
    },
};
use rustc_hir::{
    BodyId, ImplItem, ImplItemKind, Item, ItemKind, Safety, TraitFn, TraitItem, TraitItemKind,
    def::DefKind,
    def_id::{DefId, LOCAL_CRATE, LocalDefId},
    intravisit::{Visitor, walk_impl_item, walk_item, walk_trait_item},
};
use rustc_middle::{
    hir::nested_filter,
    ty::{Ty, TyCtxt, TyKind, TypeVisitableExt},
};
use rustc_span::Span;
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    fs,
    path::Path,
};

#[derive(Debug, Clone)]
pub struct CollectedItem {
    pub local_id: LocalDefId,
    pub def_id: DefId,
    pub def_path: String,
    pub public_path: String,
    pub symbol_name: String,
    pub module_path: String,
    pub owner_type: Option<String>,
    pub kind_label: String,
    pub visibility: VisibilityKind,
    pub is_unsafe_api: bool,
    pub has_unsafe_block: bool,
    pub doc_status: DocStatus,
    pub parsed_doc: ParsedSafetyDoc,
    pub docs: Vec<String>,
    pub location: String,
    pub signature: String,
    pub sibling_group: String,
}

/// Extract the safety section body from doc lines (supporting `# Safety`, `## Safety`,
/// other Markdown heading levels, standalone labels, and unheaded prose containing `safety`).
pub fn extract_safety_section(docs: &[String]) -> Option<String> {
    parse_safety_doc(docs).section
}

fn doc_status_str(status: DocStatus) -> &'static str {
    match status {
        DocStatus::HasSafetyDoc => "has_safety_doc",
        DocStatus::DocWithoutSafety => "doc_without_safety",
        DocStatus::NoDoc => "no_doc",
    }
}

struct AgentItemVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    crate_name: String,
    include_safe_unsafe: bool,
    items: Vec<CollectedItem>,
}

impl<'tcx> AgentItemVisitor<'tcx> {
    fn new(tcx: TyCtxt<'tcx>, include_safe_unsafe: bool) -> Self {
        let crate_name = tcx.crate_name(LOCAL_CRATE).as_str().to_string();
        Self {
            tcx,
            crate_name,
            include_safe_unsafe,
            items: Vec::new(),
        }
    }

    fn is_external_macro(&self, span: Span) -> bool {
        span.in_external_macro(self.tcx.sess.source_map())
    }

    fn item_visibility(&self, local_id: LocalDefId) -> VisibilityKind {
        let vis = self.tcx.effective_visibilities(());
        if vis.is_directly_public(local_id) || vis.is_exported(local_id) {
            VisibilityKind::Public
        } else {
            VisibilityKind::Private
        }
    }

    fn module_path(&self, local_id: LocalDefId) -> String {
        let mod_def_id = self.tcx.parent_module_from_def_id(local_id).to_def_id();
        if mod_def_id.is_crate_root() {
            self.crate_name.clone()
        } else {
            let path = self.tcx.def_path_str(mod_def_id);
            if path.is_empty() {
                self.crate_name.clone()
            } else {
                format!("{}::{}", self.crate_name, path)
            }
        }
    }

    fn format_location(&self, span: Span) -> String {
        let sm = self.tcx.sess.source_map();
        let loc = sm.lookup_char_pos(span.source_callsite().lo());
        let file = loc.file.name.prefer_remapped_unconditionally().to_string();
        format!("{}:{}", file, loc.line)
    }

    fn format_signature(&self, def_id: DefId, kind_label: &str) -> String {
        match self.tcx.def_kind(def_id) {
            DefKind::Fn | DefKind::AssocFn => {
                let sig = self.tcx.fn_sig(def_id).instantiate_identity().skip_binder();
                let (names, _) = parse_signature(self.tcx, def_id);
                let inputs = sig.inputs();
                let params: Vec<String> = inputs
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| {
                        let name = names.get(i).filter(|n| !n.is_empty()).map(String::as_str).unwrap_or("_");
                        format!("{name}: {ty}")
                    })
                    .collect();
                let safety = if sig.safety() == Safety::Unsafe { "unsafe " } else { "" };
                let constness = if self.tcx.is_const_fn(def_id) { "const " } else { "" };
                let symbol = self
                    .tcx
                    .opt_item_name(def_id)
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| self.tcx.def_path_str(def_id));
                let ret = sig.output();
                if ret.is_unit() {
                    format!("{constness}{safety}fn {symbol}({})", params.join(", "))
                } else {
                    format!("{constness}{safety}fn {symbol}({}) -> {ret}", params.join(", "))
                }
            }
            _ => {
                let symbol = self
                    .tcx
                    .opt_item_name(def_id)
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| self.tcx.def_path_str(def_id));
                format!("{kind_label} {symbol}")
            }
        }
    }

    fn record(
        &mut self,
        local_id: LocalDefId,
        span: Span,
        kind_label: &str,
        is_unsafe_api: bool,
        has_unsafe_block: bool,
    ) {
        if self.is_external_macro(span) {
            return;
        }
        let def_id = local_id.to_def_id();
        let docs = compat::doc_strings(self.tcx, def_id);
        let parsed_doc = parse_safety_doc(&docs);
        let doc_status = parsed_doc.status;
        let def_path = self.tcx.def_path_str(def_id);
        let public_path = public_def_path(self.tcx, def_id);
        let symbol_name = self
            .tcx
            .opt_item_name(def_id)
            .map(|s| s.to_string())
            .unwrap_or_else(|| def_path.clone());
        let module_path = self.module_path(local_id);
        let raw_owner = get_adt_name(self.tcx, def_id);
        let owner_type = if raw_owner == "Free_Functions" {
            None
        } else {
            Some(raw_owner)
        };
        let sibling_group = match &owner_type {
            Some(ty) => format!("{module_path}::{ty}"),
            None => module_path.clone(),
        };
        let visibility = self.item_visibility(local_id);
        let location = self.format_location(span);
        let signature = self.format_signature(def_id, kind_label);

        self.items.push(CollectedItem {
            local_id,
            def_id,
            def_path,
            public_path,
            symbol_name,
            module_path,
            owner_type,
            kind_label: kind_label.to_string(),
            visibility,
            is_unsafe_api,
            has_unsafe_block,
            doc_status,
            parsed_doc,
            docs,
            location,
            signature,
            sibling_group,
        });
    }

    fn body_has_unsafe(&self, body_id: BodyId) -> bool {
        hir_contains_unsafe(self.tcx, body_id)
    }
}

impl<'tcx> Visitor<'tcx> for AgentItemVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        let local_id = item.owner_id.def_id;
        match &item.kind {
            ItemKind::Fn { sig, body, .. } => {
                if sig.header.is_unsafe() {
                    let has_ub = self.body_has_unsafe(*body);
                    self.record(local_id, item.span, UnsafeApiKind::UnsafeFn.label(), true, has_ub);
                } else if self.include_safe_unsafe && self.body_has_unsafe(*body) {
                    self.record(local_id, item.span, "safe fn (with unsafe)", false, true);
                }
            }
            ItemKind::Trait { safety, .. } if matches!(safety, Safety::Unsafe) => {
                self.record(local_id, item.span, UnsafeApiKind::UnsafeTrait.label(), true, false);
            }
            _ => {}
        }
        walk_item(self, item);
    }

    fn visit_trait_item(&mut self, trait_item: &'tcx TraitItem<'tcx>) {
        if let TraitItemKind::Fn(sig, trait_fn) = &trait_item.kind {
            let local_id = trait_item.owner_id.def_id;
            let has_ub = match trait_fn {
                TraitFn::Provided(body_id) => self.body_has_unsafe(*body_id),
                TraitFn::Required(_) => false,
            };
            if sig.header.is_unsafe() {
                self.record(
                    local_id,
                    trait_item.span,
                    UnsafeApiKind::UnsafeTraitFn.label(),
                    true,
                    has_ub,
                );
            } else if self.include_safe_unsafe && has_ub {
                self.record(
                    local_id,
                    trait_item.span,
                    "safe trait fn (with unsafe)",
                    false,
                    true,
                );
            }
        }
        walk_trait_item(self, trait_item);
    }

    fn visit_impl_item(&mut self, impl_item: &'tcx ImplItem<'tcx>) {
        if let ImplItemKind::Fn(sig, body_id) = &impl_item.kind {
            let local_id = impl_item.owner_id.def_id;
            let parent_impl_id = self.tcx.local_parent(local_id);
            let parent_item = self.tcx.hir_expect_item(parent_impl_id);
            let is_trait_impl = matches!(
                &parent_item.kind,
                ItemKind::Impl(impl_block) if impl_block.of_trait.is_some()
            );
            let has_ub = self.body_has_unsafe(*body_id);
            if sig.header.is_unsafe() && !is_trait_impl {
                self.record(
                    local_id,
                    impl_item.span,
                    UnsafeApiKind::UnsafeMethod.label(),
                    true,
                    has_ub,
                );
            } else if self.include_safe_unsafe && has_ub {
                let label = if is_trait_impl {
                    "trait impl method (with unsafe)"
                } else {
                    "safe method (with unsafe)"
                };
                self.record(local_id, impl_item.span, label, false, true);
            }
        }
        walk_impl_item(self, impl_item);
    }
}

/// Collect all relevant items in the local crate.
pub fn collect_items<'tcx>(tcx: TyCtxt<'tcx>, include_safe_unsafe: bool) -> Vec<CollectedItem> {
    let mut visitor = AgentItemVisitor::new(tcx, include_safe_unsafe);
    tcx.hir_visit_all_item_likes_in_crate(&mut visitor);
    visitor.items
}

fn filter_items<'a>(
    items: &'a [CollectedItem],
    pub_only: bool,
    missing_only: bool,
    module_filter: Option<&str>,
) -> Vec<&'a CollectedItem> {
    items
        .iter()
        .filter(|it| !pub_only || it.visibility == VisibilityKind::Public)
        .filter(|it| !missing_only || !matches!(it.doc_status, DocStatus::HasSafetyDoc))
        .filter(|it| match module_filter {
            None => true,
            Some(spec_str) => {
                let mut includes = Vec::new();
                let mut excludes = Vec::new();
                for raw in spec_str.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    if let Some(ex) = raw.strip_prefix('!') {
                        excludes.push(ex);
                    } else {
                        includes.push(raw);
                    }
                }
                let matches_include = includes.is_empty()
                    || includes
                        .iter()
                        .any(|m| it.module_path.contains(m) || it.def_path.contains(m));
                let matches_exclude = excludes
                    .iter()
                    .any(|m| it.module_path.contains(m) || it.def_path.contains(m));
                matches_include && !matches_exclude
            }
        })
        .collect()
}

pub fn build_inventory(
    tcx: TyCtxt<'_>,
    pub_only: bool,
    missing_only: bool,
    include_safe_unsafe: bool,
    module_filter: Option<&str>,
) -> InventoryReport {
    let crate_name = tcx.crate_name(LOCAL_CRATE).as_str().to_string();
    let all = collect_items(tcx, include_safe_unsafe);
    let filtered = filter_items(&all, pub_only, missing_only, module_filter);

    let mut summary = InventorySummary::default();
    let mut sibling_groups: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut apis = Vec::with_capacity(filtered.len());

    for it in filtered {
        summary.total += 1;
        match it.visibility {
            VisibilityKind::Public => summary.public += 1,
            VisibilityKind::Private => summary.private += 1,
        }
        if it.is_unsafe_api {
            summary.unsafe_apis += 1;
        } else {
            summary.safe_with_unsafe_block += 1;
        }
        match it.doc_status {
            DocStatus::HasSafetyDoc => summary.has_safety_doc += 1,
            DocStatus::DocWithoutSafety => summary.doc_without_safety += 1,
            DocStatus::NoDoc => summary.no_doc += 1,
        }
        if it.parsed_doc.format_warning.is_some() {
            summary.non_standard_safety_heading += 1;
        }
        sibling_groups
            .entry(it.sibling_group.clone())
            .or_default()
            .push(it.def_path.clone());

        apis.push(InventoryEntry {
            def_path: it.def_path.clone(),
            public_path: it.public_path.clone(),
            symbol_name: it.symbol_name.clone(),
            module_path: it.module_path.clone(),
            owner_type: it.owner_type.clone(),
            kind: it.kind_label.clone(),
            visibility: it.visibility.label().to_string(),
            is_unsafe_api: it.is_unsafe_api,
            has_unsafe_block: it.has_unsafe_block,
            doc_status: doc_status_str(it.doc_status).to_string(),
            safety_heading: it.parsed_doc.heading.clone(),
            safety_heading_format_warning: it.parsed_doc.format_warning.clone(),
            location: it.location.clone(),
            signature: it.signature.clone(),
            sibling_group: it.sibling_group.clone(),
        });
    }

    InventoryReport {
        crate_name,
        summary,
        apis,
        sibling_groups,
    }
}

fn classify_wrapper_tags<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Vec<String> {
    let mut tags = BTreeSet::new();
    classify_wrapper_tags_rec(tcx, ty, 0, &mut tags);
    tags.into_iter().collect()
}

fn classify_wrapper_tags_rec<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    depth: usize,
    tags: &mut BTreeSet<String>,
) {
    if depth > 2 {
        return;
    }
    match ty.kind() {
        TyKind::RawPtr(inner, mutbl) => {
            if mutbl.is_mut() {
                tags.insert("raw_ptr_mut".to_string());
            } else {
                tags.insert("raw_ptr_const".to_string());
            }
            classify_wrapper_tags_rec(tcx, *inner, depth + 1, tags);
        }
        TyKind::Ref(_, inner, mutbl) => {
            if depth == 0 {
                if mutbl.is_mut() {
                    tags.insert("mut_ref".to_string());
                } else {
                    tags.insert("shared_ref".to_string());
                }
            }
            if matches!(inner.kind(), TyKind::Slice(_) | TyKind::Str) {
                tags.insert("slice".to_string());
            }
            classify_wrapper_tags_rec(tcx, *inner, depth + 1, tags);
        }
        TyKind::Slice(_) | TyKind::Str => {
            tags.insert("slice".to_string());
        }
        TyKind::Adt(adt, args) => {
            let path = tcx.def_path_str(adt.did());
            if path.ends_with("NonNull") || path.contains("::NonNull") {
                tags.insert("non_null".to_string());
            }
            if path.ends_with("Unique") || path.contains("::Unique") {
                tags.insert("unique".to_string());
            }
            if path.ends_with("BoxRaw") || path.contains("::BoxRaw") {
                tags.insert("box_raw".to_string());
            }
            if path.ends_with("MaybeUninit") || path.contains("::MaybeUninit") {
                tags.insert("maybe_uninit".to_string());
            }
            if path.ends_with("UnsafeCell") || path.contains("::UnsafeCell") {
                tags.insert("unsafe_cell".to_string());
            }
            if path.ends_with("ManuallyDrop") || path.contains("::ManuallyDrop") {
                tags.insert("manually_drop".to_string());
            }
            if path.ends_with("PhantomData") || path.contains("::PhantomData") {
                tags.insert("phantom_data".to_string());
            }
            if path.ends_with("Layout") || path.contains("::Layout") {
                tags.insert("alloc_layout".to_string());
            }
            if adt.is_union() {
                tags.insert("union".to_string());
            }
            for inner_ty in args.types() {
                classify_wrapper_tags_rec(tcx, inner_ty, depth + 1, tags);
            }
        }
        _ => {}
    }
}

fn collect_type_markers<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, depth: usize, markers: &mut BTreeSet<String>) {
    if depth > 3 {
        return;
    }
    match ty.kind() {
        TyKind::RawPtr(_, mutbl) => {
            markers.insert(if mutbl.is_mut() { "*mut".to_string() } else { "*const".to_string() });
        }
        TyKind::Adt(adt, args) => {
            let path = tcx.def_path_str(adt.did());
            for known in [
                "NonNull",
                "Unique",
                "BoxRaw",
                "UnsafeCell",
                "SyncUnsafeCell",
                "MaybeUninit",
                "ManuallyDrop",
                "PhantomData",
                "AtomicPtr",
                "AtomicUsize",
                "AtomicBool",
            ] {
                if path.ends_with(known) || path.contains(&format!("::{known}")) {
                    markers.insert(known.to_string());
                }
            }
            if adt.is_union() {
                markers.insert("union".to_string());
            }
            for inner_ty in args.types() {
                collect_type_markers(tcx, inner_ty, depth + 1, markers);
            }
            // Inspect one level into local wrapper structs
            if depth == 0 && adt.did().is_local() {
                for field in adt.all_fields() {
                    let fty = tcx.type_of(field.did).skip_binder();
                    collect_type_markers(tcx, fty, depth + 1, markers);
                }
            }
        }
        TyKind::Ref(_, inner, _) | TyKind::Slice(inner) | TyKind::Array(inner, _) => {
            collect_type_markers(tcx, *inner, depth + 1, markers);
        }
        TyKind::Tuple(elems) => {
            for e in elems.iter() {
                collect_type_markers(tcx, e, depth + 1, markers);
            }
        }
        _ => {}
    }
}

fn build_type_fingerprint<'tcx>(tcx: TyCtxt<'tcx>, adt_def_id: DefId, method_def_id: Option<DefId>) -> Option<TypeFingerprint> {
    if !matches!(
        tcx.def_kind(adt_def_id),
        DefKind::Struct | DefKind::Enum | DefKind::Union
    ) {
        return None;
    }
    let ty = tcx.type_of(adt_def_id).skip_binder();
    let TyKind::Adt(adt, _) = ty.kind() else {
        return None;
    };
    let adt_kind = if adt.is_struct() {
        "struct"
    } else if adt.is_union() {
        "union"
    } else {
        "enum"
    };

    let mut all_markers = BTreeSet::new();
    let mut fields = Vec::new();
    for field in adt.all_fields() {
        let fty = tcx.type_of(field.did).skip_binder();
        let mut fmarkers = BTreeSet::new();
        collect_type_markers(tcx, fty, 0, &mut fmarkers);
        all_markers.extend(fmarkers.iter().cloned());
        let vis = if tcx.visibility(field.did).is_public() {
            "pub"
        } else {
            "private"
        };
        fields.push(FieldFingerprint {
            name: field.name.to_string(),
            ty: fty.to_string(),
            visibility: vis.to_string(),
            markers: fmarkers.into_iter().collect(),
        });
    }

    let (constructors, mut_methods) = if let Some(m_id) = method_def_id {
        let cons = get_cons(tcx, m_id)
            .into_iter()
            .map(|id| tcx.def_path_str(id))
            .collect();
        let muts = get_muts(tcx, m_id)
            .into_iter()
            .map(|id| tcx.def_path_str(id))
            .collect();
        (cons, muts)
    } else {
        (Vec::new(), Vec::new())
    };

    Some(TypeFingerprint {
        type_name: tcx.def_path_str(adt_def_id),
        adt_kind: adt_kind.to_string(),
        fields,
        wrapper_markers: all_markers.into_iter().collect(),
        constructors,
        mut_methods,
    })
}

fn format_fn_signature<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> String {
    let sig = tcx.fn_sig(def_id).instantiate_identity().skip_binder();
    let (names, _) = parse_signature(tcx, def_id);
    let inputs = sig.inputs();
    let params: Vec<String> = inputs
        .iter()
        .enumerate()
        .map(|(i, ty)| {
            let name = names
                .get(i)
                .filter(|n| !n.is_empty())
                .map(String::as_str)
                .unwrap_or("_");
            format!("{name}: {ty}")
        })
        .collect();
    let safety = if sig.safety() == Safety::Unsafe {
        "unsafe "
    } else {
        ""
    };
    let constness = if tcx.is_const_fn(def_id) {
        "const "
    } else {
        ""
    };
    let symbol = tcx
        .opt_item_name(def_id)
        .map(|s| s.to_string())
        .unwrap_or_else(|| tcx.def_path_str(def_id));
    let ret = sig.output();
    if ret.is_unit() {
        format!("{constness}{safety}fn {symbol}({})", params.join(", "))
    } else {
        format!(
            "{constness}{safety}fn {symbol}({}) -> {ret}",
            params.join(", ")
        )
    }
}

fn build_parent_trait_context<'tcx>(
    tcx: TyCtxt<'tcx>,
    method_def_id: DefId,
    redact_doc: bool,
) -> Option<ParentTraitContext> {
    let assoc = tcx.opt_associated_item(method_def_id)?;
    let trait_did = assoc.trait_container(tcx)?;
    let trait_def_path = tcx.def_path_str(trait_did);
    let is_unsafe_trait = tcx.trait_def(trait_did).safety == Safety::Unsafe;
    let trait_docs = compat::doc_strings(tcx, trait_did);
    let trait_safety_section = extract_safety_section(&trait_docs);
    let joined_trait_doc = trait_docs.join("\n").trim().to_string();
    let trait_doc = if joined_trait_doc.is_empty() {
        None
    } else {
        Some(joined_trait_doc)
    };

    let mut trait_methods = Vec::new();
    for &item_did in tcx.associated_item_def_ids(trait_did) {
        if !matches!(tcx.def_kind(item_did), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        let sig = tcx.fn_sig(item_did).instantiate_identity().skip_binder();
        let is_unsafe = sig.safety() == Safety::Unsafe;
        let has_default_body = tcx.is_mir_available(item_did);
        let item_docs = compat::doc_strings(tcx, item_did);
        // Never leak the target method's own `# Safety` when `redact_doc` is active;
        // sibling methods on the same trait remain available as trait-level design context.
        let safety_section = if redact_doc && item_did == method_def_id {
            None
        } else {
            extract_safety_section(&item_docs)
        };
        let symbol_name = tcx
            .opt_item_name(item_did)
            .map(|s| s.to_string())
            .unwrap_or_else(|| tcx.def_path_str(item_did));
        trait_methods.push(TraitMethodSummary {
            def_path: tcx.def_path_str(item_did),
            symbol_name,
            signature: format_fn_signature(tcx, item_did),
            is_unsafe,
            has_default_body,
            safety_section,
        });
    }

    Some(ParentTraitContext {
        trait_def_path,
        is_unsafe_trait,
        trait_doc,
        trait_safety_section,
        trait_methods,
    })
}

fn ty_is_generic_or_unsized<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    if ty.has_param() {
        return true;
    }
    ty_contains_unsized_tail(tcx, ty, 0)
}

fn ty_contains_unsized_tail<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, depth: usize) -> bool {
    if depth > 4 {
        return false;
    }
    match ty.kind() {
        TyKind::Slice(_) | TyKind::Str | TyKind::Dynamic(..) | TyKind::Foreign(_) => true,
        TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => {
            ty_contains_unsized_tail(tcx, *inner, depth + 1)
        }
        TyKind::Adt(adt, args) if adt.is_struct() => adt.all_fields().last().is_some_and(|f| {
            let fty = f.ty(tcx, *args).skip_norm_wip();
            ty_contains_unsized_tail(tcx, fty, depth + 1)
        }),
        TyKind::Tuple(elems) => elems
            .last()
            .is_some_and(|last_ty| ty_contains_unsized_tail(tcx, *last_ty, depth + 1)),
        _ => false,
    }
}

fn unwrap_adt_def_id<'tcx>(ty: Ty<'tcx>) -> Option<DefId> {
    match ty.kind() {
        TyKind::Adt(adt, _) => Some(adt.did()),
        TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => unwrap_adt_def_id(*inner),
        _ => None,
    }
}

pub fn build_api_context<'tcx>(
    tcx: TyCtxt<'tcx>,
    item: &CollectedItem,
    all_items: &[CollectedItem],
    max_depth: usize,
    redact_doc: bool,
    spec: &AgentSafetySpec,
    stage2_cache: Option<&mut stage2::Stage2Cache>,
) -> ApiSafetyContext {
    let crate_name = tcx.crate_name(LOCAL_CRATE).as_str().to_string();
    let def_id = item.def_id;
    let is_fn_like = matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn);

    let (params, return_ty, is_const_fn) = if is_fn_like {
        let sig = tcx.fn_sig(def_id).instantiate_identity().skip_binder();
        let (names, _) = parse_signature(tcx, def_id);
        let p: Vec<ParamInfo> = sig
            .inputs()
            .iter()
            .enumerate()
            .map(|(idx, ty)| {
                let name = names
                    .get(idx)
                    .filter(|s| !s.is_empty())
                    .cloned()
                    .unwrap_or_else(|| format!("arg{idx}"));
                let wrapper_tags = classify_wrapper_tags(tcx, *ty);
                let is_generic_or_unsized = ty_is_generic_or_unsized(tcx, *ty);
                ParamInfo {
                    index: idx,
                    name,
                    ty: ty.to_string(),
                    wrapper_tags,
                    is_generic_or_unsized,
                }
            })
            .collect();
        (p, Some(sig.output().to_string()), tcx.is_const_fn(def_id))
    } else {
        (Vec::new(), None, false)
    };

    let in_unsafe_trait_impl = is_fn_like && function_has_trait_ensurance(tcx, def_id);
    let has_mir_body = is_fn_like && tcx.is_mir_available(def_id);
    let is_bodyless_trait_method = !has_mir_body && item.kind_label == "unsafe trait fn";
    let analysis_scope = if item.kind_label == "unsafe trait" {
        "trait_decl".to_string()
    } else if is_bodyless_trait_method {
        "bodyless_trait_method".to_string()
    } else if has_mir_body {
        "mir_analyzed".to_string()
    } else {
        "bodyless_intrinsic_or_decl".to_string()
    };
    let parent_trait_context = if is_bodyless_trait_method {
        build_parent_trait_context(tcx, def_id, redact_doc)
    } else {
        None
    };

    let doc = if redact_doc {
        DocInfo {
            status: doc_status_str(item.doc_status).to_string(),
            redacted: true,
            safety_section: None,
            safety_heading: None,
            safety_heading_format_warning: None,
            full_doc: None,
        }
    } else {
        let parsed_doc = &item.parsed_doc;
        let joined = item.docs.join("\n").trim().to_string();
        DocInfo {
            status: doc_status_str(item.doc_status).to_string(),
            redacted: false,
            safety_section: parsed_doc.section.clone(),
            safety_heading: parsed_doc.heading.clone(),
            safety_heading_format_warning: parsed_doc.format_warning.clone(),
            full_doc: if joined.is_empty() { None } else { Some(joined) },
        }
    };

    let root_param_names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
    let mut mir_res = if has_mir_body {
        analyze_mir_hazards(
            tcx,
            def_id,
            &root_param_names,
            is_const_fn,
            max_depth,
            redact_doc,
            spec,
            extract_safety_section,
        )
    } else {
        crate::agent::hazards::MirAnalysisResult {
            hazards: Vec::new(),
            guarded_obligations: Vec::new(),
            active_non_ub_notes: Vec::new(),
            unsafe_callees: Vec::new(),
            runtime_ub_checks: Default::default(),
            miri_scope: crate::agent::model::MiriScopeHint {
                miri_testable: true,
                blockers: Vec::new(),
            },
            body_def_ids: std::collections::HashMap::new(),
        }
    };

    // Synthesize item-level `C7.2_UnsafeTraitContract` for `unsafe trait` declarations.
    if item.kind_label == "unsafe trait"
        && let Some(rule) = spec.ub_rule("C7.2_UnsafeTraitContract")
    {
        let obl_id = format!("obl_{}", mir_res.guarded_obligations.len());
        mir_res.guarded_obligations.push(ub_rules::instantiate_obligation(
            obl_id,
            rule,
            MirSiteInfo {
                caller_def_path: item.def_path.clone(),
                depth: 0,
                bb: "trait_decl".to_string(),
                stmt_idx: 0,
                span: item.location.clone(),
                source_snippet: ub_rules::format_source_snippet(tcx, tcx.def_span(def_id))
                    .or_else(|| Some(item.signature.clone())),
                mir_syntax: item.signature.clone(),
            },
            GuardConditionInfo::default(),
            Vec::new(),
            "not_applicable",
            None,
            Vec::new(),
            Vec::new(),
            None,
            Some(false),
        ));
    }

    // Top-level self-binding ONLY for bodyless compiler intrinsics/declarations (NOT bodyless
    // `unsafe trait fn`, which lack an implementation and are handled via `parent_trait_context`
    // in Stage III rather than static MIR verification).
    if !has_mir_body
        && !is_bodyless_trait_method
        && item.is_unsafe_api
        && item.kind_label != "unsafe trait"
    {
        let intr_name = compat::intrinsic_symbol(tcx, Some(def_id)).map(|s| s.to_string());
        let self_matches = ub_rules::classify_callee_ub_rules(
            &item.public_path,
            &item.def_path,
            intr_name.as_deref(),
        );
        let bound_params: Vec<BoundOperand> = params
            .iter()
            .map(|p| BoundOperand {
                role: if p.name == "self" {
                    "receiver".to_string()
                } else {
                    format!("param_{}", p.index)
                },
                mir_expr: format!("_{}", p.index + 1),
                ty: p.ty.clone(),
                pointee_ty: None,
                entry_origin: format!("param:{}({})", p.index, p.name),
                wrapper_tags: p.wrapper_tags.clone(),
                layout: None,
            })
            .collect();
        for m in self_matches {
            if let Some(rule) = spec.ub_rule(m.rule_id) {
                let obl_id = format!("obl_{}", mir_res.guarded_obligations.len());
                mir_res.guarded_obligations.push(ub_rules::instantiate_obligation(
                    obl_id,
                    rule,
                    MirSiteInfo {
                        caller_def_path: item.def_path.clone(),
                        depth: 0,
                        bb: "decl_only".to_string(),
                        stmt_idx: 0,
                        span: item.location.clone(),
                        source_snippet: ub_rules::format_source_snippet(tcx, tcx.def_span(def_id))
                            .or_else(|| Some(item.signature.clone())),
                        mir_syntax: item.signature.clone(),
                    },
                    GuardConditionInfo::default(),
                    bound_params.clone(),
                    "generic_or_unknown",
                    m.predicate_override,
                    Vec::new(),
                    Vec::new(),
                    m.slot_override,
                    None,
                ));
            }
        }
    }

    // Collect TypeFingerprints for Self ADT + local ADT params
    let mut type_fingerprints = Vec::new();
    let mut seen_adts = HashSet::new();
    let mut self_adt_id: Option<DefId> = None;
    if is_fn_like {
        if let Some(assoc_item) = tcx.opt_associated_item(def_id)
            && let Some(impl_id) = assoc_item.impl_container(tcx)
            && let Some(self_adt) = unwrap_adt_def_id(tcx.type_of(impl_id).skip_binder())
        {
            self_adt_id = Some(self_adt);
            if seen_adts.insert(self_adt)
                && let Some(fp) = build_type_fingerprint(tcx, self_adt, Some(def_id))
            {
                type_fingerprints.push(fp);
            }
        }
        let sig = tcx.fn_sig(def_id).instantiate_identity().skip_binder();
        for pty in sig.inputs() {
            if let Some(adt_id) = unwrap_adt_def_id(*pty)
                && adt_id.is_local()
                && seen_adts.insert(adt_id)
                && let Some(fp) = build_type_fingerprint(tcx, adt_id, None)
            {
                type_fingerprints.push(fp);
            }
        }
    }

    // Fallback: any Miri-testable unsafe function/method with a MIR body that produced
    // 0 direct UB obligations (e.g., `set_len`, `new_unchecked`, `as_mut_vec`,
    // `Pin::new_unchecked`, or pure-scalar invariant constructors) is bound to
    // `C7.1_TypeSafetyInvariant` rather than leaving its contract empty.
    let should_fallback_type_invariant =
        item.is_unsafe_api && has_mir_body && mir_res.miri_scope.miri_testable;
    if should_fallback_type_invariant && mir_res.guarded_obligations.is_empty() {
        if mir_res.hazards.is_empty() {
            mir_res.hazards.push(crate::agent::model::HazardFinding {
                category: "struct_invariant_mutation".to_string(),
                evidence: "Unsafe function with MIR body produced 0 direct UB obligations; inferred type/module safety invariant contract".to_string(),
                op_or_callee: item.def_path.clone(),
                depth: 0,
            });
        }
        if let Some(rule) = spec.ub_rule("C7.1_TypeSafetyInvariant") {
            let bound_params: Vec<BoundOperand> = params
                .iter()
                .map(|p| BoundOperand {
                    role: if p.name == "self" {
                        "receiver".to_string()
                    } else {
                        format!("param_{}", p.index)
                    },
                    mir_expr: format!("_{}", p.index + 1),
                    ty: p.ty.clone(),
                    pointee_ty: None,
                    entry_origin: format!("param:{}({})", p.index, p.name),
                    wrapper_tags: p.wrapper_tags.clone(),
                    layout: None,
                })
                .collect();
            let owner_desc = match type_fingerprints.first() {
                Some(fp) if !fp.wrapper_markers.is_empty() => format!(
                    "Maintain type invariant of `{}` (wrappers: {})",
                    fp.type_name,
                    fp.wrapper_markers.join(", ")
                ),
                Some(fp) => format!(
                    "Maintain type representation/logical safety invariant of `{}`",
                    fp.type_name
                ),
                None => "Maintain type or module-level safety invariant relied upon by safe code"
                    .to_string(),
            };
            let obl_id = format!("obl_{}", mir_res.guarded_obligations.len());
            mir_res.guarded_obligations.push(ub_rules::instantiate_obligation(
                obl_id,
                rule,
                MirSiteInfo {
                    caller_def_path: item.def_path.clone(),
                    depth: 0,
                    bb: "entry".to_string(),
                    stmt_idx: 0,
                    span: item.location.clone(),
                    source_snippet: ub_rules::format_source_snippet(tcx, tcx.def_span(def_id))
                        .or_else(|| Some(item.signature.clone())),
                    mir_syntax: item.signature.clone(),
                },
                GuardConditionInfo::default(),
                bound_params,
                "not_applicable",
                None,
                vec![owner_desc],
                Vec::new(),
                None,
                Some(false),
            ));
        }
    }

    let obligation_summary = ub_rules::summarize_obligations(&mir_res.guarded_obligations);

    let mut canonical_slots = build_canonical_slots_with_obligations(
        spec,
        &mir_res.hazards,
        &mir_res.guarded_obligations,
        &params,
        is_const_fn,
        &item.kind_label,
    );

    // Stage II (`II. Infer contracts & invariants`): forward discharge prover,
    // backward MIR slicing, struct invariant inference, and slot-level rollup.
    let stage2_inference = stage2::infer_stage2(
        tcx,
        def_id,
        &params,
        has_mir_body,
        self_adt_id,
        &mir_res.guarded_obligations,
        &mir_res.body_def_ids,
        spec,
        stage2_cache,
    );
    stage2::apply_stage2_slot_discharges(&mut canonical_slots, &stage2_inference);

    // Sibling APIs in the same owner_type/module group (filter to public siblings when item is public)
    let siblings: Vec<SiblingInfo> = all_items
        .iter()
        .filter(|other| {
            other.def_id != def_id
                && other.sibling_group == item.sibling_group
                && (item.visibility != VisibilityKind::Public
                    || other.visibility == VisibilityKind::Public)
        })
        .map(|other| SiblingInfo {
            def_path: other.def_path.clone(),
            symbol_name: other.symbol_name.clone(),
            kind: other.kind_label.clone(),
            is_unsafe_api: other.is_unsafe_api,
            doc_status: doc_status_str(other.doc_status).to_string(),
            safety_section: if redact_doc {
                None
            } else {
                extract_safety_section(&other.docs)
            },
        })
        .collect();

    ApiSafetyContext {
        crate_name,
        def_path: item.def_path.clone(),
        public_path: item.public_path.clone(),
        symbol_name: item.symbol_name.clone(),
        module_path: item.module_path.clone(),
        owner_type: item.owner_type.clone(),
        kind: item.kind_label.clone(),
        visibility: item.visibility.label().to_string(),
        location: item.location.clone(),
        signature: item.signature.clone(),
        is_unsafe_api: item.is_unsafe_api,
        is_const_fn,
        in_unsafe_trait_impl,
        has_mir_body,
        analysis_scope,
        parent_trait_context,
        params,
        return_ty,
        doc,
        hazards: mir_res.hazards,
        obligation_summary,
        guarded_obligations: mir_res.guarded_obligations,
        stage2_inference,
        active_non_ub_notes: mir_res.active_non_ub_notes,
        canonical_slots,
        unsafe_callees: mir_res.unsafe_callees,
        runtime_ub_checks: mir_res.runtime_ub_checks,
        miri_scope: mir_res.miri_scope,
        type_fingerprints,
        siblings,
    }
}

pub fn build_query_report(
    tcx: TyCtxt<'_>,
    api_pattern: &str,
    depth: usize,
    redact_doc: bool,
    spec: &AgentSafetySpec,
) -> QueryReport {
    let crate_name = tcx.crate_name(LOCAL_CRATE).as_str().to_string();
    // Always include safe-with-unsafe when querying by name so Agents can also inspect safe wrappers.
    let all = collect_items(tcx, true);

    // Prefer exact matches; fall back to substring matches.
    let exact: Vec<&CollectedItem> = all
        .iter()
        .filter(|it| it.def_path == api_pattern || it.public_path == api_pattern)
        .collect();
    let matched: Vec<&CollectedItem> = if !exact.is_empty() {
        exact
    } else {
        all.iter()
            .filter(|it| {
                it.def_path.contains(api_pattern)
                    || it.public_path.contains(api_pattern)
                    || it.symbol_name == api_pattern
            })
            .collect()
    };

    let mut stage2_cache = stage2::Stage2Cache::new(tcx);
    let items: Vec<ApiSafetyContext> = matched
        .into_iter()
        .map(|it| build_api_context(tcx, it, &all, depth, redact_doc, spec, Some(&mut stage2_cache)))
        .collect();

    QueryReport {
        crate_name,
        query: api_pattern.to_string(),
        matched_count: items.len(),
        items,
    }
}

fn sanitize_filename(def_path: &str) -> String {
    def_path
        .chars()
        .map(|c| match c {
            'a'..='z' | 'A'..='Z' | '0'..='9' | '-' | '_' => c,
            _ => '_',
        })
        .collect()
}

pub fn write_batch_export(
    tcx: TyCtxt<'_>,
    pub_only: bool,
    missing_only: bool,
    include_safe_unsafe: bool,
    module_filter: Option<&str>,
    depth: usize,
    redact_doc: bool,
    spec: &AgentSafetySpec,
    output_dir: &Path,
) -> std::io::Result<BatchIndex> {
    let crate_name = tcx.crate_name(LOCAL_CRATE).as_str().to_string();
    let all = collect_items(tcx, include_safe_unsafe);
    let filtered = filter_items(&all, pub_only, missing_only, module_filter);

    fs::create_dir_all(output_dir)?;
    let mut entries = Vec::with_capacity(filtered.len());
    let mut stage2_cache = stage2::Stage2Cache::new(tcx);

    for (idx, it) in filtered.into_iter().enumerate() {
        let ctx = build_api_context(
            tcx,
            it,
            &all,
            depth,
            redact_doc,
            spec,
            Some(&mut stage2_cache),
        );
        let filename = format!("{:04}_{}.json", idx, sanitize_filename(&ctx.def_path));
        let file_path = output_dir.join(&filename);
        let json = serde_json::to_string_pretty(&ctx).expect("serialize ApiSafetyContext");
        fs::write(&file_path, json)?;

        let hazard_categories: Vec<String> = ctx
            .hazards
            .iter()
            .map(|h| h.category.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let ub_rule_ids: Vec<String> = ctx
            .guarded_obligations
            .iter()
            .map(|o| o.rule_id.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let obligation_count = ctx.guarded_obligations.len();
        let discharged_predicate_count = ctx.stage2_inference.discharge_summary.discharged;
        let residual_predicate_count = ctx.stage2_inference.discharge_summary.residual
            + ctx.stage2_inference.discharge_summary.conditional_residual;

        entries.push(BatchIndexEntry {
            def_path: ctx.def_path,
            kind: ctx.kind,
            visibility: ctx.visibility,
            doc_status: ctx.doc.status,
            miri_testable: ctx.miri_scope.miri_testable,
            hazard_categories,
            ub_rule_ids,
            obligation_count,
            discharged_predicate_count,
            residual_predicate_count,
            file: filename,
        });
    }

    let index = BatchIndex {
        crate_name,
        total_exported: entries.len(),
        redacted: redact_doc,
        entries,
    };
    let index_json = serde_json::to_string_pretty(&index).expect("serialize BatchIndex");
    fs::write(output_dir.join("index.json"), index_json)?;
    Ok(index)
}
