//! Stage II (`Static Attribution & Source Projection — Compiler Facts Only · No Formal Proof / No SMT`):
//! - **II-A. Responsibility Attribution**: Evaluates every Stage I atomic
//!   precondition predicate into `discharged`, `residual`, or `conditional_residual`
//!   using 5 pure compiler-fact certificates (`TypeLayoutIdentity`, `StaticParamType`,
//!   `DominatingPriorStore`, `LocallyFreshSource`, `CheckedStructInvariant`)
//!   under conservative boundary rules **B1–B6**.
//! - **II-B. Source-Level Projection**: Projects residual predicates back onto
//!   Rust `source_snippet`, explicit `operand_layout`, `rust_explanation`,
//!   non-binding `mitigation_hints`, entry-bound `guard => condition` clauses,
//!   and deduplicated `grouped_residual_clauses`.
//! - **II-C. Global Structural View**: Inspects `Self` ADT encapsulation
//!   (`has_private_fields` prerequisite + `E1`–`E4` existence triggers),
//!   constructors, mutators, pure-safe `unsafe` methods, and safe consumers/`Drop`
//!   to surface invariant hints and verified protected fields (**Rules B5–B6**).

use crate::{
    agent::{
        hazards::analyze_mir_hazards,
        model::{
            BoundOperand, CandidateContractClause, CanonicalSlot, ConstructorSummary,
            ConsumerObligationSummary, DischargeSummary, EntryFact, GroupedResidualClause,
            GuardedObligation, MutatorSummary, ObligationVerdict, OperandLayoutInfo, ParamInfo,
            PredicateVerdict, Stage2InferenceReport, StructInvariantView,
        },
        spec::{AgentSafetySpec, AtomicPredicate},
        ub_rules::{self, BodyOriginContext},
    },
    compat::MirTerminatorExt as _,
    util::{
        mir_utils::{dep_callee_def_id, layout_of_ty},
        name::parse_signature,
    },
};
use rustc_hir::{Safety, def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, Body, BorrowKind, Local, Operand, Place, ProjectionElem,
        RawPtrKind, Rvalue, StatementKind, TerminatorKind,
    },
    ty::{AssocKind, Mutability, Ty, TyCtxt, TyKind},
};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

// ============================================================================
// Batch-Level Stage II-C Cache (Pre-indexed Trait Impls + Memoized ADT Views)
// ============================================================================

/// Reusable per-crate cache that pre-indexes local trait impls by target ADT
/// once and memoizes `StructInvariantView` per ADT `DefId`, avoiding O(N * HIR)
/// scans when analyzing large crates such as `core`.
pub struct Stage2Cache {
    trait_impls_by_adt: HashMap<DefId, Vec<(DefId, bool)>>,
    adt_views: HashMap<DefId, Option<StructInvariantView>>,
}

impl Stage2Cache {
    pub fn new(tcx: TyCtxt<'_>) -> Self {
        let mut trait_impls_by_adt: HashMap<DefId, Vec<(DefId, bool)>> = HashMap::new();
        let drop_trait_did = tcx.lang_items().drop_trait();
        for local_id in tcx.hir_crate_items(()).definitions() {
            if !matches!(tcx.def_kind(local_id), DefKind::Impl { of_trait: true }) {
                continue;
            }
            let impl_did = local_id.to_def_id();
            let Some(impl_self_adt) = tcx
                .type_of(impl_did)
                .skip_binder()
                .ty_adt_def()
                .map(|a| a.did())
            else {
                continue;
            };
            let is_drop_impl = tcx
                .impl_opt_trait_ref(impl_did)
                .is_some_and(|tr| drop_trait_did == Some(tr.skip_binder().def_id));
            trait_impls_by_adt
                .entry(impl_self_adt)
                .or_default()
                .push((impl_did, is_drop_impl));
        }
        Self {
            trait_impls_by_adt,
            adt_views: HashMap::new(),
        }
    }

    pub fn get_or_build_struct_view<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        adt_def_id: DefId,
        spec: &AgentSafetySpec,
    ) -> Option<StructInvariantView> {
        if let Some(cached) = self.adt_views.get(&adt_def_id) {
            return cached.clone();
        }
        let trait_impls = self
            .trait_impls_by_adt
            .get(&adt_def_id)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let view = build_struct_invariant_view_cached(tcx, adt_def_id, trait_impls, spec);
        self.adt_views.insert(adt_def_id, view.clone());
        view
    }
}

// ============================================================================
// Public Entry Points
// ============================================================================

/// Execute Stage II (`II-C` Global Structural View -> `II-A` Responsibility Attribution
/// -> `II-B` Source-Level Projection & Candidate Contract Clauses) over Stage I
/// `GuardedObligation` records for `root_def_id`. No SMT/Z3 solver is used.
#[allow(clippy::too_many_arguments)]
pub fn infer_stage2<'tcx>(
    tcx: TyCtxt<'tcx>,
    root_def_id: DefId,
    params: &[ParamInfo],
    has_mir_body: bool,
    self_adt_id: Option<DefId>,
    obligations: &[GuardedObligation],
    body_def_ids: &HashMap<String, DefId>,
    spec: &AgentSafetySpec,
    cache: Option<&mut Stage2Cache>,
) -> Stage2InferenceReport {
    let is_fn_like = matches!(tcx.def_kind(root_def_id), DefKind::Fn | DefKind::AssocFn);
    let param_tys: Vec<Ty<'tcx>> = if is_fn_like {
        tcx.fn_sig(root_def_id)
            .instantiate_identity()
            .skip_binder()
            .inputs()
            .to_vec()
    } else {
        Vec::new()
    };

    // 1. Entry facts from static parameter types.
    let entry_facts = extract_entry_facts(tcx, params, &param_tys);

    // 2. Stage II-C: Global Structural View (prerequisite + E1–E4 triggers).
    let struct_invariant_view = self_adt_id.and_then(|adt_id| match cache {
        Some(c) => c.get_or_build_struct_view(tcx, adt_id, spec),
        None => build_struct_invariant_view(tcx, adt_id, root_def_id, spec),
    });

    // Private fields on `Self` (for Rule B5 / `mentions_private_self_field` tagging).
    let private_self_fields = collect_private_self_fields(tcx, self_adt_id);

    // 3. Build Stage II-A MIR compiler-fact environment on `root_def_id` (if MIR exists).
    let root_param_names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
    let root_body_ctx = if has_mir_body && tcx.is_mir_available(root_def_id) {
        let body = tcx.optimized_mir(root_def_id);
        let origin_ctx = ub_rules::build_body_origin_context(tcx, body, 0, &root_param_names);
        let fact_env = MirFactEnv::build(tcx, root_def_id, body, &origin_ctx, &param_tys);
        Some((body, origin_ctx, fact_env))
    } else {
        None
    };

    // 4. Evaluate every obligation's atomic predicates (II-A) & build projected clauses (II-B).
    let root_has_self = is_fn_like
        && tcx
            .opt_associated_item(root_def_id)
            .is_some_and(|a| matches!(a.kind, AssocKind::Fn { has_self: true, .. }));
    let mut obligation_verdicts = Vec::with_capacity(obligations.len());
    let mut candidate_contract_clauses = Vec::new();
    let mut summary = DischargeSummary::default();
    let has_params = !params.is_empty();

    for obl in obligations {
        let mut pred_verdicts = Vec::with_capacity(obl.atomic_predicates.len());
        let site_bb = root_body_ctx
            .as_ref()
            .filter(|_| obl.site.depth == 0)
            .and_then(|(body, _, _)| parse_bb_label(&obl.site.bb, body));

        for pred in &obl.atomic_predicates {
            let verdict = evaluate_atomic_predicate(
                tcx,
                root_def_id,
                obl,
                pred,
                params,
                &param_tys,
                root_body_ctx.as_ref(),
                body_def_ids,
                site_bb,
                struct_invariant_view.as_ref(),
                has_params,
                root_has_self,
            );

            summary.total_predicates += 1;
            match verdict.status.as_str() {
                "discharged" => {
                    summary.discharged += 1;
                    if verdict.miri_falsification_probe_applicable {
                        summary.miri_probe_candidates += 1;
                    }
                }
                "conditional_residual" => {
                    summary.conditional_residual += 1;
                }
                _ => {
                    summary.residual += 1;
                }
            }

            if verdict.status != "discharged" {
                let clause_id = format!("clause_{}", candidate_contract_clauses.len());
                let clause = build_candidate_contract_clause(
                    clause_id,
                    obl,
                    pred,
                    &verdict,
                    tcx,
                    root_def_id,
                    root_body_ctx.as_ref(),
                    body_def_ids,
                    site_bb,
                    &private_self_fields,
                    struct_invariant_view.as_ref(),
                );
                candidate_contract_clauses.push(clause);
            }

            pred_verdicts.push(verdict);
        }

        obligation_verdicts.push(ObligationVerdict {
            obligation_id: obl.obligation_id.clone(),
            rule_id: obl.rule_id.clone(),
            site_bb: obl.site.bb.clone(),
            site_stmt_idx: obl.site.stmt_idx,
            predicate_verdicts: pred_verdicts,
        });
    }

    let grouped_residual_clauses =
        build_grouped_residual_clauses(obligations, &candidate_contract_clauses);

    Stage2InferenceReport {
        entry_facts,
        discharge_summary: summary,
        obligation_verdicts,
        candidate_contract_clauses,
        grouped_residual_clauses,
        struct_invariant_view,
    }
}

/// Roll up Stage II predicate verdicts onto Stage I `CanonicalSlot` entries:
/// a slot is downgraded to `"discharged_in_stage2"` **if and only if** at least
/// one Stage II predicate maps to `slot.slot_id` AND 100% of them are `"discharged"`.
pub fn apply_stage2_slot_discharges(
    canonical_slots: &mut [CanonicalSlot],
    report: &Stage2InferenceReport,
) {
    let mut slot_verdicts: HashMap<&str, Vec<(&str, Option<&str>)>> = HashMap::new();
    for ov in &report.obligation_verdicts {
        for pv in &ov.predicate_verdicts {
            if let Some(sid) = pv.slot_id.as_deref() {
                slot_verdicts
                    .entry(sid)
                    .or_default()
                    .push((pv.status.as_str(), pv.certificate_kind.as_deref()));
            }
        }
    }

    for slot in canonical_slots.iter_mut() {
        let Some(entries) = slot_verdicts.get(slot.slot_id.as_str()) else {
            continue;
        };
        if !entries.is_empty() && entries.iter().all(|(st, _)| *st == "discharged") {
            let certs: BTreeSet<&str> = entries.iter().filter_map(|(_, c)| *c).collect();
            let cert_list: Vec<&str> = certs.into_iter().collect();
            slot.attribution = "discharged_in_stage2".to_string();
            slot.attribution_reason = format!(
                "All {} Stage II atomic predicate(s) for `{}` were machine-discharged ({}).",
                entries.len(),
                slot.slot_id,
                cert_list.join(", ")
            );
        }
    }
}

// ============================================================================
// Entry Facts Extraction
// ============================================================================

fn extract_entry_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    params: &[ParamInfo],
    param_tys: &[Ty<'tcx>],
) -> Vec<EntryFact> {
    let mut facts = Vec::new();
    for (p, ty) in params.iter().zip(param_tys.iter()) {
        match ty.kind() {
            TyKind::Ref(_, inner, mutbl) => {
                let mut preds = vec![
                    "ptr_non_null".to_string(),
                    "ptr_aligned".to_string(),
                    "ptr_allocated_in_bounds".to_string(),
                ];
                if !is_maybe_uninit_ty(tcx, *inner) && !ub_rules::ty_contains_direct_unsafe_cell(tcx, *inner, 0) {
                    preds.push("mem_initialized".to_string());
                    preds.push("val_bit_valid".to_string());
                }
                if mutbl.is_mut() {
                    preds.push("ptr_writable_provenance".to_string());
                    preds.push("alias_exclusive_mut".to_string());
                } else if !ub_rules::ty_contains_direct_unsafe_cell(tcx, *inner, 0) {
                    preds.push("alias_immutable_for_lifetime".to_string());
                }
                facts.push(EntryFact {
                    param_name: p.name.clone(),
                    param_ty: p.ty.clone(),
                    fact_kind: if mutbl.is_mut() {
                        "safe_mut_ref".to_string()
                    } else {
                        "safe_shared_ref".to_string()
                    },
                    discharged_predicates: preds,
                    reason: format!(
                        "Parameter `{}` has Rust reference type `{}` (statically guaranteed non-null, aligned, live).",
                        p.name, p.ty
                    ),
                });
            }
            TyKind::Adt(adt, args) => {
                if adt.is_box() {
                    let inner = args.type_at(0);
                    let mut preds = vec![
                        "ptr_non_null".to_string(),
                        "ptr_aligned".to_string(),
                        "ptr_allocated_in_bounds".to_string(),
                        "ptr_writable_provenance".to_string(),
                        "alias_exclusive_mut".to_string(),
                    ];
                    if !is_maybe_uninit_ty(tcx, inner) {
                        preds.push("mem_initialized".to_string());
                        preds.push("val_bit_valid".to_string());
                    }
                    facts.push(EntryFact {
                        param_name: p.name.clone(),
                        param_ty: p.ty.clone(),
                        fact_kind: "owned_box".to_string(),
                        discharged_predicates: preds,
                        reason: format!(
                            "Parameter `{}` is `Box<T>` (statically valid owned heap allocation).",
                            p.name
                        ),
                    });
                } else {
                    let path = tcx.def_path_str(adt.did());
                    if is_non_null_path(&path) {
                        // Rule B2: NonNull<T> ONLY guarantees non-nullness!
                        facts.push(EntryFact {
                            param_name: p.name.clone(),
                            param_ty: p.ty.clone(),
                            fact_kind: "non_null_wrapper".to_string(),
                            discharged_predicates: vec!["ptr_non_null".to_string()],
                            reason: format!(
                                "Rule B2: `{}` (`NonNull<T>`) statically guarantees `ptr_non_null` ONLY; alignment, allocation, initialization, and aliasing remain residual.",
                                p.name
                            ),
                        });
                    } else if path.contains("NonZero") {
                        facts.push(EntryFact {
                            param_name: p.name.clone(),
                            param_ty: p.ty.clone(),
                            fact_kind: "non_zero_wrapper".to_string(),
                            discharged_predicates: vec!["val_non_zero".to_string()],
                            reason: format!(
                                "Parameter `{}` has `NonZero` type `{}` (value != 0 statically guaranteed).",
                                p.name, p.ty
                            ),
                        });
                    }
                }
            }
            TyKind::Bool | TyKind::Char => {
                facts.push(EntryFact {
                    param_name: p.name.clone(),
                    param_ty: p.ty.clone(),
                    fact_kind: "valid_rust_scalar".to_string(),
                    discharged_predicates: vec!["val_bit_valid".to_string()],
                    reason: format!(
                        "Parameter `{}` is a valid Rust `{}` at function entry.",
                        p.name, p.ty
                    ),
                });
            }
            _ => {}
        }
    }
    facts
}

// ============================================================================
// Stage II-C: Struct Invariant View
// ============================================================================

fn field_has_unsafe_wrapper<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, depth: usize) -> bool {
    if depth > 3 {
        return false;
    }
    match ty.kind() {
        TyKind::RawPtr(..) => true,
        TyKind::Adt(adt, args) => {
            if adt.is_union()
                || tcx.lang_items().unsafe_cell_type() == Some(adt.did())
                || tcx.lang_items().maybe_uninit() == Some(adt.did())
            {
                return true;
            }
            let path = tcx.def_path_str(adt.did());
            if is_non_null_path(&path)
                || path.contains("Unique")
                || path.contains("BoxRaw")
                || path.contains("ManuallyDrop")
            {
                return true;
            }
            args.types()
                .any(|t| field_has_unsafe_wrapper(tcx, t, depth + 1))
        }
        TyKind::Array(elem, _) | TyKind::Slice(elem) => {
            field_has_unsafe_wrapper(tcx, *elem, depth + 1)
        }
        TyKind::Tuple(elems) => elems
            .iter()
            .any(|e| field_has_unsafe_wrapper(tcx, e, depth + 1)),
        _ => false,
    }
}

fn collect_private_self_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    self_adt_id: Option<DefId>,
) -> HashSet<String> {
    let mut private = HashSet::new();
    let Some(adt_id) = self_adt_id else {
        return private;
    };
    let ty = tcx.type_of(adt_id).skip_binder();
    let TyKind::Adt(adt, _) = ty.kind() else {
        return private;
    };
    if !adt.is_struct() {
        return private;
    }
    for field in adt.all_fields() {
        if !tcx.visibility(field.did).is_public() {
            private.insert(field.name.to_string());
        }
    }
    private
}

fn ty_mentions_adt<'tcx>(ty: Ty<'tcx>, target_adt: DefId, depth: usize) -> bool {
    if depth > 3 {
        return false;
    }
    match ty.kind() {
        TyKind::Adt(adt, args) => {
            adt.did() == target_adt || args.types().any(|t| ty_mentions_adt(t, target_adt, depth + 1))
        }
        TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => {
            ty_mentions_adt(*inner, target_adt, depth + 1)
        }
        TyKind::Tuple(elems) => elems.iter().any(|e| ty_mentions_adt(e, target_adt, depth + 1)),
        _ => false,
    }
}

fn build_struct_invariant_view<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt_def_id: DefId,
    root_def_id: DefId,
    spec: &AgentSafetySpec,
) -> Option<StructInvariantView> {
    let drop_trait_did = tcx.lang_items().drop_trait();
    let mut trait_impls: Vec<(DefId, bool)> = Vec::new();
    for local_id in tcx.hir_crate_items(()).definitions() {
        if !matches!(tcx.def_kind(local_id), DefKind::Impl { of_trait: true }) {
            continue;
        }
        let impl_did = local_id.to_def_id();
        let impl_self_adt = tcx
            .type_of(impl_did)
            .skip_binder()
            .ty_adt_def()
            .map(|a| a.did());
        if impl_self_adt != Some(adt_def_id) {
            continue;
        }
        let is_drop_impl = tcx
            .impl_opt_trait_ref(impl_did)
            .is_some_and(|tr| drop_trait_did == Some(tr.skip_binder().def_id));
        trait_impls.push((impl_did, is_drop_impl));
    }
    let _ = root_def_id;
    build_struct_invariant_view_cached(tcx, adt_def_id, &trait_impls, spec)
}

fn infer_ctor_established_target_features<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt_def_id: DefId,
    ctor_did: DefId,
    depth: usize,
    visiting: &mut HashSet<DefId>,
) -> BTreeSet<String> {
    let mut direct: BTreeSet<String> = ub_rules::fn_all_target_features(tcx, ctor_did)
        .into_iter()
        .collect();
    if depth > 3 || !tcx.is_mir_available(ctor_did) || !visiting.insert(ctor_did) {
        return direct;
    }

    let body = tcx.optimized_mir(ctor_did);
    let dominators = body.basic_blocks.dominators();
    let mut agg_bbs: Vec<BasicBlock> = Vec::new();
    for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
        for stmt in &bb.statements {
            if let StatementKind::Assign(assign) = &stmt.kind
                && let Rvalue::Aggregate(kind, _) = &assign.1
                && let AggregateKind::Adt(agg_did, ..) = &**kind
                && *agg_did == adt_def_id
            {
                agg_bbs.push(bb_idx);
            }
        }
    }

    if !agg_bbs.is_empty() {
        // Case A: Direct struct construction. Any callee called in a block that dominates
        // ALL `Self` aggregate construction sites contributes its established target features.
        for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
            let dominates_all = agg_bbs.iter().all(|&abb| {
                abb != bb_idx && dominators.dominates(bb_idx, abb)
            });
            if !dominates_all {
                continue;
            }
            if let TerminatorKind::Call { func, .. } = &bb.rapx_terminator().kind
                && let Some(callee_did) = dep_callee_def_id(func)
            {
                direct.extend(ub_rules::fn_all_target_features(tcx, callee_did));
            }
        }
        visiting.remove(&ctor_did);
        return direct;
    }

    // Case B: Delegating constructor (e.g., `One::new` -> `One::new_unchecked`,
    // `Finder::new` -> `Finder::with_pair` -> `Finder::with_pair_impl`).
    let mut delegated: Vec<DefId> = Vec::new();
    for bb in body.basic_blocks.iter() {
        if let TerminatorKind::Call { func, .. } = &bb.rapx_terminator().kind
            && let Some(callee_did) = dep_callee_def_id(func)
            && callee_did != ctor_did
            && matches!(tcx.def_kind(callee_did), DefKind::Fn | DefKind::AssocFn)
        {
            let sig = tcx.fn_sig(callee_did).instantiate_identity().skip_binder();
            if ty_mentions_adt(sig.output(), adt_def_id, 0) && !delegated.contains(&callee_did) {
                delegated.push(callee_did);
            }
        }
    }
    if let Some((first, rest)) = delegated.split_first() {
        let mut inter = infer_ctor_established_target_features(
            tcx,
            adt_def_id,
            *first,
            depth + 1,
            visiting,
        );
        for &callee_did in rest {
            let next = infer_ctor_established_target_features(
                tcx,
                adt_def_id,
                callee_did,
                depth + 1,
                visiting,
            );
            inter.retain(|f| next.contains(f));
        }
        direct.extend(inter);
    }

    visiting.remove(&ctor_did);
    direct
}

fn build_struct_invariant_view_cached<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt_def_id: DefId,
    trait_impls: &[(DefId, bool)],
    spec: &AgentSafetySpec,
) -> Option<StructInvariantView> {
    if !adt_def_id.is_local() || tcx.def_kind(adt_def_id) != DefKind::Struct {
        return None;
    }
    let adt_ty = tcx.type_of(adt_def_id).skip_binder();
    let TyKind::Adt(adt, _) = adt_ty.kind() else {
        return None;
    };
    if !adt.is_struct() {
        return None;
    }

    let mut private_unsafe_fields = Vec::new();
    let mut public_unsafe_fields = Vec::new();
    let mut all_field_names: Vec<String> = Vec::new();
    let mut private_field_set: HashSet<String> = HashSet::new();
    let mut total_fields = 0usize;
    let mut public_fields = 0usize;

    for field in adt.all_fields() {
        total_fields += 1;
        let fname = field.name.to_string();
        all_field_names.push(fname.clone());
        let fty = tcx.type_of(field.did).skip_binder();
        let is_pub = tcx.visibility(field.did).is_public();
        if is_pub {
            public_fields += 1;
        } else {
            private_field_set.insert(fname.clone());
        }
        if field_has_unsafe_wrapper(tcx, fty, 0) {
            if is_pub {
                public_unsafe_fields.push(fname);
            } else {
                private_unsafe_fields.push(fname);
            }
        }
    }

    // Rule B6: Encapsulation is closed for pointer invariants iff there are private unsafe fields,
    // NO public unsafe fields, and NOT all fields are public.
    // We do NOT return early when unsafe fields are absent so closed capability-token structs
    // (whose constructors enforce `#[target_feature]`) are also modeled uniformly.
    let all_fields_pub = total_fields > 0 && public_fields == total_fields;
    let has_private_fields = total_fields > 0 && public_fields < total_fields;
    let has_closed_unsafe_fields =
        !private_unsafe_fields.is_empty() && public_unsafe_fields.is_empty() && !all_fields_pub;

    // Collect all inherent + pre-indexed local trait impl methods targeting `adt_def_id`.
    let mut assoc_methods: Vec<(DefId, bool)> = Vec::new(); // (def_id, is_drop)
    let mut seen_methods: HashSet<DefId> = HashSet::new();

    for impl_did in tcx.inherent_impls(adt_def_id) {
        for &item_did in tcx.associated_item_def_ids(*impl_did) {
            if matches!(tcx.def_kind(item_did), DefKind::Fn | DefKind::AssocFn)
                && seen_methods.insert(item_did)
            {
                assoc_methods.push((item_did, false));
            }
        }
    }

    for &(impl_did, is_drop_impl) in trait_impls {
        for &item_did in tcx.associated_item_def_ids(impl_did) {
            if matches!(tcx.def_kind(item_did), DefKind::Fn | DefKind::AssocFn)
                && seen_methods.insert(item_did)
            {
                assoc_methods.push((item_did, is_drop_impl));
            }
        }
    }

    let mut safe_constructors = Vec::new();
    let mut unsafe_constructors = Vec::new();
    let mut safe_mutators = Vec::new();
    let mut unsafe_mutators = Vec::new();
    let mut safe_consumers_and_drop = Vec::new();
    let mut pure_safe_unsafe_methods: Vec<String> = Vec::new();

    let mut fields_init_in_safe_ctor: BTreeSet<String> = BTreeSet::new();
    let mut fields_relied_by_consumers: BTreeSet<String> = BTreeSet::new();
    let mut inferred_invariant_hints: Vec<String> = Vec::new();

    for (m_did, is_drop) in assoc_methods {
        let sig = tcx.fn_sig(m_did).instantiate_identity().skip_binder();
        let is_unsafe = sig.safety() == Safety::Unsafe;
        let m_path = tcx.def_path_str(m_did);
        let has_self = tcx
            .opt_associated_item(m_did)
            .is_some_and(|a| matches!(a.kind, AssocKind::Fn { has_self: true, .. }));
        let (m_param_names, _) = parse_signature(tcx, m_did);

        // A. Constructors: associated fn without `self` returning `Self` / `Option<Self>` / `Result<Self, _>`
        if !has_self && ty_mentions_adt(sig.output(), adt_def_id, 0) {
            let mut field_initializers = Vec::new();
            if tcx.is_mir_available(m_did) {
                let body = tcx.optimized_mir(m_did);
                let origin_ctx =
                    ub_rules::build_body_origin_context(tcx, body, 0, &m_param_names);
                for bb in body.basic_blocks.iter() {
                    for stmt in &bb.statements {
                        let StatementKind::Assign(assign) = &stmt.kind else {
                            continue;
                        };
                        if let Rvalue::Aggregate(kind, fields) = &assign.1
                            && let AggregateKind::Adt(agg_did, ..) = &**kind
                            && *agg_did == adt_def_id
                        {
                            for (fidx, fop) in fields.iter_enumerated() {
                                let fname = all_field_names
                                    .get(fidx.as_usize())
                                    .cloned()
                                    .unwrap_or_else(|| format!("field_{}", fidx.as_usize()));
                                let expr = match fop {
                                    Operand::Copy(p) | Operand::Move(p) => origin_ctx
                                        .local_origins
                                        .get(&p.local)
                                        .cloned()
                                        .unwrap_or_else(|| format!("{p:?}")),
                                    Operand::Constant(c) => format!("const:{c}"),
                                    Operand::RuntimeChecks(r) => format!("runtime_check:{r:?}"),
                                };
                                field_initializers.push(format!("{fname} = {expr}"));
                                if !is_unsafe && private_field_set.contains(&fname) {
                                    fields_init_in_safe_ctor.insert(fname);
                                }
                            }
                        }
                    }
                }
            }
            let mut visiting = HashSet::new();
            let established_target_features: Vec<String> = infer_ctor_established_target_features(
                tcx,
                adt_def_id,
                m_did,
                0,
                &mut visiting,
            )
            .into_iter()
            .collect();
            let ctor = ConstructorSummary {
                def_path: m_path.clone(),
                is_unsafe,
                field_initializers,
                established_target_features,
            };
            if is_unsafe {
                unsafe_constructors.push(ctor);
            } else {
                safe_constructors.push(ctor);
            }
        }

        // B. Mutators: `&mut self` (or `self`) writing `self.<field>`
        let takes_mut_self = has_self
            && sig
                .inputs()
                .first()
                .is_some_and(|t| matches!(t.kind(), TyKind::Ref(_, _, Mutability::Mut)));
        if takes_mut_self && !is_drop && tcx.is_mir_available(m_did) {
            let body = tcx.optimized_mir(m_did);
            let origin_ctx = ub_rules::build_body_origin_context(tcx, body, 0, &m_param_names);
            let mut modified_fields = BTreeSet::new();
            let mut guards = BTreeSet::new();
            for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
                for stmt in &bb.statements {
                    let StatementKind::Assign(assign) = &stmt.kind else {
                        continue;
                    };
                    let (lhs, _) = &**assign;
                    if lhs.local == Local::from_usize(1) {
                        for elem in lhs.projection.iter() {
                            if let ProjectionElem::Field(fidx, _) = elem {
                                let fname = all_field_names
                                    .get(fidx.as_usize())
                                    .cloned()
                                    .unwrap_or_else(|| format!("field_{}", fidx.as_usize()));
                                modified_fields.insert(fname);
                                let g = ub_rules::extract_dominating_guards(
                                    tcx, body, &origin_ctx, bb_idx,
                                );
                                for cond in g.branch_conditions {
                                    guards.insert(cond);
                                }
                            }
                        }
                    }
                }
            }
            if !modified_fields.is_empty() {
                let mutator = MutatorSummary {
                    def_path: m_path.clone(),
                    is_unsafe,
                    modified_fields: modified_fields.into_iter().collect(),
                    guards: guards.into_iter().collect(),
                };
                if is_unsafe {
                    unsafe_mutators.push(mutator);
                } else {
                    safe_mutators.push(mutator);
                }
            }
        }

        // C. Inspect Stage I UB obligations inside safe methods/Drop (E1) and
        //    pure-safe `unsafe` methods producing 0 direct UB obligations (E2).
        if tcx.is_mir_available(m_did) {
            let res = analyze_mir_hazards(
                tcx,
                m_did,
                &m_param_names,
                tcx.is_const_fn(m_did),
                1,
                true,
                spec,
                |_| None,
            );
            if is_unsafe {
                if res.guarded_obligations.is_empty() && res.miri_scope.miri_testable {
                    pure_safe_unsafe_methods.push(m_path.clone());
                    if has_private_fields && public_unsafe_fields.is_empty() {
                        inferred_invariant_hints.push(format!(
                            "Pure-safe `unsafe` method `{m_path}` produced 0 direct UB obligations; likely establishes/modifies a private representation invariant."
                        ));
                    }
                }
            } else if !res.guarded_obligations.is_empty() {
                let mut rule_ids = BTreeSet::new();
                let mut relied_fields = BTreeSet::new();
                let mut required_predicates = BTreeSet::new();
                for o in &res.guarded_obligations {
                    rule_ids.insert(o.rule_id.clone());
                    for p in &o.atomic_predicates {
                        required_predicates.insert(p.id.clone());
                    }
                    for op in &o.operands {
                        for fname in &all_field_names {
                            let pat = format!(".{fname}");
                            if op.entry_origin.contains(&pat) {
                                relied_fields.insert(fname.clone());
                            }
                        }
                    }
                }
                // Also inspect MIR reads of `self.<field>` inside safe consumers/Drop when
                // obligations pass through a local temporary (e.g., `self.ptr.as_ptr().add(i)`).
                let body = tcx.optimized_mir(m_did);
                for bb in body.basic_blocks.iter() {
                    for stmt in &bb.statements {
                        let StatementKind::Assign(assign) = &stmt.kind else {
                            continue;
                        };
                        collect_self_fields_in_rvalue(&assign.1, &all_field_names, &mut relied_fields);
                    }
                }
                for f in &relied_fields {
                    if private_field_set.contains(f) {
                        fields_relied_by_consumers.insert(f.clone());
                    }
                }
                let rule_vec: Vec<String> = rule_ids.into_iter().collect();
                let field_vec: Vec<String> = relied_fields.into_iter().collect();
                let pred_vec: Vec<String> = required_predicates.into_iter().collect();
                if has_private_fields && public_unsafe_fields.is_empty() && !field_vec.is_empty() {
                    inferred_invariant_hints.push(format!(
                        "{} `{}` relies on `Self.{{{}}}` under [{}].",
                        if is_drop { "Drop" } else { "Safe consumer" },
                        m_path,
                        field_vec.join(", "),
                        rule_vec.join(", ")
                    ));
                }
                safe_consumers_and_drop.push(ConsumerObligationSummary {
                    def_path: m_path,
                    is_drop,
                    rule_ids: rule_vec,
                    relied_fields: field_vec,
                    required_predicates: pred_vec,
                });
            }
        }
    }

    // General constructor-gated `#[target_feature]` capability-token invariant (collected for ALL structs):
    // if the struct has private fields (preventing external struct-literal construction)
    // and at least one constructor, compute the intersection of established target features
    // across ALL constructors (safe and unsafe).
    let guaranteed_target_features: Vec<String> =
        if has_private_fields && (!safe_constructors.is_empty() || !unsafe_constructors.is_empty())
        {
            let mut iter = safe_constructors
                .iter()
                .chain(unsafe_constructors.iter());
            let mut inter: BTreeSet<String> = iter
                .next()
                .map(|c| c.established_target_features.iter().cloned().collect())
                .unwrap_or_default();
            for ctor in iter {
                let cur: BTreeSet<&str> = ctor
                    .established_target_features
                    .iter()
                    .map(String::as_str)
                    .collect();
                inter.retain(|f| cur.contains(f.as_str()));
                if inter.is_empty() {
                    break;
                }
            }
            inter.into_iter().collect()
        } else {
            Vec::new()
        };

    // Prerequisite: `has_private_fields`; existence triggers E1–E4.
    let mut invariant_existence_triggers = Vec::new();
    if has_private_fields {
        if !safe_consumers_and_drop.is_empty() {
            invariant_existence_triggers.push("E1_SafeConsumerUsesUnsafe".to_string());
        }
        if !pure_safe_unsafe_methods.is_empty() {
            invariant_existence_triggers.push("E2_PureSafeUnsafeMethod".to_string());
        }
        if !guaranteed_target_features.is_empty() {
            invariant_existence_triggers.push("E3_ConstructorTargetFeature".to_string());
        }
        if !private_unsafe_fields.is_empty() {
            invariant_existence_triggers.push("E4_PrivateUnsafePrimitiveField".to_string());
        }
    }

    if !(has_private_fields && !invariant_existence_triggers.is_empty())
        && public_unsafe_fields.is_empty()
    {
        return None;
    }

    let has_closed_target_feature_token =
        has_private_fields && !guaranteed_target_features.is_empty();
    let encapsulation_closed = has_private_fields
        && public_unsafe_fields.is_empty()
        && !invariant_existence_triggers.is_empty();
    let adt_name = tcx.def_path_str(adt_def_id);
    if has_closed_target_feature_token {
        inferred_invariant_hints.push(format!(
            "Closed-encapsulation struct `{adt_name}` guarantees target feature(s) [{}] across all constructors (capability-token invariant).",
            guaranteed_target_features.join(", ")
        ));
    }

    // Rule B5 & B6: Only closed-encapsulation structs with unsafe wrapper fields and safe constructors
    // or safe consumers/Drop yield `verified_invariant_protected_fields` for auto-discharge.
    let verified_invariant_protected_fields: Vec<String> = if has_closed_unsafe_fields
        && (!safe_constructors.is_empty() || !safe_consumers_and_drop.is_empty())
    {
        private_unsafe_fields
            .iter()
            .filter(|f| {
                fields_relied_by_consumers.contains(*f) || fields_init_in_safe_ctor.contains(*f)
            })
            .cloned()
            .collect()
    } else {
        Vec::new()
    };

    Some(StructInvariantView {
        adt_name,
        encapsulation_closed,
        private_unsafe_fields,
        public_unsafe_fields,
        safe_constructors,
        unsafe_constructors,
        safe_mutators,
        unsafe_mutators,
        safe_consumers_and_drop,
        verified_invariant_protected_fields,
        guaranteed_target_features,
        invariant_existence_triggers,
        pure_safe_unsafe_methods,
        inferred_invariant_hints,
    })
}

fn collect_self_fields_in_place(
    place: &Place<'_>,
    all_field_names: &[String],
    out: &mut BTreeSet<String>,
) {
    if place.local == Local::from_usize(1) {
        for elem in place.projection.iter() {
            if let ProjectionElem::Field(fidx, _) = elem
                && let Some(name) = all_field_names.get(fidx.as_usize())
            {
                out.insert(name.clone());
            }
        }
    }
}

fn collect_self_fields_in_rvalue(
    rvalue: &Rvalue<'_>,
    all_field_names: &[String],
    out: &mut BTreeSet<String>,
) {
    match rvalue {
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p), ..)
        | Rvalue::Ref(_, _, p)
        | Rvalue::RawPtr(_, p)
        | Rvalue::CopyForDeref(p)
        | Rvalue::Discriminant(p) => collect_self_fields_in_place(p, all_field_names, out),
        Rvalue::Cast(_, Operand::Copy(p) | Operand::Move(p), _)
        | Rvalue::UnaryOp(_, Operand::Copy(p) | Operand::Move(p)) => {
            collect_self_fields_in_place(p, all_field_names, out);
        }
        Rvalue::BinaryOp(_, pair) => {
            if let Operand::Copy(p) | Operand::Move(p) = &pair.0 {
                collect_self_fields_in_place(p, all_field_names, out);
            }
            if let Operand::Copy(p) | Operand::Move(p) = &pair.1 {
                collect_self_fields_in_place(p, all_field_names, out);
            }
        }
        _ => {}
    }
}

// ============================================================================
// Stage II-A: MIR Compiler-Fact Environment (No SMT / No Z3)
// ============================================================================

/// Tracks pointer provenance/origin metadata for a MIR local.
#[derive(Debug, Clone)]
struct LocalPtrMeta<'tcx> {
    /// Whether this pointer originates from a local stack variable (not a function parameter).
    is_locally_fresh: bool,
    /// Original pointee alignment (in bytes) when derived from a local stack var or safe ref.
    source_align: Option<u64>,
    /// Whether derived from a caller parameter of index `param_idx`, and whether offset was applied.
    param_source: Option<(usize, bool)>,
    /// Whether derived from `self.<field>` (and whether an element-scaled offset was applied).
    self_field_source: Option<(String, bool)>,
    /// Canonical origin string (for matching prior stores to the same pointer).
    canonical_origin: String,
    /// Whether this pointer originates from an `UnsafeCell` field/wrapper (interior mutability:
    /// `&self` does NOT enforce aliasing immutability or exclusivity).
    from_unsafe_cell: bool,
    /// Pointee type if known.
    pointee_ty: Option<Ty<'tcx>>,
}

/// Information about a single whole-object MIR store (`*p = v` or `ptr::write(p, v)`).
#[derive(Debug, Clone)]
struct PriorStoreSite<'tcx> {
    bb: BasicBlock,
    stmt_idx: usize,
    target_origin: String,
    ptr_local: Option<Local>,
    stored_ty: Option<Ty<'tcx>>,
    is_valid_rust_value: bool,
}

struct MirFactEnv<'tcx> {
    /// Pointer origin / freshness / struct-field metadata per local.
    ptr_meta: HashMap<Local, LocalPtrMeta<'tcx>>,
    /// All whole-object store sites (`*p = v`, `ptr::write`, `MaybeUninit::write`) in the body.
    store_sites: Vec<PriorStoreSite<'tcx>>,
}

impl<'tcx> MirFactEnv<'tcx> {
    fn build(
        tcx: TyCtxt<'tcx>,
        root_def_id: DefId,
        body: &Body<'tcx>,
        origin_ctx: &BodyOriginContext,
        param_tys: &[Ty<'tcx>],
    ) -> Self {
        let mut ptr_meta: HashMap<Local, LocalPtrMeta<'tcx>> = HashMap::new();
        let mut store_sites: Vec<PriorStoreSite<'tcx>> = Vec::new();

        // Pre-pass (non-SSA soundness): count direct definitions and mutable address-takes
        // for every local so reassigned or mutably-borrowed locals are never pinned to their
        // first assignment in `ptr_meta`.
        let mut def_counts: HashMap<Local, usize> = HashMap::new();
        let mut mut_addressed: HashSet<Local> = HashSet::new();
        for bb in body.basic_blocks.iter() {
            for stmt in &bb.statements {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    let (lhs, rhs) = &**assign;
                    if lhs.projection.is_empty() {
                        *def_counts.entry(lhs.local).or_insert(0) += 1;
                    }
                    match rhs {
                        Rvalue::Ref(_, BorrowKind::Mut { .. }, p)
                        | Rvalue::RawPtr(RawPtrKind::Mut, p)
                            if p.projection.is_empty() =>
                        {
                            mut_addressed.insert(p.local);
                        }
                        _ => {}
                    }
                }
            }
            if let TerminatorKind::Call { destination, .. } = &bb.rapx_terminator().kind
                && destination.projection.is_empty()
            {
                *def_counts.entry(destination.local).or_insert(0) += 1;
            }
        }
        let can_track_local = |loc: Local| -> bool {
            let defs = def_counts.get(&loc).copied().unwrap_or(0);
            if loc.as_usize() >= 1 && loc.as_usize() <= body.arg_count {
                defs == 0 && !mut_addressed.contains(&loc)
            } else {
                defs == 1 && !mut_addressed.contains(&loc)
            }
        };

        // Seed entry parameter locals `_1..=_arg_count`.
        for arg_idx in 0..body.arg_count {
            let local = Local::from_usize(arg_idx + 1);
            let origin = origin_ctx
                .local_origins
                .get(&local)
                .cloned()
                .unwrap_or_else(|| format!("param:{arg_idx}"));
            let trackable = can_track_local(local);

            if let Some(&pty) = param_tys.get(arg_idx)
                && trackable
            {
                let p_pointee = extract_pointee_ty(tcx, pty);
                let src_align = p_pointee
                    .and_then(|pt| layout_of_ty(tcx, root_def_id, pt))
                    .map(|l| l.align.bytes());
                ptr_meta.insert(
                    local,
                    LocalPtrMeta {
                        is_locally_fresh: false,
                        source_align: src_align,
                        param_source: Some((arg_idx, false)),
                        self_field_source: None,
                        canonical_origin: origin,
                        from_unsafe_cell: ub_rules::ty_contains_direct_unsafe_cell(tcx, pty, 0),
                        pointee_ty: p_pointee,
                    },
                );
            }
        }

        // Track locals whose addresses come from local stack slots (`local > arg_count`).
        let is_stack_local = |loc: Local| loc.as_usize() > body.arg_count;

        // 4 relaxation passes over statements & call terminators to build pointer provenance metadata.
        for _pass in 0..4 {
            for bb in body.basic_blocks.iter() {
                for stmt in &bb.statements {
                    let StatementKind::Assign(assign) = &stmt.kind else {
                        continue;
                    };
                    let (lhs, rhs) = &**assign;
                    if !lhs.projection.is_empty() {
                        continue;
                    }
                    let lhs_local = lhs.local;
                    if !can_track_local(lhs_local) {
                        continue;
                    }

                    match rhs {
                        Rvalue::Use(op, ..) | Rvalue::Cast(_, op, _) => {
                            if let Operand::Copy(p) | Operand::Move(p) = op {
                                propagate_place_ptr_meta(
                                    tcx,
                                    root_def_id,
                                    body,
                                    p,
                                    lhs_local,
                                    origin_ctx,
                                    &mut ptr_meta,
                                );
                            }
                        }
                        Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p) => {
                            if p.projection.is_empty() && is_stack_local(p.local) {
                                let base_ty = body.local_decls[p.local].ty;
                                let inner_ty =
                                    unwrap_maybe_uninit_ty(tcx, base_ty).unwrap_or(base_ty);
                                let align = layout_of_ty(tcx, root_def_id, inner_ty)
                                    .map(|l| l.align.bytes());
                                let origin = format!("local:{:?}", p.local);
                                ptr_meta.insert(
                                    lhs_local,
                                    LocalPtrMeta {
                                        is_locally_fresh: true,
                                        source_align: align,
                                        param_source: None,
                                        self_field_source: None,
                                        canonical_origin: origin,
                                        from_unsafe_cell: ub_rules::ty_contains_direct_unsafe_cell(
                                            tcx, base_ty, 0,
                                        ),
                                        pointee_ty: Some(inner_ty),
                                    },
                                );
                            } else {
                                propagate_place_ptr_meta(
                                    tcx,
                                    root_def_id,
                                    body,
                                    p,
                                    lhs_local,
                                    origin_ctx,
                                    &mut ptr_meta,
                                );
                            }
                        }
                        Rvalue::CopyForDeref(p) => {
                            propagate_place_ptr_meta(
                                tcx,
                                root_def_id,
                                body,
                                p,
                                lhs_local,
                                origin_ctx,
                                &mut ptr_meta,
                            );
                        }
                        _ => {}
                    }
                }

                // Terminator calls: `as_ptr`/`as_mut_ptr`/`cast*`/`get`, `add`/`sub`/`offset`.
                if let TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    ..
                } = &bb.rapx_terminator().kind
                    && destination.projection.is_empty()
                    && can_track_local(destination.local)
                    && let Some(callee_id) = dep_callee_def_id(func)
                {
                    let dst = destination.local;
                    let path = tcx.def_path_str(callee_id);
                    if let Some(arg0) = args.first()
                        && let Operand::Copy(p) | Operand::Move(p) = &arg0.node
                    {
                        if path.ends_with("::as_ptr")
                            || path.ends_with("::as_mut_ptr")
                            || path.ends_with("::cast")
                            || path.ends_with("::cast_const")
                            || path.ends_with("::cast_mut")
                            || path.ends_with("::get")
                        {
                            if let Some(mut meta) = ptr_meta.get(&p.local).cloned() {
                                if path.ends_with("::as_mut_ptr") || path.ends_with("::as_ptr") {
                                    if let Some(dst_pt) =
                                        extract_pointee_ty(tcx, body.local_decls[dst].ty)
                                    {
                                        meta.pointee_ty = Some(dst_pt);
                                    }
                                }
                                if path.contains("UnsafeCell") || path.contains("unsafe_cell") {
                                    meta.from_unsafe_cell = true;
                                }
                                ptr_meta.entry(dst).or_insert(meta);
                            }
                        } else if (path.ends_with("::add")
                            || path.ends_with("::sub")
                            || path.ends_with("::offset")
                            || path.ends_with("::wrapping_add")
                            || path.ends_with("::wrapping_sub"))
                            && (path.contains("ptr::") || path.contains("NonNull"))
                        {
                            // Element-scaled pointer arithmetic preserves `self.<field>` base
                            // alignment (modulo T), but marks `is_offset = true` so bounds/init
                            // are NOT discharged!
                            if let Some(mut meta) = ptr_meta.get(&p.local).cloned() {
                                meta.is_locally_fresh = false;
                                if let Some((idx, _)) = meta.param_source {
                                    meta.param_source = Some((idx, true));
                                }
                                if let Some((fname, _)) = meta.self_field_source {
                                    meta.self_field_source = Some((fname, true));
                                }
                                meta.canonical_origin =
                                    ub_rules::append_offset_origin(&meta.canonical_origin);
                                if path.contains("UnsafeCell") || path.contains("unsafe_cell") {
                                    meta.from_unsafe_cell = true;
                                }
                                ptr_meta.entry(dst).or_insert(meta);
                            }
                        }
                    }
                }
            }
        }

        // Record only whole-object store sites (`*ptr = val`, `ptr::write*`, `MaybeUninit::write`)
        // together with their concrete written type `stored_ty` for sound `DominatingPriorStore`.
        for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
            for (stmt_idx, stmt) in bb.statements.iter().enumerate() {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    let (lhs, _) = &**assign;
                    if lhs.projection.len() == 1
                        && matches!(lhs.projection[0], ProjectionElem::Deref)
                    {
                        let base_ty = body.local_decls[lhs.local].ty;
                        if let TyKind::RawPtr(inner_ty, _) = base_ty.kind() {
                            let canonical = ptr_meta
                                .get(&lhs.local)
                                .map(|m| m.canonical_origin.clone())
                                .or_else(|| origin_ctx.local_origins.get(&lhs.local).cloned())
                                .unwrap_or_else(|| format!("local:{:?}", lhs.local));
                            store_sites.push(PriorStoreSite {
                                bb: bb_idx,
                                stmt_idx,
                                target_origin: normalize_ptr_origin(&canonical),
                                ptr_local: Some(lhs.local),
                                stored_ty: Some(*inner_ty),
                                is_valid_rust_value: !is_maybe_uninit_ty(tcx, *inner_ty),
                            });
                        }
                    }
                }
            }
            if let TerminatorKind::Call { func, args, .. } = &bb.rapx_terminator().kind
                && let Some(callee_id) = dep_callee_def_id(func)
            {
                let path = tcx.def_path_str(callee_id).to_ascii_lowercase();
                let is_write_call = path.ends_with("::write")
                    || path.ends_with("::write_volatile")
                    || path.ends_with("::write_unaligned");
                if is_write_call
                    && (path.contains("ptr::")
                        || path.contains("nonnull")
                        || path.contains("maybeuninit")
                        || path.contains("maybe_uninit"))
                    && let Some(arg0) = args.first()
                {
                    let (ptr_local, canonical) = match &arg0.node {
                        Operand::Copy(p) | Operand::Move(p) => {
                            let orig = ptr_meta
                                .get(&p.local)
                                .map(|m| m.canonical_origin.clone())
                                .or_else(|| origin_ctx.local_origins.get(&p.local).cloned())
                                .unwrap_or_else(|| format!("local:{:?}", p.local));
                            (Some(p.local), orig)
                        }
                        _ => (None, String::new()),
                    };
                    let stored_ty = args.get(1).map(|a| a.node.ty(body, tcx));
                    if !canonical.is_empty() {
                        store_sites.push(PriorStoreSite {
                            bb: bb_idx,
                            stmt_idx: bb.statements.len(),
                            target_origin: normalize_ptr_origin(&canonical),
                            ptr_local,
                            stored_ty,
                            is_valid_rust_value: stored_ty
                                .is_some_and(|st| !is_maybe_uninit_ty(tcx, st)),
                        });
                    }
                }
            }
        }

        MirFactEnv {
            ptr_meta,
            store_sites,
        }
    }
}

fn propagate_place_ptr_meta<'tcx>(
    tcx: TyCtxt<'tcx>,
    root_def_id: DefId,
    body: &Body<'tcx>,
    place: &Place<'tcx>,
    lhs_local: Local,
    origin_ctx: &BodyOriginContext,
    ptr_meta: &mut HashMap<Local, LocalPtrMeta<'tcx>>,
) {
    if place.projection.is_empty() {
        if let Some(meta) = ptr_meta.get(&place.local).cloned() {
            ptr_meta.entry(lhs_local).or_insert(meta);
        }
        return;
    }

    // Check `(*self).<field>` or `self.<field>` access on param 0 (`_1`).
    if place.local == Local::from_usize(1) {
        let mut cur_ty = body.local_decls[place.local].ty;
        let mut found_field: Option<(String, Ty<'tcx>)> = None;
        for elem in place.projection.iter() {
            match elem {
                ProjectionElem::Deref => {
                    cur_ty = match cur_ty.kind() {
                        TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => *inner,
                        TyKind::Adt(adt, args) if adt.is_box() => args.type_at(0),
                        _ => cur_ty,
                    };
                }
                ProjectionElem::Field(fidx, fty) => {
                    if let TyKind::Adt(adt, _) = cur_ty.kind()
                        && adt.is_struct()
                    {
                        let fname = adt
                            .non_enum_variant()
                            .fields
                            .get(fidx)
                            .map(|f| f.name.to_string())
                            .unwrap_or_else(|| fidx.as_usize().to_string());
                        found_field = Some((fname, fty));
                    }
                    cur_ty = fty;
                }
                _ => {}
            }
        }
        if let Some((fname, fty)) = found_field {
            let p_pointee = extract_pointee_ty(tcx, fty);
            let src_align = p_pointee
                .and_then(|pt| layout_of_ty(tcx, root_def_id, pt))
                .map(|l| l.align.bytes());
            let base = origin_ctx
                .local_origins
                .get(&Local::from_usize(1))
                .cloned()
                .unwrap_or_else(|| "param:0(self)".to_string());
            ptr_meta.entry(lhs_local).or_insert(LocalPtrMeta {
                is_locally_fresh: false,
                source_align: src_align,
                param_source: None,
                self_field_source: Some((fname.clone(), false)),
                canonical_origin: format!("{base}.{fname}"),
                from_unsafe_cell: ub_rules::ty_contains_direct_unsafe_cell(tcx, fty, 0),
                pointee_ty: p_pointee,
            });
        }
    }
}

// ============================================================================
// Dominating Prior Store Checker with Rule B1 Conservative Invalidation
// ============================================================================

fn find_dominating_prior_store<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    fact_env: &MirFactEnv<'tcx>,
    site_bb: BasicBlock,
    site_stmt_idx: usize,
    target_origin: &str,
    expected_ty: Option<Ty<'tcx>>,
) -> Option<String> {
    let exp_ty = expected_ty?;
    let norm_target = normalize_ptr_origin(target_origin);
    let dominators = body.basic_blocks.dominators();
    if !dominators.is_reachable(site_bb) {
        return None;
    }

    for store in &fact_env.store_sites {
        if store.target_origin != norm_target
            || !store.is_valid_rust_value
            || store.stored_ty != Some(exp_ty)
        {
            continue;
        }
        // Must strictly dominate `(site_bb, site_stmt_idx)`.
        let strictly_before = if store.bb == site_bb {
            store.stmt_idx < site_stmt_idx
        } else {
            dominators.dominates(store.bb, site_bb)
        };
        if !strictly_before {
            continue;
        }
        if !has_intervening_invalidation(
            tcx,
            body,
            store.bb,
            store.stmt_idx,
            site_bb,
            site_stmt_idx,
            store.ptr_local,
        ) {
            return Some(format!(
                "Dominating store to `{norm_target}` at {:?}[{}] with no intervening drop/dealloc/opaque call.",
                store.bb, store.stmt_idx
            ));
        }
    }
    None
}

/// Rule B1: Conservatively inspect EVERY statement/terminator on ANY path from
/// `(store_bb, store_idx)` to `(site_bb, site_stmt_idx)`. If any drop, dealloc,
/// opaque call, or base pointer reassignment occurs in between, return `true` (invalidated).
fn has_intervening_invalidation<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    store_bb: BasicBlock,
    store_idx: usize,
    site_bb: BasicBlock,
    site_stmt_idx: usize,
    ptr_local: Option<Local>,
) -> bool {
    if store_bb == site_bb {
        for idx in (store_idx + 1)..site_stmt_idx.min(body.basic_blocks[site_bb].statements.len()) {
            if stmt_invalidates_store(&body.basic_blocks[site_bb].statements[idx], ptr_local) {
                return true;
            }
        }
        return false;
    }

    // Forward reachability from `store_bb` (stopping at `site_bb`).
    let mut fwd_reach: HashSet<BasicBlock> = HashSet::new();
    let mut q = VecDeque::new();
    fwd_reach.insert(store_bb);
    q.push_back(store_bb);
    while let Some(b) = q.pop_front() {
        if b == site_bb {
            continue;
        }
        for succ in body.basic_blocks[b].rapx_terminator().successors() {
            if fwd_reach.insert(succ) {
                q.push_back(succ);
            }
        }
    }

    // Backward reachability from `site_bb` inside `fwd_reach`.
    let preds = body.basic_blocks.predecessors();
    let mut on_path: HashSet<BasicBlock> = HashSet::new();
    on_path.insert(site_bb);
    q.push_back(site_bb);
    while let Some(b) = q.pop_front() {
        if b == store_bb {
            continue;
        }
        for &p in &preds[b] {
            if fwd_reach.contains(&p) && on_path.insert(p) {
                q.push_back(p);
            }
        }
    }

    for &b in &on_path {
        let bb_data = &body.basic_blocks[b];
        let start_stmt = if b == store_bb { store_idx + 1 } else { 0 };
        let end_stmt = if b == site_bb {
            site_stmt_idx.min(bb_data.statements.len())
        } else {
            bb_data.statements.len()
        };
        for idx in start_stmt..end_stmt {
            if stmt_invalidates_store(&bb_data.statements[idx], ptr_local) {
                return true;
            }
        }
        // Check terminator of `b` unless `b == site_bb` (or `b == store_bb` when store itself was the terminator).
        let check_term = b != site_bb && !(b == store_bb && store_idx >= bb_data.statements.len());
        if check_term && terminator_invalidates_store(tcx, &bb_data.rapx_terminator().kind) {
            return true;
        }
    }

    false
}

fn stmt_invalidates_store(stmt: &rustc_middle::mir::Statement<'_>, ptr_local: Option<Local>) -> bool {
    if let StatementKind::Assign(assign) = &stmt.kind {
        let (lhs, _) = &**assign;
        if let Some(pl) = ptr_local
            && lhs.local == pl
            && lhs.projection.is_empty()
        {
            return true;
        }
    }
    false
}

fn terminator_invalidates_store<'tcx>(tcx: TyCtxt<'tcx>, kind: &TerminatorKind<'tcx>) -> bool {
    match kind {
        TerminatorKind::Drop { .. } | TerminatorKind::InlineAsm { .. } => true,
        TerminatorKind::Call { func, .. } => {
            let Some(callee_id) = dep_callee_def_id(func) else {
                return true;
            };
            let path = tcx.def_path_str(callee_id).to_ascii_lowercase();
            // Only allow pure side-effect-free inspection helpers between store and load.
            let is_pure_helper = path.ends_with("::is_null")
                || path.ends_with("::as_ptr")
                || path.ends_with("::as_mut_ptr")
                || path.ends_with("::cast")
                || path.ends_with("::cast_const")
                || path.ends_with("::cast_mut")
                || path.ends_with("::len")
                || path.ends_with("::addr");
            !is_pure_helper
        }
        _ => false,
    }
}

// ============================================================================
// Core Atomic Predicate Attribution Evaluator (Rules B1–B6, 5 Compiler Certificates)
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn evaluate_atomic_predicate<'tcx>(
    tcx: TyCtxt<'tcx>,
    root_def_id: DefId,
    obl: &GuardedObligation,
    pred: &AtomicPredicate,
    params: &[ParamInfo],
    param_tys: &[Ty<'tcx>],
    root_body_ctx: Option<&(&'tcx Body<'tcx>, BodyOriginContext, MirFactEnv<'tcx>)>,
    body_def_ids: &HashMap<String, DefId>,
    site_bb: Option<BasicBlock>,
    struct_view: Option<&StructInvariantView>,
    has_params: bool,
    root_has_self: bool,
) -> PredicateVerdict {
    let path_guard = obl.guard.branch_conditions.clone();

    // Helper to build a discharged verdict with strict Miri falsification probe flag.
    let discharged = |cert_kind: &str, detail: String| -> PredicateVerdict {
        let probe = cert_kind != "StaticParamType" && has_params;
        PredicateVerdict {
            predicate_id: pred.id.clone(),
            slot_id: pred.slot_id.clone(),
            status: "discharged".to_string(),
            certificate_kind: Some(cert_kind.to_string()),
            certificate_detail: detail,
            path_guard: path_guard.clone(),
            miri_falsification_probe_applicable: probe,
        }
    };

    // Helper to build residual vs conditional_residual (Rule B3).
    let residual = |reason: String| -> PredicateVerdict {
        let status = if path_guard.is_empty() {
            "residual"
        } else {
            "conditional_residual"
        };
        PredicateVerdict {
            predicate_id: pred.id.clone(),
            slot_id: pred.slot_id.clone(),
            status: status.to_string(),
            certificate_kind: None,
            certificate_detail: reason,
            path_guard: path_guard.clone(),
            miri_falsification_probe_applicable: false,
        }
    };

    // Identify primary pointer/value operand for this obligation.
    // CRITICAL: Only look up `fact_env.ptr_meta` in `root_body_ctx` when `obl.site.depth == 0`
    // so callee local indices (e.g. `_5` at depth 1) never collide with root locals!
    let depth0_body_ctx = root_body_ctx.filter(|_| obl.site.depth == 0);
    let primary_op = select_primary_operand(obl, &pred.id);
    let primary_origin = primary_op
        .map(|o| o.entry_origin.as_str())
        .unwrap_or("");
    let primary_local = primary_op.and_then(|o| extract_mir_local(&o.mir_expr));
    let ptr_meta = depth0_body_ctx
        .and_then(|(_, _, fact_env)| primary_local.and_then(|l| fact_env.ptr_meta.get(&l)));

    // Resolve concrete pointee type strictly from the MIR body that OWNS `obl.site`
    // (root body at depth 0, or exact callee body from `body_def_ids` at depth > 0).
    let site_owner_def_id = if obl.site.depth == 0 {
        Some(root_def_id)
    } else {
        body_def_ids.get(&obl.site.caller_def_path).copied()
    };
    let site_body = if obl.site.depth == 0 {
        root_body_ctx.map(|(b, _, _)| *b)
    } else {
        site_owner_def_id
            .filter(|&did| tcx.is_mir_available(did))
            .map(|did| tcx.optimized_mir(did))
    };
    let layout_owner_def_id = site_owner_def_id.unwrap_or(root_def_id);
    let pointee_ty: Option<Ty<'tcx>> =
        resolve_obligation_pointee_ty(tcx, obl, primary_op, site_body, ptr_meta);
    let pointee_layout = pointee_ty.and_then(|pt| layout_of_ty(tcx, layout_owner_def_id, pt));
    let op_layout = primary_op.and_then(|o| o.layout.as_ref());
    let proven_zero_byte_ty = pointee_ty
        .is_some_and(|pt| ub_rules::is_proven_zero_byte_pointee(tcx, layout_owner_def_id, pt))
        || op_layout.is_some_and(|l| l.is_zst);
    let proven_align_one_ty = pointee_ty
        .is_some_and(|pt| ub_rules::is_proven_align_one_pointee(tcx, layout_owner_def_id, pt))
        || op_layout.is_some_and(|l| l.align_bytes == Some(1));
    let pointee_align_bytes = pointee_layout
        .map(|l| l.align.bytes())
        .or_else(|| op_layout.and_then(|l| l.align_bytes));

    match pred.id.as_str() {
        // --------------------------------------------------------------------
        // 1. `ptr_non_null`
        // --------------------------------------------------------------------
        "ptr_non_null" => {
            // Cert: StaticParamType — `&T`, `&mut T`, `Box<T>`, or `NonNull<T>` (Rule B2)
            if let Some(op) = primary_op
                && op
                    .wrapper_tags
                    .iter()
                    .any(|t| matches!(t.as_str(), "non_null" | "shared_ref" | "mut_ref"))
            {
                return discharged(
                    "StaticParamType",
                    format!(
                        "Operand `{}` carries static non-null type `{}`.",
                        op.entry_origin, op.ty
                    ),
                );
            }
            if let Some((pidx, is_offset)) = ptr_meta.and_then(|m| m.param_source)
                && !is_offset
                && let Some(&pty) = param_tys.get(pidx)
                && is_statically_non_null_ty(tcx, pty)
            {
                let pname = params.get(pidx).map(|p| p.name.as_str()).unwrap_or("_");
                return discharged(
                    "StaticParamType",
                    format!(
                        "Pointer derives directly from statically non-null parameter `{pname}: {pty}`."
                    ),
                );
            }
            // Cert: LocallyFreshSource
            if ptr_meta.is_some_and(|m| m.is_locally_fresh) {
                return discharged(
                    "LocallyFreshSource",
                    format!(
                        "Pointer `{primary_origin}` derives directly from a local stack allocation."
                    ),
                );
            }
            // Cert: CheckedStructInvariant (Rule B5 & B6)
            if let Some(detail) = check_struct_invariant_for_ptr(
                struct_view,
                ptr_meta,
                /* allow_offset */ false,
            ) {
                return discharged("CheckedStructInvariant", detail);
            }

            residual(
                "Pointer non-nullness is not statically enforced by types, freshness, or closed struct invariants."
                    .to_string(),
            )
        }

        // --------------------------------------------------------------------
        // 2. `ptr_aligned` (Rule B2: ONLY statically known `align == 1`, NEVER `size == 0` or `dyn Trait`!)
        // --------------------------------------------------------------------
        "ptr_aligned" => {
            if proven_align_one_ty {
                let ty_desc = pointee_ty
                    .map(|t| t.to_string())
                    .or_else(|| op_layout.map(|l| l.target_ty.clone()))
                    .unwrap_or_default();
                return discharged(
                    "TypeLayoutIdentity",
                    format!(
                        "Pointee type `{ty_desc}` has static `align_of == 1` (every address is trivially aligned)."
                    ),
                );
            }
            // Cert: StaticParamType (safe `&T`/`&mut T`/`Box<T>` ONLY — NEVER `NonNull<T>` per Rule B2!)
            if let Some((pidx, is_offset)) = ptr_meta.and_then(|m| m.param_source)
                && !is_offset
                && let Some(&pty) = param_tys.get(pidx)
                && is_safe_ref_or_box_ty(pty)
                && align_compatible(ptr_meta.and_then(|m| m.source_align), pointee_align_bytes)
            {
                let pname = params.get(pidx).map(|p| p.name.as_str()).unwrap_or("_");
                return discharged(
                    "StaticParamType",
                    format!(
                        "Pointer derives from safe reference/Box parameter `{pname}: {pty}` with compatible alignment."
                    ),
                );
            }
            // Cert: LocallyFreshSource (stack variable of compatible alignment)
            if let Some(meta) = ptr_meta
                && meta.is_locally_fresh
                && align_compatible(meta.source_align, pointee_align_bytes)
            {
                return discharged(
                    "LocallyFreshSource",
                    format!(
                        "Pointer `{primary_origin}` derives from a properly aligned local stack slot."
                    ),
                );
            }
            // Cert: CheckedStructInvariant (Rule B5 & B6; element-scaled `add`/`sub` preserves alignment of T!)
            if let Some(detail) = check_struct_invariant_for_ptr(
                struct_view,
                ptr_meta,
                /* allow_offset */ true,
            ) {
                return discharged("CheckedStructInvariant", detail);
            }

            if let Some(layout) = pointee_layout
                && layout.is_sized()
                && layout.size.bytes() == 0
                && layout.align.bytes() > 1
            {
                return residual(format!(
                    "Rule B2: Pointee `{}` is a ZST with `align_of == {} > 1`; alignment MUST remain residual.",
                    pointee_ty.map(|t| t.to_string()).unwrap_or_default(),
                    layout.align.bytes()
                ));
            }
            residual(
                "Pointer alignment is not statically guaranteed (`align_of > 1` or generic `T`)."
                    .to_string(),
            )
        }

        // --------------------------------------------------------------------
        // 3. `ptr_allocated_in_bounds`
        // --------------------------------------------------------------------
        "ptr_allocated_in_bounds" => {
            if proven_zero_byte_ty {
                let ty_desc = pointee_ty
                    .map(|t| t.to_string())
                    .or_else(|| op_layout.map(|l| l.target_ty.clone()))
                    .unwrap_or_default();
                return discharged(
                    "TypeLayoutIdentity",
                    format!(
                        "Pointee `{ty_desc}` is statically zero-byte (`size_of == 0`); zero-byte access requires no live allocation."
                    ),
                );
            }
            if let Some(detail) = is_literal_zero_len(obl) {
                return discharged("TypeLayoutIdentity", detail);
            }
            // Cert: StaticParamType (safe `&T`/`&mut T`/`Box<T>` without offset — NEVER `NonNull<T>`)
            if let Some((pidx, is_offset)) = ptr_meta.and_then(|m| m.param_source)
                && !is_offset
                && let Some(&pty) = param_tys.get(pidx)
                && is_safe_ref_or_box_ty(pty)
                && !is_slice_ref_ty(pty)
            {
                let pname = params.get(pidx).map(|p| p.name.as_str()).unwrap_or("_");
                return discharged(
                    "StaticParamType",
                    format!(
                        "Pointer derives directly from safe reference/Box parameter `{pname}: {pty}`."
                    ),
                );
            }
            // Cert: LocallyFreshSource
            if ptr_meta.is_some_and(|m| m.is_locally_fresh) {
                return discharged(
                    "LocallyFreshSource",
                    format!(
                        "Pointer `{primary_origin}` points to a live local stack allocation."
                    ),
                );
            }
            // Cert: CheckedStructInvariant ONLY when NO caller-controlled offset was added!
            if let Some(detail) = check_struct_invariant_for_ptr(
                struct_view,
                ptr_meta,
                /* allow_offset */ false,
            ) {
                return discharged("CheckedStructInvariant", detail);
            }

            residual(
                "Live allocation bounds are not statically proven for this pointer access."
                    .to_string(),
            )
        }

        // --------------------------------------------------------------------
        // 4. `ptr_writable_provenance`
        // --------------------------------------------------------------------
        "ptr_writable_provenance" => {
            if proven_zero_byte_ty {
                return discharged(
                    "TypeLayoutIdentity",
                    "Zero-byte write (`size_of == 0`) is not a memory mutation.".to_string(),
                );
            }
            if let Some(detail) = is_literal_zero_len(obl) {
                return discharged("TypeLayoutIdentity", detail);
            }
            if ptr_meta.is_some_and(|m| m.is_locally_fresh) {
                return discharged(
                    "LocallyFreshSource",
                    "Local stack variable provides writable provenance.".to_string(),
                );
            }
            if let Some((pidx, is_offset)) = ptr_meta.and_then(|m| m.param_source)
                && !is_offset
                && let Some(&pty) = param_tys.get(pidx)
                && is_writable_ref_or_box_ty(tcx, pty)
            {
                let pname = params.get(pidx).map(|p| p.name.as_str()).unwrap_or("_");
                return discharged(
                    "StaticParamType",
                    format!(
                        "Parameter `{pname}: {pty}` statically provides writable provenance."
                    ),
                );
            }
            residual("Writable provenance must be ensured by caller.".to_string())
        }

        // --------------------------------------------------------------------
        // 5. `mem_initialized`
        // --------------------------------------------------------------------
        "mem_initialized" => {
            if obl.validity_sensitivity == "uninit_allowed" {
                return discharged(
                    "TypeLayoutIdentity",
                    "Pointee type permits uninitialized bytes (`MaybeUninit` / ZST).".to_string(),
                );
            }
            if proven_zero_byte_ty {
                return discharged(
                    "TypeLayoutIdentity",
                    "Pointee is statically zero-byte (`size_of == 0`); 0 bytes are read.".to_string(),
                );
            }
            if let Some(detail) = is_literal_zero_len(obl) {
                return discharged("TypeLayoutIdentity", detail);
            }
            // Cert: StaticParamType (safe `&T`/`&mut T`/`Box<T>` where `T` is not `MaybeUninit`)
            if let Some((pidx, is_offset)) = ptr_meta.and_then(|m| m.param_source)
                && !is_offset
                && let Some(&pty) = param_tys.get(pidx)
                && is_safe_ref_or_box_ty(pty)
                && !is_slice_ref_ty(pty)
                && extract_pointee_ty(tcx, pty).is_some_and(|pt| !is_maybe_uninit_ty(tcx, pt))
            {
                let pname = params.get(pidx).map(|p| p.name.as_str()).unwrap_or("_");
                return discharged(
                    "StaticParamType",
                    format!(
                        "Safe reference/Box parameter `{pname}: {pty}` statically guarantees initialized pointee."
                    ),
                );
            }
            // Cert: DominatingPriorStore (with Rule B1 invalidation check + whole-object matching `pointee_ty`!)
            if let (Some((body, _, fact_env)), Some(bb)) = (depth0_body_ctx, site_bb) {
                let target = ptr_meta
                    .map(|m| m.canonical_origin.as_str())
                    .unwrap_or(primary_origin);
                if !target.is_empty()
                    && let Some(detail) = find_dominating_prior_store(
                        tcx,
                        body,
                        fact_env,
                        bb,
                        obl.site.stmt_idx,
                        target,
                        pointee_ty,
                    )
                {
                    return discharged("DominatingPriorStore", detail);
                }
            }

            residual("Pointed-to memory initialization is not established by a dominating store or safe reference.".to_string())
        }

        // --------------------------------------------------------------------
        // 6. `val_bit_valid`
        // --------------------------------------------------------------------
        "val_bit_valid" => {
            if obl.validity_sensitivity == "uninit_allowed" {
                return discharged(
                    "TypeLayoutIdentity",
                    "Target/pointee type permits arbitrary uninitialized bits.".to_string(),
                );
            }
            if obl.validity_sensitivity == "arbitrary_init_bits" {
                return discharged(
                    "TypeLayoutIdentity",
                    "Target/pointee type accepts all initialized bit patterns (integer/float/thin raw ptr).".to_string(),
                );
            }
            // For loads: DominatingPriorStore writes a valid Rust value of matching type `T`.
            if obl.rule_id != "C3.1_TransmuteAndValidity"
                && let (Some((body, _, fact_env)), Some(bb)) = (depth0_body_ctx, site_bb)
            {
                let target = ptr_meta
                    .map(|m| m.canonical_origin.as_str())
                    .unwrap_or(primary_origin);
                if !target.is_empty()
                    && let Some(detail) = find_dominating_prior_store(
                        tcx,
                        body,
                        fact_env,
                        bb,
                        obl.site.stmt_idx,
                        target,
                        pointee_ty,
                    )
                {
                    return discharged("DominatingPriorStore", detail);
                }
            }

            residual("Target type has restricted bit-validity invariants; verify any dominating guards or caller guarantees in Stage III.".to_string())
        }

        // --------------------------------------------------------------------
        // 7. `no_uninit_padding_read` (for `C3.1_TransmuteAndValidity`)
        // --------------------------------------------------------------------
        "no_uninit_padding_read" => {
            if let Some((body, _, _)) = depth0_body_ctx
                && let Some(src_ty) = resolve_transmute_src_ty(tcx, obl, body, site_bb)
                && ty_has_no_uninit_padding(tcx, src_ty)
            {
                return discharged(
                    "TypeLayoutIdentity",
                    format!(
                        "Source type `{src_ty}` is a concrete scalar/primitive with zero padding bytes."
                    ),
                );
            }
            residual("Source type may contain padding or uninitialized bytes.".to_string())
        }

        // --------------------------------------------------------------------
        // 8. Aliasing & race-freedom predicates
        // --------------------------------------------------------------------
        "alias_no_conflict"
        | "alias_no_racing_write"
        | "alias_immutable_for_lifetime"
        | "alias_exclusive_mut"
        | "alias_sync_no_data_race" => {
            if ptr_meta.is_some_and(|m| m.is_locally_fresh) {
                return discharged(
                    "LocallyFreshSource",
                    "Local non-escaping stack slot has no conflicting aliases or concurrent races.".to_string(),
                );
            }
            residual("Aliasing/exclusivity/race-freedom cannot be statically discharged from receiver invariants alone; defer to Stage III Agent/Miri.".to_string())
        }

        // --------------------------------------------------------------------
        // 9. `assume_or_arith_bounds_hold` (`C6.1_UncheckedIntrinsic`)
        // --------------------------------------------------------------------
        "assume_or_arith_bounds_hold" => residual(
            "Unchecked intrinsic/index/arithmetic precondition requires source-level guard review or Stage III Miri verification."
                .to_string(),
        ),

        // --------------------------------------------------------------------
        // 9b. `slice_byte_len_le_isize_max` (`C2.3_WidePtrMeta`)
        // --------------------------------------------------------------------
        "slice_byte_len_le_isize_max" => {
            if proven_zero_byte_ty {
                let ty_desc = pointee_ty
                    .map(|t| t.to_string())
                    .or_else(|| op_layout.map(|l| l.target_ty.clone()))
                    .unwrap_or_default();
                return discharged(
                    "TypeLayoutIdentity",
                    format!(
                        "Slice element `{ty_desc}` is zero-sized (`size_of == 0`); `len * 0 <= isize::MAX` always holds."
                    ),
                );
            }
            if let Some(detail) = is_literal_zero_len(obl) {
                return discharged("TypeLayoutIdentity", detail);
            }
            residual("Slice total byte size `len * size_of::<T>() <= isize::MAX` is not statically bounded.".to_string())
        }

        // --------------------------------------------------------------------
        // 9c. `target_feature_enabled` (`C6.2_TargetFeatureAndFnPtrAbi`)
        // --------------------------------------------------------------------
        "target_feature_enabled" => {
            if root_has_self
                && let Some(view) = struct_view
                && view.encapsulation_closed
                && !view.guaranteed_target_features.is_empty()
                && !obl.required_target_features.is_empty()
                && obl
                    .required_target_features
                    .iter()
                    .all(|req| view.guaranteed_target_features.iter().any(|g| g == req))
            {
                let mut verdict = discharged(
                    "CheckedStructInvariant",
                    format!(
                        "Closed-encapsulation capability-token struct `{}` guarantees target feature(s) [{}] across all constructors.",
                        view.adt_name,
                        obl.required_target_features.join(", ")
                    ),
                );
                // Constructor-gated capability token is verified by construction invariants;
                // probing `¬target_feature` on `&self` would bypass construction.
                verdict.miri_falsification_probe_applicable = false;
                return verdict;
            }
            residual("Required target feature(s) must be supported by the executing target/CPU and are not guaranteed by a closed receiver invariant.".to_string())
        }

        // --------------------------------------------------------------------
        // 10. All other predicates remain conservatively residual (Rule B1)
        // --------------------------------------------------------------------
        _ => residual(format!(
            "Rule B1: No compiler-fact Stage II certificate applies to predicate `{}`.",
            pred.id
        )),
    }
}

fn check_struct_invariant_for_ptr(
    struct_view: Option<&StructInvariantView>,
    ptr_meta: Option<&LocalPtrMeta<'_>>,
    allow_offset: bool,
) -> Option<String> {
    let view = struct_view?;
    if !view.encapsulation_closed || view.verified_invariant_protected_fields.is_empty() {
        return None;
    }
    let (fname, is_offset) = ptr_meta.and_then(|m| m.self_field_source.as_ref())?;
    if (*is_offset && !allow_offset) || !view.verified_invariant_protected_fields.contains(fname) {
        return None;
    }
    Some(format!(
        "Closed-encapsulation struct `{}` protects private field `self.{fname}` via safe constructors/consumers/Drop.",
        view.adt_name
    ))
}

fn is_literal_zero_len(obl: &GuardedObligation) -> Option<String> {
    let len_op = obl
        .operands
        .iter()
        .find(|o| o.role == "count" || (obl.rule_id == "C2.3_WidePtrMeta" && o.role == "arg1"))?;
    if len_op.entry_origin == "const:0_usize" || len_op.entry_origin == "const:0" {
        Some(
            "Constant count/length `0`; zero-byte access requires no live allocation.".to_string(),
        )
    } else {
        None
    }
}

// ============================================================================
// Stage II-B: Source-Level Projection & Candidate Contract Clauses
// ============================================================================

fn format_layout_brief(layout: Option<&OperandLayoutInfo>) -> String {
    let Some(l) = layout else {
        return "layout=unknown".to_string();
    };
    if l.is_generic {
        return format!("ty=`{}` (generic)", l.target_ty);
    }
    let size = match l.size_bytes {
        Some(s) => format!("{s}B"),
        None if !l.is_sized => "unsized".to_string(),
        None => "?".to_string(),
    };
    let align = match l.align_bytes {
        Some(a) => format!("{a}B"),
        None => "dynamic".to_string(),
    };
    if l.is_zst {
        format!("ty=`{}` (ZST, size=0B, align={align})", l.target_ty)
    } else {
        format!("ty=`{}` (size={size}, align={align})", l.target_ty)
    }
}

fn build_mitigation_hints(
    predicate_id: &str,
    path_guard: &[String],
    target_expr: &str,
    layout: Option<&OperandLayoutInfo>,
    self_field_source: Option<&(String, bool)>,
    struct_view: Option<&StructInvariantView>,
) -> Vec<String> {
    let mut hints = Vec::new();
    let norm_target = normalize_ptr_origin(target_expr);

    if !path_guard.is_empty() {
        let joined = path_guard.join(" && ");
        let joined_lower = joined.to_ascii_lowercase();
        let mut matched_specific = false;

        if predicate_id == "ptr_non_null"
            && (joined_lower.contains(".is_null()")
                || joined_lower.contains("== 0")
                || joined_lower.contains("!= 0"))
        {
            hints.push(format!(
                "Dominating guard checks nullability ({joined}); verify whether `{norm_target}` is guaranteed non-null on this branch."
            ));
            matched_specific = true;
        } else if predicate_id == "assume_or_arith_bounds_hold"
            && (joined_lower.contains(".len()")
                || ["lt ", "le ", "gt ", "ge ", "eq ", "ne ", "<", "<=", ">", ">=", "==", "!="]
                    .iter()
                    .any(|op| joined_lower.contains(op)))
        {
            hints.push(format!(
                "Dominating guard contains a bounds/comparison check ({joined}); confirm it implies the unchecked operation's precondition."
            ));
            matched_specific = true;
        } else if predicate_id == "val_bit_valid"
            && (!norm_target.is_empty() && joined.contains(&norm_target))
        {
            hints.push(format!(
                "Dominating guard constrains `{norm_target}` ({joined}); verify it restricts bits to valid values of the target type."
            ));
            matched_specific = true;
        } else if matches!(
            predicate_id,
            "ptr_allocated_in_bounds"
                | "ptr_writable_provenance"
                | "mem_initialized"
                | "slice_byte_len_le_isize_max"
        ) && (joined_lower.contains("len")
            || joined_lower.contains("count")
            || joined_lower.contains("is_empty")
            || joined_lower.contains("== 0"))
        {
            hints.push(format!(
                "Dominating guard checks length/emptiness ({joined}); confirm whether zero-length access is excluded or exempted on this path."
            ));
            matched_specific = true;
        }

        if !matched_specific {
            hints.push(format!(
                "Site is guarded by `{joined}`; Stage III should decide whether this guard discharges `{predicate_id}`."
            ));
        }
    }

    if let Some((fname, is_offset)) = self_field_source {
        if *is_offset {
            hints.push(format!(
                "Pointer derives from `self.{fname}` plus offset arithmetic; translate internal field bounds into public API invariants."
            ));
        } else if struct_view.is_some_and(|v| v.encapsulation_closed) {
            hints.push(format!(
                "Pointer derives from private field `self.{fname}` on closed struct; check `struct_invariant_view` for constructor/mutator guarantees."
            ));
        }
    }

    if let Some(l) = layout
        && l.is_generic
        && matches!(
            predicate_id,
            "ptr_aligned" | "ptr_allocated_in_bounds" | "mem_initialized"
        )
    {
        hints.push(
            "Operand type is generic; explicitly check ZST (`size_of::<T>() == 0`) and `len == 0` boundary exemptions."
                .to_string(),
        );
    }

    hints
}

/// Merge repeated residual / conditional_residual clauses from loop/branch sites
/// sharing the same `(rule_id, predicate_id, slot_id, normalized_target, extra_discriminator)`
/// while preserving full site and obligation/clause traceability.
fn build_grouped_residual_clauses(
    obligations: &[GuardedObligation],
    clauses: &[CandidateContractClause],
) -> Vec<GroupedResidualClause> {
    let obl_map: HashMap<&str, &GuardedObligation> = obligations
        .iter()
        .map(|o| (o.obligation_id.as_str(), o))
        .collect();

    struct GroupAcc {
        rule_id: String,
        predicate_id: String,
        slot_id: Option<String>,
        has_unconditional: bool,
        norm_target: String,
        bound_entry_targets: BTreeSet<String>,
        mentions_private_self_field: bool,
        sites: BTreeSet<String>,
        obligation_ids: Vec<String>,
        clause_ids: Vec<String>,
        distinct_guards: BTreeSet<String>,
        source_snippets: BTreeSet<String>,
        operand_layout: Option<OperandLayoutInfo>,
        mitigation_hints: BTreeSet<String>,
    }

    type GroupKey = (String, String, Option<String>, String, String);
    let mut index_by_key: HashMap<GroupKey, usize> = HashMap::new();
    let mut groups: Vec<GroupAcc> = Vec::new();

    for clause in clauses {
        let Some(obl) = obl_map.get(clause.obligation_id.as_str()) else {
            continue;
        };
        let norm_target = normalize_ptr_origin(&clause.target_expr);
        let extra_discriminator = if obl.rule_id == "C6.2_TargetFeatureAndFnPtrAbi"
            && !obl.required_target_features.is_empty()
        {
            let mut feats = obl.required_target_features.clone();
            feats.sort();
            feats.dedup();
            feats.join(",")
        } else if obl.rule_id == "C7.2_UnsafeTraitContract" {
            obl.site.mir_syntax.clone()
        } else {
            String::new()
        };
        let key: GroupKey = (
            obl.rule_id.clone(),
            clause.predicate_id.clone(),
            clause.slot_id.clone(),
            norm_target.clone(),
            extra_discriminator,
        );
        let site_label = format!(
            "{} @ {}[{}] ({})",
            obl.site.caller_def_path, obl.site.bb, obl.site.stmt_idx, obl.site.span
        );

        let idx = if let Some(&existing) = index_by_key.get(&key) {
            existing
        } else {
            let new_idx = groups.len();
            index_by_key.insert(key, new_idx);
            groups.push(GroupAcc {
                rule_id: obl.rule_id.clone(),
                predicate_id: clause.predicate_id.clone(),
                slot_id: clause.slot_id.clone(),
                has_unconditional: false,
                norm_target,
                bound_entry_targets: BTreeSet::new(),
                mentions_private_self_field: false,
                sites: BTreeSet::new(),
                obligation_ids: Vec::new(),
                clause_ids: Vec::new(),
                distinct_guards: BTreeSet::new(),
                source_snippets: BTreeSet::new(),
                operand_layout: None,
                mitigation_hints: BTreeSet::new(),
            });
            new_idx
        };

        let acc = &mut groups[idx];
        if clause.status == "residual" {
            acc.has_unconditional = true;
        } else if !clause.guard_conditions.is_empty() {
            acc.distinct_guards
                .insert(clause.guard_conditions.join(" && "));
        }
        for t in &clause.bound_entry_targets {
            acc.bound_entry_targets.insert(t.clone());
        }
        acc.mentions_private_self_field |= clause.mentions_private_self_field;
        acc.sites.insert(site_label);
        if !acc.obligation_ids.contains(&clause.obligation_id) {
            acc.obligation_ids.push(clause.obligation_id.clone());
        }
        if !acc.clause_ids.contains(&clause.clause_id) {
            acc.clause_ids.push(clause.clause_id.clone());
        }
        if let Some(snip) = &clause.source_snippet
            && acc.source_snippets.len() < 5
        {
            acc.source_snippets.insert(snip.clone());
        }
        if acc.operand_layout.is_none() && clause.operand_layout.is_some() {
            acc.operand_layout = clause.operand_layout.clone();
        }
        for hint in &clause.mitigation_hints {
            if acc.mitigation_hints.len() >= 6 {
                break;
            }
            acc.mitigation_hints.insert(hint.clone());
        }
    }

    groups
        .into_iter()
        .enumerate()
        .map(|(i, acc)| {
            let status = if acc.has_unconditional {
                "residual".to_string()
            } else {
                "conditional_residual".to_string()
            };
            let distinct_guards: Vec<String> = if acc.has_unconditional {
                Vec::new()
            } else {
                acc.distinct_guards.into_iter().collect()
            };
            let representative_formula = if distinct_guards.is_empty() {
                format!("{}({})", acc.predicate_id, acc.norm_target)
            } else if distinct_guards.len() == 1 {
                format!(
                    "({}) => {}({})",
                    distinct_guards[0], acc.predicate_id, acc.norm_target
                )
            } else {
                format!(
                    "[{} guarded sites] => {}({})",
                    distinct_guards.len(),
                    acc.predicate_id,
                    acc.norm_target
                )
            };
            let sites: Vec<String> = acc.sites.into_iter().collect();
            let site_count = sites.len();
            GroupedResidualClause {
                group_id: format!("grp_{i}"),
                rule_id: acc.rule_id,
                predicate_id: acc.predicate_id,
                slot_id: acc.slot_id,
                status,
                target_expr: acc.norm_target,
                bound_entry_targets: acc.bound_entry_targets.into_iter().collect(),
                mentions_private_self_field: acc.mentions_private_self_field,
                site_count,
                sites,
                obligation_ids: acc.obligation_ids,
                clause_ids: acc.clause_ids,
                distinct_guards,
                representative_formula,
                source_snippets: acc.source_snippets.into_iter().collect(),
                operand_layout: acc.operand_layout,
                mitigation_hints: acc.mitigation_hints.into_iter().collect(),
            }
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn build_candidate_contract_clause<'tcx>(
    clause_id: String,
    obl: &GuardedObligation,
    pred: &AtomicPredicate,
    verdict: &PredicateVerdict,
    tcx: TyCtxt<'tcx>,
    root_def_id: DefId,
    root_body_ctx: Option<&(&'tcx Body<'tcx>, BodyOriginContext, MirFactEnv<'tcx>)>,
    body_def_ids: &HashMap<String, DefId>,
    site_bb: Option<BasicBlock>,
    private_self_fields: &HashSet<String>,
    struct_view: Option<&StructInvariantView>,
) -> CandidateContractClause {
    let primary_op = select_primary_operand(obl, &pred.id);
    let target_expr = primary_op
        .map(|o| o.entry_origin.clone())
        .unwrap_or_else(|| obl.site.mir_syntax.clone());

    let mut bound_targets = BTreeSet::new();
    for op in &obl.operands {
        if !op.entry_origin.is_empty() {
            bound_targets.insert(op.entry_origin.clone());
        }
    }
    let bound_entry_targets: Vec<String> = bound_targets.into_iter().collect();

    // Check if any operand or target expression references a private field on `self`.
    let mentions_private_self_field = private_self_fields.iter().any(|fname| {
        let pat = format!(".{fname}");
        target_expr.contains(&pat) || bound_entry_targets.iter().any(|t| t.contains(&pat))
    });

    let condition = format!("{}({})", pred.id, target_expr);
    let candidate_formula = if verdict.path_guard.is_empty() {
        condition
    } else {
        format!("({}) => {}", verdict.path_guard.join(" && "), condition)
    };

    let mir_slice = if let (Some((body, origin_ctx, _)), Some(bb)) = (root_body_ctx, site_bb) {
        extract_backward_mir_slice(tcx, body, origin_ctx, bb, obl.site.stmt_idx, &obl.operands)
    } else {
        vec![format!(
            "{}[{}]: {}",
            obl.site.bb, obl.site.stmt_idx, obl.site.mir_syntax
        )]
    };

    let depth0_body_ctx = root_body_ctx.filter(|_| obl.site.depth == 0);
    let primary_local = primary_op.and_then(|o| extract_mir_local(&o.mir_expr));
    let ptr_meta = depth0_body_ctx
        .and_then(|(_, _, fact_env)| primary_local.and_then(|l| fact_env.ptr_meta.get(&l)));
    let operand_layout = primary_op
        .and_then(|o| o.layout.clone())
        .or_else(|| {
            let owner = if obl.site.depth == 0 {
                root_def_id
            } else {
                body_def_ids
                    .get(&obl.site.caller_def_path)
                    .copied()
                    .unwrap_or(root_def_id)
            };
            let site_body = if obl.site.depth == 0 {
                root_body_ctx.map(|(b, _, _)| *b)
            } else {
                body_def_ids
                    .get(&obl.site.caller_def_path)
                    .copied()
                    .filter(|&did| tcx.is_mir_available(did))
                    .map(|did| tcx.optimized_mir(did))
            };
            resolve_obligation_pointee_ty(tcx, obl, primary_op, site_body, ptr_meta)
                .map(|pt| ub_rules::compute_operand_layout(tcx, owner, pt))
        });

    let source_snippet = obl.site.source_snippet.clone();
    let site_desc = source_snippet
        .as_deref()
        .unwrap_or(obl.site.mir_syntax.as_str());
    let rust_explanation = Some(format!(
        "At `{site_desc}` ({}), `{}` must satisfy `{}` ({}): {}",
        obl.rule_id,
        target_expr,
        pred.id,
        format_layout_brief(operand_layout.as_ref()),
        pred.desc
    ));
    let mitigation_hints = build_mitigation_hints(
        &pred.id,
        &verdict.path_guard,
        &target_expr,
        operand_layout.as_ref(),
        ptr_meta.and_then(|m| m.self_field_source.as_ref()),
        struct_view,
    );

    CandidateContractClause {
        clause_id,
        obligation_id: obl.obligation_id.clone(),
        predicate_id: pred.id.clone(),
        slot_id: pred.slot_id.clone(),
        status: verdict.status.clone(),
        guard_conditions: verdict.path_guard.clone(),
        target_expr,
        bound_entry_targets,
        mentions_private_self_field,
        candidate_formula,
        mir_slice,
        source_snippet,
        rust_explanation,
        operand_layout,
        mitigation_hints,
    }
}

/// Extract a compact backward def-use MIR slice (up to 12 statements/terminators)
/// leading to `(site_bb, site_stmt_idx)` for the locals referenced in `operands`,
/// filtering out `RuntimeChecks` / `debug_assert*!` / `assert_unsafe_precondition!` guards (**Rule B4**).
fn extract_backward_mir_slice<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    origin_ctx: &BodyOriginContext,
    site_bb: BasicBlock,
    site_stmt_idx: usize,
    operands: &[BoundOperand],
) -> Vec<String> {
    let mut work_locals: HashSet<Local> = HashSet::new();
    for op in operands {
        if let Some(loc) = extract_mir_local(&op.mir_expr) {
            work_locals.insert(loc);
        }
    }

    // Collect candidate defining instructions across dominating blocks (including `site_bb`).
    let dominators = body.basic_blocks.dominators();
    let mut dom_chain = vec![site_bb];
    if dominators.is_reachable(site_bb) {
        let mut cur = dominators.immediate_dominator(site_bb);
        while let Some(d) = cur {
            dom_chain.push(d);
            cur = dominators.immediate_dominator(d);
        }
    }

    let mut slice_entries: Vec<(usize, usize, String)> = Vec::new();

    // Always include the obligation site itself.
    let site_line = if site_stmt_idx < body.basic_blocks[site_bb].statements.len() {
        format!(
            "{site_bb:?}[{site_stmt_idx}]: {:?}",
            body.basic_blocks[site_bb].statements[site_stmt_idx]
        )
    } else {
        format!(
            "{site_bb:?}[term]: {:?}",
            body.basic_blocks[site_bb].rapx_terminator().kind
        )
    };
    slice_entries.push((0, site_stmt_idx, site_line));

    // Walk backwards through `dom_chain` (from `site_bb` up to `bb0`) pulling defining assignments & calls.
    for (chain_pos, &bb) in dom_chain.iter().enumerate() {
        let bb_data = &body.basic_blocks[bb];
        let max_stmt = if bb == site_bb {
            site_stmt_idx.min(bb_data.statements.len())
        } else {
            bb_data.statements.len()
        };

        // Check terminator of strictly dominating block (e.g. `Call` defining a local or `SwitchInt` guard).
        if bb != site_bb {
            let term = bb_data.rapx_terminator();
            match &term.kind {
                TerminatorKind::Call {
                    destination, args, ..
                } if work_locals.contains(&destination.local) => {
                    for arg in args {
                        collect_operand_locals(&arg.node, &mut work_locals);
                    }
                    slice_entries.push((
                        chain_pos,
                        bb_data.statements.len(),
                        format!("{bb:?}[term]: {:?}", term.kind),
                    ));
                }
                TerminatorKind::SwitchInt { discr, targets } => {
                    let is_runtime_check = matches!(discr, Operand::RuntimeChecks(_))
                        || matches!(
                            discr,
                            Operand::Copy(p) | Operand::Move(p)
                                if p.projection.is_empty()
                                    && origin_ctx.runtime_check_locals.contains(&p.local)
                        );
                    // Match `extract_dominating_guards` strictly: only single-predecessor
                    // dominating arms that are NOT from `debug_assert*!` / `assert_unsafe_precondition!`.
                    let predecessors = body.basic_blocks.predecessors();
                    let mut uniq_targets: BTreeSet<BasicBlock> =
                        targets.iter().map(|(_, t)| t).collect();
                    uniq_targets.insert(targets.otherwise());
                    let dom_succs: Vec<BasicBlock> = uniq_targets
                        .into_iter()
                        .filter(|t| dominators.dominates(*t, site_bb) && predecessors[*t].len() == 1)
                        .collect();
                    let is_debug_or_ub = dom_succs.len() != 1
                        || ub_rules::switch_is_debug_or_ub_assert(
                            tcx,
                            body,
                            bb,
                            dom_succs[0],
                            targets,
                        );
                    if !is_runtime_check && !is_debug_or_ub {
                        collect_operand_locals(discr, &mut work_locals);
                        slice_entries.push((
                            chain_pos,
                            bb_data.statements.len(),
                            format!("{bb:?}[guard]: switchInt({discr:?})"),
                        ));
                    }
                }
                _ => {}
            }
        }

        for idx in (0..max_stmt).rev() {
            let stmt = &bb_data.statements[idx];
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (lhs, rhs) = &**assign;
                if work_locals.contains(&lhs.local) {
                    collect_rvalue_locals(rhs, &mut work_locals);
                    slice_entries.push((chain_pos, idx, format!("{bb:?}[{idx}]: {stmt:?}")));
                }
            }
            if slice_entries.len() >= 12 {
                break;
            }
        }
        if slice_entries.len() >= 12 {
            break;
        }
    }

    // Reverse order so slice reads chronologically from entry (`bb0`) down to `site_bb`.
    slice_entries.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    slice_entries.into_iter().map(|(_, _, line)| line).collect()
}

fn collect_operand_locals(op: &Operand<'_>, out: &mut HashSet<Local>) {
    if let Operand::Copy(p) | Operand::Move(p) = op {
        out.insert(p.local);
    }
}

fn collect_rvalue_locals(rvalue: &Rvalue<'_>, out: &mut HashSet<Local>) {
    match rvalue {
        Rvalue::Use(op, ..) | Rvalue::Cast(_, op, _) | Rvalue::UnaryOp(_, op) => {
            collect_operand_locals(op, out);
        }
        Rvalue::BinaryOp(_, pair) => {
            collect_operand_locals(&pair.0, out);
            collect_operand_locals(&pair.1, out);
        }
        Rvalue::Ref(_, _, p)
        | Rvalue::RawPtr(_, p)
        | Rvalue::CopyForDeref(p)
        | Rvalue::Discriminant(p) => {
            out.insert(p.local);
        }
        Rvalue::Aggregate(_, ops) => {
            for op in ops {
                collect_operand_locals(op, out);
            }
        }
        _ => {}
    }
}

// ============================================================================
// Helper Utilities
// ============================================================================

fn parse_bb_label(label: &str, body: &Body<'_>) -> Option<BasicBlock> {
    let idx: usize = label.strip_prefix("bb")?.parse().ok()?;
    if idx < body.basic_blocks.len() {
        Some(BasicBlock::from_usize(idx))
    } else {
        None
    }
}

fn extract_mir_local(mir_expr: &str) -> Option<Local> {
    let bytes = mir_expr.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'_' && i + 1 < bytes.len() && bytes[i + 1].is_ascii_digit() {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            if let Ok(num) = mir_expr[start..end].parse::<usize>() {
                return Some(Local::from_usize(num));
            }
        }
        i += 1;
    }
    None
}

fn normalize_ptr_origin(origin: &str) -> String {
    let mut s = origin.trim().to_string();
    loop {
        if let Some(stripped) = s.strip_suffix(".as_ptr()") {
            s = stripped.to_string();
        } else if let Some(stripped) = s.strip_suffix(".as_mut_ptr()") {
            s = stripped.to_string();
        } else if let Some(stripped) = s.strip_suffix(".cast()") {
            s = stripped.to_string();
        } else if let Some(stripped) = s.strip_suffix(".cast_const()") {
            s = stripped.to_string();
        } else if let Some(stripped) = s.strip_suffix(".cast_mut()") {
            s = stripped.to_string();
        } else {
            break;
        }
    }
    s
}

fn select_primary_operand<'a>(obl: &'a GuardedObligation, _pred_id: &str) -> Option<&'a BoundOperand> {
    if obl.rule_id == "C1.2_RawStore" {
        if let Some(op) = obl.operands.iter().find(|o| o.role == "dst") {
            return Some(op);
        }
    }
    obl.operands
        .iter()
        .find(|o| {
            matches!(
                o.role.as_str(),
                "ptr" | "src" | "arg0_ptr_or_self" | "value" | "union_field"
            )
        })
        .or_else(|| obl.operands.first())
}

fn resolve_obligation_pointee_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    obl: &GuardedObligation,
    primary_op: Option<&BoundOperand>,
    body: Option<&'tcx Body<'tcx>>,
    ptr_meta: Option<&LocalPtrMeta<'tcx>>,
) -> Option<Ty<'tcx>> {
    if let Some(body) = body
        && let Some(op) = primary_op
        && let Some(loc) = extract_mir_local(&op.mir_expr)
        && loc.as_usize() < body.local_decls.len()
    {
        let ty = body.local_decls[loc].ty;
        if let Some(pt) = extract_pointee_ty(tcx, ty) {
            return Some(pt);
        }
    }
    if let Some(meta) = ptr_meta
        && let Some(pt) = meta.pointee_ty
    {
        return Some(pt);
    }
    let _ = obl;
    None
}

fn resolve_transmute_src_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    obl: &GuardedObligation,
    body: &'tcx Body<'tcx>,
    site_bb: Option<BasicBlock>,
) -> Option<Ty<'tcx>> {
    let bb = site_bb?;
    if obl.site.stmt_idx < body.basic_blocks[bb].statements.len() {
        let stmt = &body.basic_blocks[bb].statements[obl.site.stmt_idx];
        if let StatementKind::Assign(assign) = &stmt.kind
            && let Rvalue::Cast(_, op, _) = &assign.1
        {
            return Some(op.ty(body, tcx));
        }
    }
    if let TerminatorKind::Call { args, .. } = &body.basic_blocks[bb].rapx_terminator().kind
        && let Some(arg0) = args.first()
    {
        return Some(arg0.node.ty(body, tcx));
    }
    None
}

fn ty_has_no_uninit_padding<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let _ = tcx;
    matches!(
        ty.kind(),
        TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::RawPtr(..)
    )
}

fn extract_pointee_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    match ty.kind() {
        TyKind::RawPtr(inner, _) | TyKind::Ref(_, inner, _) => Some(*inner),
        TyKind::Adt(adt, args) => {
            if adt.is_box() {
                return Some(args.type_at(0));
            }
            let path = tcx.def_path_str(adt.did());
            if is_non_null_path(&path) || path.contains("Unique") {
                args.types().next()
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_non_null_path(path: &str) -> bool {
    path.ends_with("NonNull") || path.contains("::NonNull")
}

fn is_maybe_uninit_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    matches!(ty.kind(), TyKind::Adt(adt, _) if tcx.lang_items().maybe_uninit() == Some(adt.did()))
}

fn unwrap_maybe_uninit_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    if let TyKind::Adt(adt, args) = ty.kind()
        && tcx.lang_items().maybe_uninit() == Some(adt.did())
    {
        return args.types().next();
    }
    None
}

fn is_statically_non_null_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        TyKind::Ref(..) => true,
        TyKind::Adt(adt, _) => adt.is_box() || is_non_null_path(&tcx.def_path_str(adt.did())),
        _ => false,
    }
}

fn is_safe_ref_or_box_ty(ty: Ty<'_>) -> bool {
    match ty.kind() {
        TyKind::Ref(..) => true,
        TyKind::Adt(adt, _) => adt.is_box(),
        _ => false,
    }
}

fn is_slice_ref_ty(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), TyKind::Ref(_, inner, _) if matches!(inner.kind(), TyKind::Slice(_) | TyKind::Str))
}

fn is_writable_ref_or_box_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        TyKind::Ref(_, _, Mutability::Mut) => true,
        TyKind::Ref(_, inner, Mutability::Not) => {
            ub_rules::ty_contains_direct_unsafe_cell(tcx, *inner, 0)
        }
        TyKind::Adt(adt, _) => adt.is_box(),
        _ => false,
    }
}

fn align_compatible(src_align: Option<u64>, dst_align: Option<u64>) -> bool {
    match (src_align, dst_align) {
        (Some(s), Some(d)) => s >= d,
        _ => false,
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mitigation_hints_and_explanation_for_guarded_predicates() {
        let null_hints = build_mitigation_hints(
            "ptr_non_null",
            &["param:0(p).is_null() == false".to_string()],
            "param:0(p).cast()",
            None,
            None,
            None,
        );
        assert!(null_hints.iter().any(|h| h.contains("nullability")));

        let bounds_hints = build_mitigation_hints(
            "assume_or_arith_bounds_hold",
            &["(param:1(i) Lt param:0(s).len()) == true".to_string()],
            "param:1(i)",
            None,
            None,
            None,
        );
        assert!(bounds_hints.iter().any(|h| h.contains("bounds/comparison")));

        let generic_layout = OperandLayoutInfo {
            target_ty: "T".to_string(),
            is_sized: false,
            size_bytes: None,
            align_bytes: None,
            is_zst: false,
            is_generic: true,
        };
        let gen_hints = build_mitigation_hints(
            "ptr_aligned",
            &[],
            "param:0(ptr)",
            Some(&generic_layout),
            None,
            None,
        );
        assert!(gen_hints.iter().any(|h| h.contains("ZST")));
    }

    #[test]
    fn append_offset_origin_is_idempotent() {
        assert_eq!(
            ub_rules::append_offset_origin("param:0(start)"),
            "param:0(start)+offset"
        );
        assert_eq!(
            ub_rules::append_offset_origin("param:0(start)+offset"),
            "param:0(start)+offset"
        );
    }

    #[test]
    fn slot_discharge_requires_all_predicates_discharged() {
        let mut slots = vec![
            CanonicalSlot {
                slot_id: "ptr.non_null".to_string(),
                tier: 1,
                hazard_category: "raw_ptr_read".to_string(),
                source: "ub_rule:C1.1_RawLoad".to_string(),
                requirement_template: "Pointer must be non-null.".to_string(),
                attribution: "caller_required".to_string(),
                attribution_reason: "raw ptr".to_string(),
            },
            CanonicalSlot {
                slot_id: "ptr.aligned".to_string(),
                tier: 1,
                hazard_category: "raw_ptr_read".to_string(),
                source: "ub_rule:C1.1_RawLoad".to_string(),
                requirement_template: "Pointer must be aligned.".to_string(),
                attribution: "caller_required".to_string(),
                attribution_reason: "raw ptr".to_string(),
            },
        ];

        let report = Stage2InferenceReport {
            obligation_verdicts: vec![ObligationVerdict {
                obligation_id: "obl_0".to_string(),
                rule_id: "C1.1_RawLoad".to_string(),
                site_bb: "bb0".to_string(),
                site_stmt_idx: 0,
                predicate_verdicts: vec![
                    PredicateVerdict {
                        predicate_id: "ptr_non_null".to_string(),
                        slot_id: Some("ptr.non_null".to_string()),
                        status: "discharged".to_string(),
                        certificate_kind: Some("StaticParamType".to_string()),
                        certificate_detail: "NonNull".to_string(),
                        path_guard: vec![],
                        miri_falsification_probe_applicable: false,
                    },
                    // Two obligations mapping to `ptr.aligned`: one discharged, one residual -> MUST NOT downgrade!
                    PredicateVerdict {
                        predicate_id: "ptr_aligned".to_string(),
                        slot_id: Some("ptr.aligned".to_string()),
                        status: "discharged".to_string(),
                        certificate_kind: Some("TypeLayoutIdentity".to_string()),
                        certificate_detail: "align 1".to_string(),
                        path_guard: vec![],
                        miri_falsification_probe_applicable: true,
                    },
                    PredicateVerdict {
                        predicate_id: "ptr_aligned".to_string(),
                        slot_id: Some("ptr.aligned".to_string()),
                        status: "residual".to_string(),
                        certificate_kind: None,
                        certificate_detail: "align 8".to_string(),
                        path_guard: vec![],
                        miri_falsification_probe_applicable: false,
                    },
                ],
            }],
            ..Default::default()
        };

        apply_stage2_slot_discharges(&mut slots, &report);
        assert_eq!(slots[0].attribution, "discharged_in_stage2");
        assert_eq!(slots[1].attribution, "caller_required");
    }

    #[test]
    fn grouped_residual_clauses_merge_duplicate_sites_and_keep_distinct_targets() {
        use crate::agent::model::{GuardConditionInfo, MirSiteInfo, SiteExitsInfo};
        let make_obl = |id: &str, rule_id: &str, bb: &str, idx: usize, span: &str| {
            GuardedObligation {
                obligation_id: id.to_string(),
                rule_id: rule_id.to_string(),
                family: "F1_DerefAndRef".to_string(),
                reference_clauses: vec![],
                atomic_predicates: vec![],
                site: MirSiteInfo {
                    caller_def_path: "demo::f".to_string(),
                    depth: 0,
                    bb: bb.to_string(),
                    stmt_idx: idx,
                    span: span.to_string(),
                    source_snippet: Some("*x".to_string()),
                    mir_syntax: "*p".to_string(),
                },
                guard: GuardConditionInfo::default(),
                operands: vec![],
                validity_sensitivity: "arbitrary_init_bits".to_string(),
                requires_predicates: vec![],
                exemptions: vec![],
                transitions: vec![],
                modifies: vec![],
                exits: SiteExitsInfo {
                    normal: String::new(),
                    can_unwind: false,
                    unwind_note: String::new(),
                },
                canonical_slot_ids: vec![],
                required_target_features: vec![],
            }
        };
        let obls = vec![
            make_obl("obl_0", "C1.3_UnalignedLoadStore", "bb1", 0, "src/lib.rs:10"),
            make_obl("obl_1", "C1.3_UnalignedLoadStore", "bb2", 3, "src/lib.rs:20"),
            make_obl("obl_2", "C1.3_UnalignedLoadStore", "bb2", 4, "src/lib.rs:21"),
        ];
        let u32_layout = OperandLayoutInfo {
            target_ty: "u32".to_string(),
            is_sized: true,
            size_bytes: Some(4),
            align_bytes: Some(4),
            is_zst: false,
            is_generic: false,
        };
        let clauses = vec![
            CandidateContractClause {
                clause_id: "c0".to_string(),
                obligation_id: "obl_0".to_string(),
                predicate_id: "ptr_non_null".to_string(),
                slot_id: Some("ptr.non_null".to_string()),
                status: "conditional_residual".to_string(),
                guard_conditions: vec!["len >= 4".to_string()],
                target_expr: "param:0(x).cast()".to_string(),
                bound_entry_targets: vec!["param:0(x).cast()".to_string()],
                mentions_private_self_field: false,
                candidate_formula: "(len >= 4) => ptr_non_null(param:0(x).cast())".to_string(),
                mir_slice: vec![],
                source_snippet: Some("x.read_unaligned()".to_string()),
                rust_explanation: Some("read x".to_string()),
                operand_layout: Some(u32_layout.clone()),
                mitigation_hints: vec!["check null".to_string()],
            },
            CandidateContractClause {
                clause_id: "c1".to_string(),
                obligation_id: "obl_1".to_string(),
                predicate_id: "ptr_non_null".to_string(),
                slot_id: Some("ptr.non_null".to_string()),
                status: "conditional_residual".to_string(),
                guard_conditions: vec!["len >= 8".to_string()],
                target_expr: "param:0(x)".to_string(),
                bound_entry_targets: vec!["param:0(x)".to_string()],
                mentions_private_self_field: false,
                candidate_formula: "(len >= 8) => ptr_non_null(param:0(x))".to_string(),
                mir_slice: vec![],
                source_snippet: Some("ptr::read_unaligned(x)".to_string()),
                rust_explanation: Some("read x".to_string()),
                operand_layout: Some(u32_layout),
                mitigation_hints: vec!["check null".to_string(), "check len".to_string()],
            },
            CandidateContractClause {
                clause_id: "c2".to_string(),
                obligation_id: "obl_2".to_string(),
                predicate_id: "ptr_non_null".to_string(),
                slot_id: Some("ptr.non_null".to_string()),
                status: "conditional_residual".to_string(),
                guard_conditions: vec!["len >= 8".to_string()],
                target_expr: "param:1(y).cast()".to_string(),
                bound_entry_targets: vec!["param:1(y).cast()".to_string()],
                mentions_private_self_field: false,
                candidate_formula: "(len >= 8) => ptr_non_null(param:1(y).cast())".to_string(),
                mir_slice: vec![],
                source_snippet: None,
                rust_explanation: None,
                operand_layout: None,
                mitigation_hints: vec![],
            },
        ];

        let grouped = build_grouped_residual_clauses(&obls, &clauses);
        assert_eq!(grouped.len(), 2);
        assert_eq!(grouped[0].target_expr, "param:0(x)");
        assert_eq!(grouped[0].site_count, 2);
        assert_eq!(grouped[0].obligation_ids, vec!["obl_0", "obl_1"]);
        assert_eq!(grouped[0].distinct_guards.len(), 2);
        assert_eq!(grouped[0].source_snippets.len(), 2);
        assert_eq!(
            grouped[0].operand_layout.as_ref().and_then(|l| l.size_bytes),
            Some(4)
        );
        assert_eq!(grouped[0].mitigation_hints.len(), 2);
        assert_eq!(grouped[1].target_expr, "param:1(y)");
        assert_eq!(grouped[1].site_count, 1);
    }
}
