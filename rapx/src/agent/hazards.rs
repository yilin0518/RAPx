//! Data-driven MIR hazard analyzer, Stage I Miri-scope UB obligation binder
//! (with native atomic predicates), and generic canonical-slot attribution
//! engine for `cargo rapx agent`.

use crate::{
    agent::{
        model::{
            BoundOperand, CalleeNode, CanonicalSlot, GuardConditionInfo, GuardedObligation,
            HazardFinding, MirSiteInfo, MiriScopeHint, ParamInfo, RuntimeUbCheckInfo,
        },
        spec::{AgentSafetySpec, AtomicPredicate},
        ub_rules,
    },
    compat::{self, GenericArgsRef, MirTerminatorExt as _},
    def_ids::intrinsic_api,
    util::{
        mir_scan::get_fn_safety,
        mir_utils::dep_callee_def_id,
        name::{get_cleaned_def_path_name, public_def_path},
        resolve::resolve_instance,
    },
};
use rustc_hir::{Safety, def_id::DefId};
use rustc_middle::{
    mir::{
        AggregateKind, BinOp, Body, BorrowKind, CastKind, NonDivergingIntrinsic, Operand, Place,
        ProjectionElem, Rvalue, StatementKind, TerminatorKind,
    },
    ty::{EarlyBinder, GenericArgs, Instance, InstanceKind, ShimKind, Ty, TyCtxt, TyKind},
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

pub struct MirAnalysisResult {
    pub hazards: Vec<HazardFinding>,
    pub guarded_obligations: Vec<GuardedObligation>,
    pub active_non_ub_notes: Vec<String>,
    pub unsafe_callees: Vec<CalleeNode>,
    pub runtime_ub_checks: RuntimeUbCheckInfo,
    pub miri_scope: MiriScopeHint,
    /// Map from `caller_def_path` to `DefId` for every MIR body visited during BFS,
    /// allowing Stage II to inspect the exact callee body's local types for `depth > 0`.
    pub body_def_ids: HashMap<String, DefId>,
}

/// Check if a MIR `Place` accesses a field of a `union` ADT.
fn place_union_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    place: &Place<'tcx>,
) -> Option<String> {
    let mut current_ty: Ty<'tcx> = body.local_decls[place.local].ty;
    for elem in place.projection.iter() {
        match elem {
            ProjectionElem::Deref => {
                current_ty = match current_ty.kind() {
                    TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => *inner,
                    TyKind::Adt(adt, args) if adt.is_box() => args.type_at(0),
                    _ => return None,
                };
            }
            ProjectionElem::Field(field_idx, field_ty) => {
                if let TyKind::Adt(adt, _) = current_ty.kind()
                    && adt.is_union()
                {
                    let adt_name = tcx.def_path_str(adt.did());
                    let field_name = adt
                        .non_enum_variant()
                        .fields
                        .get(field_idx)
                        .map(|f| f.name.to_string())
                        .unwrap_or_else(|| field_idx.as_usize().to_string());
                    return Some(format!("{adt_name}::{field_name}"));
                }
                current_ty = field_ty;
            }
            ProjectionElem::Index(_)
            | ProjectionElem::ConstantIndex { .. }
            | ProjectionElem::Subslice { .. } => {
                current_ty = match current_ty.kind() {
                    TyKind::Array(elem_ty, _) | TyKind::Slice(elem_ty) => *elem_ty,
                    _ => return None,
                };
            }
            ProjectionElem::Downcast(_, _)
            | ProjectionElem::OpaqueCast(_)
            | ProjectionElem::UnwrapUnsafeBinder(_)
            | _ => {}
        }
    }
    None
}

/// Fallback coarse-hazard classification for pure-Rust callees driven by `callee_fallback_rules`.
fn classify_callee_via_fallback_rules(
    spec: &AgentSafetySpec,
    public_path: &str,
    intrinsic_name: Option<&str>,
) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let lower = public_path.to_ascii_lowercase();
    for rule in &spec.callee_fallback_rules {
        if rule.matches(&lower, intrinsic_name) {
            out.push((rule.category.clone(), rule.evidence.clone()));
        }
    }
    out
}

struct BfsFrame<'tcx> {
    def_id: DefId,
    args: GenericArgsRef<'tcx>,
    depth: usize,
    inherited_features: BTreeSet<String>,
    param_origins: Vec<String>,
}

const MAX_BFS_INSTANCES: usize = 256;
const MAX_BFS_PER_DEF_ID: usize = 8;

/// Analyze MIR of `root_def_id` and its local callees up to `max_depth` using bounded BFS,
/// binding Miri-detectable Stage I `GuardedObligation` records with native atomic predicates.
///
/// Out-of-Miri-scope constructs (`asm!`, foreign `extern` FFI calls, `extern static`) do NOT
/// emit UB obligations and instead populate `miri_scope.blockers` (`miri_testable = false`).
#[allow(clippy::too_many_arguments)]
pub fn analyze_mir_hazards<'tcx>(
    tcx: TyCtxt<'tcx>,
    root_def_id: DefId,
    root_param_names: &[String],
    root_is_const_fn: bool,
    max_depth: usize,
    redact_doc: bool,
    spec: &AgentSafetySpec,
    extract_safety_fn: impl Fn(&[String]) -> Option<String>,
) -> MirAnalysisResult {
    let mut hazards = Vec::new();
    let mut hazard_dedup: HashSet<(String, String, usize)> = HashSet::new();
    let mut guarded_obligations: Vec<GuardedObligation> = Vec::new();
    let mut non_ub_notes: BTreeSet<String> = BTreeSet::new();
    let mut unsafe_callees = Vec::new();
    let mut seen_callees: HashSet<DefId> = HashSet::new();
    let mut seen_lowered_intrinsics: HashSet<&'static str> = HashSet::new();
    let mut runtime_ub_checks = RuntimeUbCheckInfo::default();
    let mut blockers: BTreeSet<String> = BTreeSet::new();
    let mut body_def_ids: HashMap<String, DefId> = HashMap::new();
    let mut obl_target_features: HashMap<String, Vec<String>> = HashMap::new();

    let mut push_hazard = |category: &str, evidence: String, op_or_callee: String, depth: usize| {
        let key = (category.to_string(), op_or_callee.clone(), depth);
        if hazard_dedup.insert(key) {
            hazards.push(HazardFinding {
                category: category.to_string(),
                evidence,
                op_or_callee,
                depth,
            });
        }
    };

    let mut push_obligation = |rule_id: &str,
                               site: MirSiteInfo,
                               guard: GuardConditionInfo,
                               operands: Vec<BoundOperand>,
                               validity_sensitivity: &str,
                               predicate_override: Option<Vec<AtomicPredicate>>,
                               extra_requires: Vec<String>,
                               extra_exemptions: Vec<String>,
                               slot_override: Option<Vec<String>>,
                               can_unwind_override: Option<bool>|
                               -> Option<String> {
        if let Some(rule) = spec.ub_rule(rule_id) {
            let obl_id = format!("obl_{}", guarded_obligations.len());
            guarded_obligations.push(ub_rules::instantiate_obligation(
                obl_id.clone(),
                rule,
                site,
                guard,
                operands,
                validity_sensitivity,
                predicate_override,
                extra_requires,
                extra_exemptions,
                slot_override,
                can_unwind_override,
            ));
            Some(obl_id)
        } else {
            None
        }
    };

    // Item-level `#[target_feature(enable = ...)]` check on the root function itself
    // (Miri natively throws UB on unavailable target features via `check_fn_target_features`).
    let root_enabled_features = ub_rules::fn_enabled_target_features(tcx, root_def_id);
    if !root_enabled_features.is_empty() {
        let feat_list = root_enabled_features.join(", ");
        let root_path = tcx.def_path_str(root_def_id);
        push_hazard(
            "simd_or_target_feature",
            format!("Function declares `#[target_feature(enable = \"{feat_list}\")]`"),
            format!("#[target_feature({feat_list})]"),
            0,
        );
        if let Some(obl_id) = push_obligation(
            "C6.2_TargetFeatureAndFnPtrAbi",
            MirSiteInfo {
                caller_def_path: root_path,
                depth: 0,
                bb: "entry".to_string(),
                stmt_idx: 0,
                span: ub_rules::format_span(tcx, tcx.def_span(root_def_id)),
                source_snippet: ub_rules::format_source_snippet(tcx, tcx.def_span(root_def_id)),
                mir_syntax: format!("#[target_feature(enable = \"{feat_list}\")]"),
            },
            GuardConditionInfo::default(),
            Vec::new(),
            "not_applicable",
            Some(vec![ub_rules::atomic_pred(
                "target_feature_enabled",
                &format!("Executing target/CPU must support target feature(s): {feat_list}."),
                Some("target_feature.cpu_support"),
            )]),
            vec![format!(
                "TargetFeature({feat_list}) must be supported by the executing target/CPU"
            )],
            Vec::new(),
            Some(vec!["target_feature.cpu_support".to_string()]),
            Some(false),
        ) {
            obl_target_features.insert(obl_id, root_enabled_features.clone());
        }
    }

    if !tcx.is_mir_available(root_def_id) {
        return MirAnalysisResult {
            hazards,
            guarded_obligations,
            active_non_ub_notes: non_ub_notes.into_iter().collect(),
            unsafe_callees,
            runtime_ub_checks,
            miri_scope: MiriScopeHint {
                miri_testable: true,
                blockers: Vec::new(),
            },
            body_def_ids,
        };
    }

    let root_typing_env = compat::typing_env_post_analysis(tcx, root_def_id);
    let root_args = GenericArgs::identity_for_item(tcx, root_def_id);
    let root_param_origins: Vec<String> = (0..root_param_names.len())
        .map(|i| {
            let n = root_param_names
                .get(i)
                .filter(|s| !s.is_empty())
                .map(String::as_str)
                .unwrap_or("_");
            format!("param:{i}({n})")
        })
        .collect();
    let mut queue: VecDeque<BfsFrame<'tcx>> = VecDeque::new();
    let mut visited: HashSet<(DefId, GenericArgsRef<'tcx>, Vec<String>)> = HashSet::new();
    let mut visited_per_def_id: HashMap<DefId, usize> = HashMap::new();
    queue.push_back(BfsFrame {
        def_id: root_def_id,
        args: root_args,
        depth: 0,
        inherited_features: BTreeSet::new(),
        param_origins: root_param_origins.clone(),
    });
    visited.insert((root_def_id, root_args, root_param_origins));
    visited_per_def_id.insert(root_def_id, 1);

    let enqueue_target = |queue: &mut VecDeque<BfsFrame<'tcx>>,
                          visited: &mut HashSet<(DefId, GenericArgsRef<'tcx>, Vec<String>)>,
                          visited_per_def_id: &mut HashMap<DefId, usize>,
                          target_did: DefId,
                          candidate_args: Option<GenericArgsRef<'tcx>>,
                          next_depth: usize,
                          features: &BTreeSet<String>,
                          param_origins: Vec<String>| {
        if visited.len() >= MAX_BFS_INSTANCES {
            return;
        }
        let expected_len = tcx.generics_of(target_did).count();
        let next_args = candidate_args
            .filter(|a| a.len() == expected_len)
            .unwrap_or_else(|| GenericArgs::identity_for_item(tcx, target_did));
        let count = visited_per_def_id.get(&target_did).copied().unwrap_or(0);
        if count >= MAX_BFS_PER_DEF_ID {
            return;
        }
        if visited.insert((target_did, next_args, param_origins.clone())) {
            *visited_per_def_id.entry(target_did).or_insert(0) += 1;
            queue.push_back(BfsFrame {
                def_id: target_did,
                args: next_args,
                depth: next_depth,
                inherited_features: features.clone(),
                param_origins,
            });
        }
    };

    while let Some(frame) = queue.pop_front() {
        let cur_def_id = frame.def_id;
        let cur_args = frame.args;
        let depth = frame.depth;
        if !tcx.is_mir_available(cur_def_id) {
            continue;
        }
        let caller_path = tcx.def_path_str(cur_def_id);
        body_def_ids.insert(caller_path.clone(), cur_def_id);
        let body = tcx.optimized_mir(cur_def_id);
        let dominators = body.basic_blocks.dominators();
        let predecessors = body.basic_blocks.predecessors();
        let box_derefs = ub_rules::box_deref_transmute_locals(body);
        let debug_assert_ranges = ub_rules::collect_debug_assert_callsite_ranges(tcx, body);
        let origin_ctx =
            ub_rules::build_body_origin_context(tcx, body, depth, &frame.param_origins);
        let mut effective_features: BTreeSet<String> = frame.inherited_features;
        effective_features.extend(ub_rules::fn_all_target_features(tcx, cur_def_id));
        let typing_env = compat::typing_env_post_analysis(tcx, cur_def_id);
        let cur_inst = Instance::new_raw(cur_def_id, cur_args);
        let instantiate_args = |raw_args: GenericArgsRef<'tcx>| -> GenericArgsRef<'tcx> {
            let instantiated = EarlyBinder::bind(tcx, raw_args)
                .instantiate(tcx, cur_args)
                .skip_norm_wip();
            cur_inst
                .try_instantiate_mir_and_normalize_erasing_regions(
                    tcx,
                    root_typing_env,
                    EarlyBinder::bind(tcx, raw_args),
                )
                .unwrap_or(instantiated)
        };
        let subst_ty = |ty: Ty<'tcx>| -> Ty<'tcx> {
            cur_inst
                .try_instantiate_mir_and_normalize_erasing_regions(
                    tcx,
                    root_typing_env,
                    EarlyBinder::bind(tcx, ty),
                )
                .unwrap_or_else(|_| {
                    EarlyBinder::bind(tcx, ty)
                        .instantiate(tcx, cur_args)
                        .skip_norm_wip()
                })
        };
        let make_site = |bb: &str,
                         idx: usize,
                         span: rustc_span::Span,
                         mir_syntax: String|
         -> MirSiteInfo {
            MirSiteInfo {
                caller_def_path: caller_path.clone(),
                depth,
                bb: bb.to_string(),
                stmt_idx: idx,
                span: ub_rules::format_span(tcx, span),
                source_snippet: ub_rules::format_source_snippet(tcx, span),
                mir_syntax,
            }
        };

        for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
            let bb_label = format!("{bb_idx:?}");
            let guard = ub_rules::extract_dominating_guards(tcx, body, &origin_ctx, bb_idx);

            for (stmt_idx, stmt) in bb.statements.iter().enumerate() {
                if ub_rules::span_in_debug_or_ub_assert(
                    tcx,
                    stmt.source_info.span,
                    &debug_assert_ranges,
                ) {
                    if let StatementKind::Assign(assign) = &stmt.kind
                        && matches!(assign.1, Rvalue::Use(Operand::RuntimeChecks(_), ..))
                    {
                        runtime_ub_checks.has_runtime_ub_check = true;
                    } else if ub_rules::span_is_ub_precondition_check(tcx, stmt.source_info.span) {
                        runtime_ub_checks.has_runtime_ub_check = true;
                    } else {
                        runtime_ub_checks.has_debug_assert_or_panic = true;
                    }
                    continue;
                }
                let stmt_span_raw = stmt.source_info.span;

                // 0. Compiler-lowered MIR intrinsics (`CopyNonOverlapping`, `Assume`)
                if let StatementKind::Intrinsic(intrinsic) = &stmt.kind {
                    let intr_path = intrinsic_api::lowered_mir_path(intrinsic);
                    match &**intrinsic {
                        NonDivergingIntrinsic::CopyNonOverlapping(copy) => {
                            let src_op = ub_rules::bind_operand(
                                tcx,
                                body,
                                &origin_ctx,
                                root_def_id,
                                &subst_ty,
                                "src",
                                &copy.src,
                            );
                            let dst_op = ub_rules::bind_operand(
                                tcx,
                                body,
                                &origin_ctx,
                                root_def_id,
                                &subst_ty,
                                "dst",
                                &copy.dst,
                            );
                            let cnt_op = ub_rules::bind_operand(
                                tcx,
                                body,
                                &origin_ctx,
                                root_def_id,
                                &subst_ty,
                                "count",
                                &copy.count,
                            );
                            let elem_ty = match subst_ty(copy.src.ty(body, tcx)).kind() {
                                TyKind::RawPtr(inner, _) => Some(*inner),
                                _ => None,
                            };
                            let val_sens = elem_ty
                                .map(|t| ub_rules::classify_type_validity(tcx, t, 0))
                                .unwrap_or("generic_or_unknown");

                            push_hazard(
                                "raw_ptr_read",
                                "MIR lowered `copy_nonoverlapping` read from `src`".to_string(),
                                intr_path.to_string(),
                                depth,
                            );
                            push_hazard(
                                "raw_ptr_write",
                                "MIR lowered `copy_nonoverlapping` write to `dst`".to_string(),
                                intr_path.to_string(),
                                depth,
                            );
                            let (copy_read_preds, copy_read_slots) =
                                ub_rules::c1_uninit_exempt_overrides(spec, "C1.1_RawLoad");
                            push_obligation(
                                "C1.1_RawLoad",
                                make_site(&bb_label, stmt_idx, stmt_span_raw, format!("{stmt:?}")),
                                guard.clone(),
                                vec![src_op.clone(), cnt_op.clone()],
                                val_sens,
                                copy_read_preds,
                                Vec::new(),
                                vec![
                                    "Bytewise copy (`copy_nonoverlapping`) does not require `src` bytes to be initialized or bit-valid for `T`."
                                        .to_string(),
                                ],
                                copy_read_slots,
                                Some(false),
                            );
                            let mut store_preds = spec
                                .ub_rule("C1.2_RawStore")
                                .map(|r| r.atomic_predicates.clone())
                                .unwrap_or_default();
                            store_preds.push(ub_rules::atomic_pred(
                                "regions_non_overlapping",
                                "Source and destination memory ranges `[src, src + count)` and `[dst, dst + count)` must not overlap.",
                                Some("ptr.non_overlap"),
                            ));
                            push_obligation(
                                "C1.2_RawStore",
                                make_site(&bb_label, stmt_idx, stmt_span_raw, format!("{stmt:?}")),
                                guard.clone(),
                                vec![dst_op, src_op, cnt_op],
                                "not_applicable",
                                Some(store_preds),
                                vec!["Source and destination ranges must not overlap".to_string()],
                                Vec::new(),
                                Some(vec![
                                    "ptr.non_null".to_string(),
                                    "ptr.valid_for_writes".to_string(),
                                    "ptr.aligned".to_string(),
                                    "ptr.non_overlap".to_string(),
                                    "ptr.aliasing_and_lifetime".to_string(),
                                    "ptr.zst_or_zero_len_exemption".to_string(),
                                ]),
                                Some(false),
                            );
                        }
                        NonDivergingIntrinsic::Assume(cond) => {
                            let cond_op = ub_rules::bind_operand(
                                tcx,
                                body,
                                &origin_ctx,
                                root_def_id,
                                &subst_ty,
                                "cond",
                                cond,
                            );
                            push_hazard(
                                "unchecked_arith_or_index",
                                "MIR lowered `assume` (`assert_unchecked`) compiler invariant"
                                    .to_string(),
                                intr_path.to_string(),
                                depth,
                            );
                            push_obligation(
                                "C6.1_UncheckedIntrinsic",
                                make_site(&bb_label, stmt_idx, stmt_span_raw, format!("{stmt:?}")),
                                guard.clone(),
                                vec![cond_op],
                                "not_applicable",
                                None,
                                vec!["assume(cond == true)".to_string()],
                                Vec::new(),
                                None,
                                Some(false),
                            );
                        }
                    }

                    if seen_lowered_intrinsics.insert(intr_path) {
                        let intr_name = intr_path.rsplit("::").next().map(str::to_string);
                        unsafe_callees.push(CalleeNode {
                            caller_def_path: caller_path.clone(),
                            def_path: intr_path.to_string(),
                            public_path: intr_path.to_string(),
                            depth,
                            is_unsafe: true,
                            is_intrinsic: true,
                            intrinsic_name: intr_name,
                            is_foreign: false,
                            dispatch_kind: "direct".to_string(),
                            resolved_impl_path: None,
                            doc_safety_excerpt: None,
                        });
                    }
                    continue;
                }

                if let StatementKind::Assign(assign) = &stmt.kind {
                    let (lhs, rhs) = &**assign;

                    // 1. Direct MIR raw pointer write on LHS (excluding safe `*box` derefs)
                    if let Some(deref_info) = ub_rules::inspect_place_raw_deref(
                        tcx,
                        cur_def_id,
                        body,
                        lhs,
                        &box_derefs,
                    ) {
                        let ptr_ty = subst_ty(deref_info.raw_ptr_ty).to_string();
                        push_hazard(
                            "raw_ptr_write",
                            format!("Dereferences raw pointer `{ptr_ty}` for write"),
                            format!("*({ptr_ty}) = ..."),
                            depth,
                        );
                        let mut ops = vec![ub_rules::bind_deref_ptr_place(
                            tcx,
                            body,
                            &origin_ctx,
                            root_def_id,
                            &subst_ty,
                            "dst",
                            lhs,
                            &deref_info,
                        )];
                        if let Rvalue::Use(op, ..) = rhs {
                            ops.push(ub_rules::bind_operand(
                                tcx,
                                body,
                                &origin_ctx,
                                root_def_id,
                                &subst_ty,
                                "value",
                                op,
                            ));
                        }
                        push_obligation(
                            "C1.2_RawStore",
                            make_site(&bb_label, stmt_idx, stmt_span_raw, format!("{stmt:?}")),
                            guard.clone(),
                            ops,
                            "not_applicable",
                            None,
                            Vec::new(),
                            Vec::new(),
                            None,
                            Some(false),
                        );
                        if deref_info.has_nonzero_post_deref_offset {
                            push_obligation(
                                "C2.1_InBoundsOffset",
                                make_site(&bb_label, stmt_idx, stmt_span_raw, format!("{stmt:?}")),
                                guard.clone(),
                                vec![ub_rules::bind_deref_ptr_place(
                                    tcx,
                                    body,
                                    &origin_ctx,
                                    root_def_id,
                                    &subst_ty,
                                    "ptr",
                                    lhs,
                                    &deref_info,
                                )],
                                "not_applicable",
                                None,
                                vec!["Non-zero field/index projection on raw pointer must remain within same allocated object".to_string()],
                                Vec::new(),
                                None,
                                Some(false),
                            );
                        }
                    }

                    // 2. Direct MIR RHS analysis
                    match rhs {
                        Rvalue::Use(op, ..) => match op {
                            Operand::Copy(place) | Operand::Move(place) => {
                                if let Some(deref_info) = ub_rules::inspect_place_raw_deref(
                                    tcx,
                                    cur_def_id,
                                    body,
                                    place,
                                    &box_derefs,
                                ) {
                                    let ptr_ty = subst_ty(deref_info.raw_ptr_ty).to_string();
                                    let final_ty = subst_ty(deref_info.final_ty);
                                    let val_sens =
                                        ub_rules::classify_type_validity(tcx, final_ty, 0);
                                    let (pred_override, slot_override) =
                                        if val_sens == "uninit_allowed" {
                                            ub_rules::c1_uninit_exempt_overrides(
                                                spec,
                                                "C1.1_RawLoad",
                                            )
                                        } else {
                                            (None, None)
                                        };
                                    push_hazard(
                                        "raw_ptr_read",
                                        format!("Dereferences raw pointer `{ptr_ty}` for read"),
                                        format!("*({ptr_ty})"),
                                        depth,
                                    );
                                    push_obligation(
                                        "C1.1_RawLoad",
                                        make_site(
                                            &bb_label,
                                            stmt_idx,
                                            stmt_span_raw,
                                            format!("{stmt:?}"),
                                        ),
                                        guard.clone(),
                                        vec![ub_rules::bind_deref_ptr_place(
                                            tcx,
                                            body,
                                            &origin_ctx,
                                            root_def_id,
                                            &subst_ty,
                                            "ptr",
                                            place,
                                            &deref_info,
                                        )],
                                        val_sens,
                                        pred_override,
                                        Vec::new(),
                                        Vec::new(),
                                        slot_override,
                                        Some(false),
                                    );
                                    if root_is_const_fn
                                        && ub_rules::ty_has_raw_scalar_bytes(tcx, final_ty, 0)
                                    {
                                        push_obligation(
                                            "C3.3_ConstProvenance",
                                            make_site(
                                                &bb_label,
                                                stmt_idx,
                                                stmt_span_raw,
                                                format!("{stmt:?}"),
                                            ),
                                            guard.clone(),
                                            vec![ub_rules::bind_deref_ptr_place(
                                                tcx,
                                                body,
                                                &origin_ctx,
                                                root_def_id,
                                                &subst_ty,
                                                "ptr",
                                                place,
                                                &deref_info,
                                            )],
                                            val_sens,
                                            None,
                                            Vec::new(),
                                            Vec::new(),
                                            None,
                                            Some(false),
                                        );
                                    }
                                }
                                if let Some(union_field) = place_union_field(tcx, body, place) {
                                    let fty = subst_ty(place.ty(body, tcx).ty);
                                    let val_sens = ub_rules::classify_type_validity(tcx, fty, 0);
                                    if val_sens != "uninit_allowed" {
                                        push_hazard(
                                            "union_field_access",
                                            format!("Reads union field `{union_field}`"),
                                            union_field,
                                            depth,
                                        );
                                        push_obligation(
                                            "C3.2_UnionFieldRead",
                                            make_site(
                                                &bb_label,
                                                stmt_idx,
                                                stmt_span_raw,
                                                format!("{stmt:?}"),
                                            ),
                                            guard.clone(),
                                            vec![ub_rules::bind_place(
                                                tcx,
                                                body,
                                                &origin_ctx,
                                                root_def_id,
                                                &subst_ty,
                                                "union_field",
                                                place,
                                            )],
                                            val_sens,
                                            None,
                                            Vec::new(),
                                            Vec::new(),
                                            None,
                                            Some(false),
                                        );
                                        if root_is_const_fn
                                            && ub_rules::ty_has_raw_scalar_bytes(tcx, fty, 0)
                                        {
                                            push_obligation(
                                                "C3.3_ConstProvenance",
                                                make_site(
                                                    &bb_label,
                                                    stmt_idx,
                                                    stmt_span_raw,
                                                    format!("{stmt:?}"),
                                                ),
                                                guard.clone(),
                                                vec![ub_rules::bind_place(
                                                    tcx,
                                                    body,
                                                    &origin_ctx,
                                                    root_def_id,
                                                    &subst_ty,
                                                    "union_field",
                                                    place,
                                                )],
                                                val_sens,
                                                None,
                                                Vec::new(),
                                                Vec::new(),
                                                None,
                                                Some(false),
                                            );
                                        }
                                    }
                                }
                            }
                            Operand::Constant(c) => {
                                if let Some(static_def_id) = c.check_static_ptr(tcx) {
                                    let is_mut = tcx.is_mutable_static(static_def_id);
                                    let is_foreign = tcx.is_foreign_item(static_def_id);
                                    let static_path = tcx.def_path_str(static_def_id);
                                    if is_foreign {
                                        // Option B Miri Scope: `extern static` is outside Miri scope -> blocker only!
                                        blockers.insert(format!(
                                            "References foreign extern static `{static_path}` (outside Miri scope)"
                                        ));
                                    } else if is_mut {
                                        push_hazard(
                                            "static_mut",
                                            format!("Accesses mutable static `{static_path}`"),
                                            static_path,
                                            depth,
                                        );
                                        push_obligation(
                                            "C5.1_StaticMutAccess",
                                            make_site(
                                                &bb_label,
                                                stmt_idx,
                                                stmt_span_raw,
                                                format!("{stmt:?}"),
                                            ),
                                            guard.clone(),
                                            vec![ub_rules::bind_operand(
                                                tcx,
                                                body,
                                                &origin_ctx,
                                                root_def_id,
                                                &subst_ty,
                                                "static",
                                                op,
                                            )],
                                            "generic_or_unknown",
                                            None,
                                            Vec::new(),
                                            Vec::new(),
                                            None,
                                            Some(false),
                                        );
                                    }
                                }
                            }
                            Operand::RuntimeChecks(_) => {
                                runtime_ub_checks.has_runtime_ub_check = true;
                            }
                        },
                        Rvalue::Discriminant(place) | Rvalue::CopyForDeref(place) => {
                            if let Some(deref_info) = ub_rules::inspect_place_raw_deref(
                                tcx,
                                cur_def_id,
                                body,
                                place,
                                &box_derefs,
                            ) {
                                let ptr_ty = subst_ty(deref_info.raw_ptr_ty).to_string();
                                let final_ty = subst_ty(deref_info.final_ty);
                                let val_sens =
                                    ub_rules::classify_type_validity(tcx, final_ty, 0);
                                let (pred_override, slot_override) =
                                    if val_sens == "uninit_allowed" {
                                        ub_rules::c1_uninit_exempt_overrides(spec, "C1.1_RawLoad")
                                    } else {
                                        (None, None)
                                    };
                                push_hazard(
                                    "raw_ptr_read",
                                    format!("Dereferences raw pointer `{ptr_ty}` for read"),
                                    format!("*({ptr_ty})"),
                                    depth,
                                );
                                push_obligation(
                                    "C1.1_RawLoad",
                                    make_site(
                                        &bb_label,
                                        stmt_idx,
                                        stmt_span_raw,
                                        format!("{stmt:?}"),
                                    ),
                                    guard.clone(),
                                    vec![ub_rules::bind_deref_ptr_place(
                                        tcx,
                                        body,
                                        &origin_ctx,
                                        root_def_id,
                                        &subst_ty,
                                        "ptr",
                                        place,
                                        &deref_info,
                                    )],
                                    val_sens,
                                    pred_override,
                                    Vec::new(),
                                    Vec::new(),
                                    slot_override,
                                    Some(false),
                                );
                            }
                            if let Some(union_field) = place_union_field(tcx, body, place) {
                                let fty = subst_ty(place.ty(body, tcx).ty);
                                let val_sens = ub_rules::classify_type_validity(tcx, fty, 0);
                                if val_sens != "uninit_allowed" {
                                    push_hazard(
                                        "union_field_access",
                                        format!("Reads union field `{union_field}`"),
                                        union_field,
                                        depth,
                                    );
                                    push_obligation(
                                        "C3.2_UnionFieldRead",
                                        make_site(
                                            &bb_label,
                                            stmt_idx,
                                            stmt_span_raw,
                                            format!("{stmt:?}"),
                                        ),
                                        guard.clone(),
                                        vec![ub_rules::bind_place(
                                            tcx,
                                            body,
                                            &origin_ctx,
                                            root_def_id,
                                            &subst_ty,
                                            "union_field",
                                            place,
                                        )],
                                        val_sens,
                                        None,
                                        Vec::new(),
                                        Vec::new(),
                                        None,
                                        Some(false),
                                    );
                                }
                            }
                        }
                        Rvalue::Ref(_, borrow_kind, place) => {
                            if let Some(deref_info) = ub_rules::inspect_place_raw_deref(
                                tcx,
                                cur_def_id,
                                body,
                                place,
                                &box_derefs,
                            ) {
                                let ptr_ty = subst_ty(deref_info.raw_ptr_ty).to_string();
                                let final_ty = subst_ty(deref_info.final_ty);
                                let val_sens =
                                    ub_rules::classify_type_validity(tcx, final_ty, 0);
                                if matches!(borrow_kind, BorrowKind::Mut { .. }) {
                                    let (pred_override, slot_override) =
                                        if val_sens == "uninit_allowed" {
                                            ub_rules::c1_uninit_exempt_overrides(
                                                spec,
                                                "C1.6_PtrToMutRef",
                                            )
                                        } else {
                                            (None, None)
                                        };
                                    push_hazard(
                                        "raw_ptr_write",
                                        format!(
                                            "Creates mutable reference by dereferencing `{ptr_ty}`"
                                        ),
                                        format!("&mut *({ptr_ty})"),
                                        depth,
                                    );
                                    push_obligation(
                                        "C1.6_PtrToMutRef",
                                        make_site(
                                            &bb_label,
                                            stmt_idx,
                                            stmt_span_raw,
                                            format!("{stmt:?}"),
                                        ),
                                        guard.clone(),
                                        vec![ub_rules::bind_deref_ptr_place(
                                            tcx,
                                            body,
                                            &origin_ctx,
                                            root_def_id,
                                            &subst_ty,
                                            "ptr",
                                            place,
                                            &deref_info,
                                        )],
                                        val_sens,
                                        pred_override,
                                        Vec::new(),
                                        Vec::new(),
                                        slot_override,
                                        Some(false),
                                    );
                                } else if ub_rules::ty_contains_direct_unsafe_cell(
                                    tcx,
                                    final_ty,
                                    0,
                                ) {
                                    push_hazard(
                                        "ptr_to_cell_ref",
                                        format!(
                                            "Creates shared interior-mutable/atomic reference by dereferencing `{ptr_ty}`"
                                        ),
                                        format!("&*({ptr_ty}) [UnsafeCell]"),
                                        depth,
                                    );
                                    push_obligation(
                                        "C1.5_PtrToCellRef",
                                        make_site(
                                            &bb_label,
                                            stmt_idx,
                                            stmt_span_raw,
                                            format!("{stmt:?}"),
                                        ),
                                        guard.clone(),
                                        vec![ub_rules::bind_deref_ptr_place(
                                            tcx,
                                            body,
                                            &origin_ctx,
                                            root_def_id,
                                            &subst_ty,
                                            "ptr",
                                            place,
                                            &deref_info,
                                        )],
                                        "uninit_allowed",
                                        None,
                                        Vec::new(),
                                        Vec::new(),
                                        None,
                                        Some(false),
                                    );
                                } else {
                                    let (pred_override, slot_override) =
                                        if val_sens == "uninit_allowed" {
                                            ub_rules::c1_uninit_exempt_overrides(
                                                spec,
                                                "C1.4_PtrToSharedRef",
                                            )
                                        } else {
                                            (None, None)
                                        };
                                    push_hazard(
                                        "raw_ptr_read",
                                        format!(
                                            "Creates shared reference by dereferencing `{ptr_ty}`"
                                        ),
                                        format!("&*({ptr_ty})"),
                                        depth,
                                    );
                                    push_obligation(
                                        "C1.4_PtrToSharedRef",
                                        make_site(
                                            &bb_label,
                                            stmt_idx,
                                            stmt_span_raw,
                                            format!("{stmt:?}"),
                                        ),
                                        guard.clone(),
                                        vec![ub_rules::bind_deref_ptr_place(
                                            tcx,
                                            body,
                                            &origin_ctx,
                                            root_def_id,
                                            &subst_ty,
                                            "ptr",
                                            place,
                                            &deref_info,
                                        )],
                                        val_sens,
                                        pred_override,
                                        Vec::new(),
                                        Vec::new(),
                                        slot_override,
                                        Some(false),
                                    );
                                }
                            }
                            if let Some(union_field) = place_union_field(tcx, body, place) {
                                let fty = subst_ty(place.ty(body, tcx).ty);
                                let val_sens = ub_rules::classify_type_validity(tcx, fty, 0);
                                if val_sens != "uninit_allowed" {
                                    push_hazard(
                                        "union_field_access",
                                        format!("Borrows union field `{union_field}`"),
                                        union_field,
                                        depth,
                                    );
                                    push_obligation(
                                        "C3.2_UnionFieldRead",
                                        make_site(
                                            &bb_label,
                                            stmt_idx,
                                            stmt_span_raw,
                                            format!("{stmt:?}"),
                                        ),
                                        guard.clone(),
                                        vec![ub_rules::bind_place(
                                            tcx,
                                            body,
                                            &origin_ctx,
                                            root_def_id,
                                            &subst_ty,
                                            "union_field",
                                            place,
                                        )],
                                        val_sens,
                                        None,
                                        Vec::new(),
                                        Vec::new(),
                                        None,
                                        Some(false),
                                    );
                                }
                            }
                        }
                        Rvalue::RawPtr(_, place) => {
                            // `[undefined.misaligned.raw]` & `[undefined.place-projection]`:
                            // `&raw const (*p).f` / `&raw mut (*p).f` does NOT dereference memory
                            // or require alignment/init; ONLY non-zero field/index offset
                            // projections require in-bounds pointer arithmetic (`C2.1_InBoundsOffset`).
                            if let Some(deref_info) = ub_rules::inspect_place_raw_deref(
                                tcx,
                                cur_def_id,
                                body,
                                place,
                                &box_derefs,
                            ) && deref_info.has_nonzero_post_deref_offset
                            {
                                let ptr_ty = subst_ty(deref_info.raw_ptr_ty).to_string();
                                push_hazard(
                                    "raw_ptr_arith",
                                    format!(
                                        "Non-zero raw place projection through `{ptr_ty}` (`[undefined.place-projection]`)"
                                    ),
                                    format!("&raw (*{ptr_ty}).<nonzero_field>"),
                                    depth,
                                );
                                push_obligation(
                                    "C2.1_InBoundsOffset",
                                    make_site(
                                        &bb_label,
                                        stmt_idx,
                                        stmt_span_raw,
                                        format!("{stmt:?}"),
                                    ),
                                    guard.clone(),
                                    vec![ub_rules::bind_deref_ptr_place(
                                        tcx,
                                        body,
                                        &origin_ctx,
                                        root_def_id,
                                        &subst_ty,
                                        "ptr",
                                        place,
                                        &deref_info,
                                    )],
                                    "not_applicable",
                                    None,
                                    vec![
                                        "Non-zero raw place projection requires in-bounds offset within the same allocated object (alignment and initialization NOT required)"
                                            .to_string(),
                                    ],
                                    Vec::new(),
                                    None,
                                    Some(false),
                                );
                            }
                        }
                        Rvalue::Cast(CastKind::Transmute, op, dst_ty) => {
                            let src_ty = subst_ty(op.ty(body, tcx));
                            let eff_dst_ty = subst_ty(*dst_ty);
                            let src_ty_str = src_ty.to_string();
                            let dst_ty_str = eff_dst_ty.to_string();
                            let dst_val_sens =
                                ub_rules::classify_type_validity(tcx, eff_dst_ty, 0);
                            let is_ptr_addr_check =
                                matches!(src_ty.kind(), TyKind::RawPtr(..))
                                    && eff_dst_ty.is_integral();
                            // Pure type-semantic safety check: widening to `MaybeUninit`/uninit-allowed
                            // or transmuting a provably padding-free initialized source into an
                            // unrestricted `arbitrary_init_bits` target cannot violate runtime bit-validity.
                            let is_provably_runtime_safe = dst_val_sens == "uninit_allowed"
                                || (dst_val_sens == "arbitrary_init_bits"
                                    && ub_rules::ty_is_padding_free_initialized(tcx, src_ty, 0));
                            if is_ptr_addr_check {
                                non_ub_notes.insert(ub_rules::format_non_ub_note(
                                    spec,
                                    "E6_PointerAddrInteger",
                                    &format!("{src_ty_str} -> {dst_ty_str}"),
                                ));
                            } else if !is_provably_runtime_safe {
                                push_hazard(
                                    "transmute_or_cast",
                                    format!(
                                        "MIR CastKind::Transmute from `{src_ty_str}` to `{dst_ty_str}`"
                                    ),
                                    format!("transmute({src_ty_str} -> {dst_ty_str})"),
                                    depth,
                                );
                                push_obligation(
                                    "C3.1_TransmuteAndValidity",
                                    make_site(
                                        &bb_label,
                                        stmt_idx,
                                        stmt_span_raw,
                                        format!("{stmt:?}"),
                                    ),
                                    guard.clone(),
                                    vec![ub_rules::bind_operand(
                                        tcx,
                                        body,
                                        &origin_ctx,
                                        root_def_id,
                                        &subst_ty,
                                        "src",
                                        op,
                                    )],
                                    dst_val_sens,
                                    None,
                                    Vec::new(),
                                    Vec::new(),
                                    None,
                                    Some(false),
                                );
                            }
                            if root_is_const_fn
                                && ub_rules::ty_has_pointer_provenance(tcx, src_ty, 0)
                                && ub_rules::ty_has_raw_scalar_bytes(tcx, eff_dst_ty, 0)
                            {
                                push_obligation(
                                    "C3.3_ConstProvenance",
                                    make_site(
                                        &bb_label,
                                        stmt_idx,
                                        stmt_span_raw,
                                        format!("{stmt:?}"),
                                    ),
                                    guard.clone(),
                                    vec![ub_rules::bind_operand(
                                        tcx,
                                        body,
                                        &origin_ctx,
                                        root_def_id,
                                        &subst_ty,
                                        "src",
                                        op,
                                    )],
                                    dst_val_sens,
                                    None,
                                    Vec::new(),
                                    Vec::new(),
                                    None,
                                    Some(false),
                                );
                            }
                        }
                        Rvalue::BinaryOp(bop, pair)
                            if matches!(
                                bop,
                                BinOp::AddUnchecked
                                    | BinOp::SubUnchecked
                                    | BinOp::MulUnchecked
                                    | BinOp::ShlUnchecked
                                    | BinOp::ShrUnchecked
                            ) =>
                        {
                            push_hazard(
                                "unchecked_arith_or_index",
                                format!("MIR unchecked arithmetic `{bop:?}`"),
                                format!("BinOp::{bop:?}"),
                                depth,
                            );
                            push_obligation(
                                "C6.1_UncheckedIntrinsic",
                                make_site(&bb_label, stmt_idx, stmt_span_raw, format!("{stmt:?}")),
                                guard.clone(),
                                vec![
                                    ub_rules::bind_operand(
                                        tcx,
                                        body,
                                        &origin_ctx,
                                        root_def_id,
                                        &subst_ty,
                                        "lhs",
                                        &pair.0,
                                    ),
                                    ub_rules::bind_operand(
                                        tcx,
                                        body,
                                        &origin_ctx,
                                        root_def_id,
                                        &subst_ty,
                                        "rhs",
                                        &pair.1,
                                    ),
                                ],
                                "not_applicable",
                                None,
                                vec![format!(
                                    "Unchecked binary operation `{bop:?}` must not overflow or exceed shift bit-width"
                                )],
                                Vec::new(),
                                None,
                                Some(false),
                            );
                        }
                        Rvalue::Cast(CastKind::PointerExposeProvenance, op, dst_ty) => {
                            non_ub_notes.insert(ub_rules::format_non_ub_note(
                                spec,
                                "E6_PointerAddrInteger",
                                &format!("{} as {dst_ty}", subst_ty(op.ty(body, tcx))),
                            ));
                        }
                        Rvalue::Cast(CastKind::PtrToPtr, op, dst_ty) => {
                            let src_ty = subst_ty(op.ty(body, tcx));
                            let eff_dst_ty = subst_ty(*dst_ty);
                            if let TyKind::RawPtr(dst_inner, _) = eff_dst_ty.kind()
                                && matches!(dst_inner.kind(), TyKind::Dynamic(..))
                                && !matches!(
                                    src_ty.kind(),
                                    TyKind::RawPtr(src_inner, _) if matches!(src_inner.kind(), TyKind::Dynamic(..))
                                )
                            {
                                push_obligation(
                                    "C2.3_WidePtrMeta",
                                    make_site(
                                        &bb_label,
                                        stmt_idx,
                                        stmt_span_raw,
                                        format!("{stmt:?}"),
                                    ),
                                    guard.clone(),
                                    vec![ub_rules::bind_operand(
                                        tcx,
                                        body,
                                        &origin_ctx,
                                        root_def_id,
                                        &subst_ty,
                                        "ptr",
                                        op,
                                    )],
                                    "restricted_bit_pattern",
                                    Some(vec![ub_rules::atomic_pred(
                                        "wide_valid_vtable",
                                        "Wide trait-object pointer vtable metadata must be a valid compiler-generated vtable (`[undefined.validity.wide]`).",
                                        Some("ptr.valid_trait_object_metadata"),
                                    )]),
                                    vec!["Wide trait-object pointer vtable metadata must be valid (`[undefined.validity.wide]`)".to_string()],
                                    Vec::new(),
                                    Some(vec!["ptr.valid_trait_object_metadata".to_string()]),
                                    Some(false),
                                );
                            }
                        }
                        Rvalue::Aggregate(kind, _) => {
                            // Ensure local closures / coroutines constructed inside this function
                            // (including those passed to higher-order combinators like `Option::map`)
                            // enter MIR BFS analysis so any `unsafe` operations inside them are captured.
                            if let AggregateKind::Closure(closure_did, raw_args)
                            | AggregateKind::Coroutine(closure_did, raw_args) = &**kind
                                && depth < max_depth
                                && closure_did.is_local()
                                && tcx.is_mir_available(*closure_did)
                            {
                                let inst_closure_args = instantiate_args(*raw_args);
                                enqueue_target(
                                    &mut queue,
                                    &mut visited,
                                    &mut visited_per_def_id,
                                    *closure_did,
                                    Some(inst_closure_args),
                                    depth + 1,
                                    &effective_features,
                                    Vec::new(),
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }

            let term = bb.rapx_terminator();
            if ub_rules::span_in_debug_or_ub_assert(
                tcx,
                term.source_info.span,
                &debug_assert_ranges,
            ) {
                if ub_rules::span_is_ub_precondition_check(tcx, term.source_info.span) {
                    runtime_ub_checks.has_runtime_ub_check = true;
                } else {
                    runtime_ub_checks.has_debug_assert_or_panic = true;
                }
                continue;
            }
            let term_idx = bb.statements.len();
            let term_span_raw = term.source_info.span;
            match &term.kind {
                TerminatorKind::InlineAsm { .. } => {
                    // Option B Miri Scope: `asm!` is outside Miri scope -> blocker ONLY, no UB obligation!
                    blockers.insert(
                        "Contains inline assembly (`asm!`), which Miri cannot execute (outside Miri scope)"
                            .to_string(),
                    );
                }
                TerminatorKind::Unreachable => {
                    // Distinguish genuine reachable `intrinsics::unreachable()` / `unreachable_unchecked()`
                    // from compiler-inserted exhaustive `match` `otherwise` dead arms.
                    let is_exhaustive_match_dead_arm = bb.statements.is_empty()
                        && !predecessors[bb_idx].is_empty()
                        && predecessors[bb_idx].iter().all(|&pred_bb| {
                            if let TerminatorKind::SwitchInt { discr, targets } =
                                &body.basic_blocks[pred_bb].rapx_terminator().kind
                            {
                                let only_otherwise = targets.otherwise() == bb_idx
                                    && targets.iter().all(|(_, t)| t != bb_idx);
                                if !only_otherwise {
                                    return false;
                                }
                                let discr_ty = discr.ty(body, tcx);
                                if discr_ty.is_bool() {
                                    // For `bool`, `otherwise` is dead ONLY if both `0` and `1` are explicit arms.
                                    targets.iter().count() >= 2
                                } else {
                                    // For enum discriminants / exhaustive integer switches, `otherwise` is compiler-inserted dead arm.
                                    true
                                }
                            } else {
                                false
                            }
                        });
                    if dominators.is_reachable(bb_idx) && !is_exhaustive_match_dead_arm {
                        push_hazard(
                            "unchecked_arith_or_index",
                            "Reachable MIR `TerminatorKind::Unreachable` (`[undefined.unreachable]`)"
                                .to_string(),
                            "TerminatorKind::Unreachable".to_string(),
                            depth,
                        );
                        push_obligation(
                            "C6.1_UncheckedIntrinsic",
                            make_site(
                                &bb_label,
                                term_idx,
                                term_span_raw,
                                "unreachable".to_string(),
                            ),
                            guard.clone(),
                            Vec::new(),
                            "not_applicable",
                            Some(vec![ub_rules::atomic_pred(
                                "unreachable_not_reached",
                                "Control flow must never reach this `unreachable_unchecked` / `TerminatorKind::Unreachable` site (`[undefined.unreachable]`).",
                                Some("value.bounds_or_no_overflow"),
                            )]),
                            vec![
                                "Control flow must never reach this `unreachable` terminator (`[undefined.unreachable]`)"
                                    .to_string(),
                            ],
                            Vec::new(),
                            Some(vec!["value.bounds_or_no_overflow".to_string()]),
                            Some(false),
                        );
                    }
                }
                TerminatorKind::Drop { place, unwind, .. } => {
                    if let Some(deref_info) = ub_rules::inspect_place_raw_deref(
                        tcx,
                        cur_def_id,
                        body,
                        place,
                        &box_derefs,
                    ) && deref_info.final_ty.needs_drop(tcx, typing_env)
                    {
                        let can_unwind = ub_rules::unwind_action_can_unwind(unwind);
                        let final_ty = subst_ty(deref_info.final_ty);
                        let ty_str = final_ty.to_string();
                        push_hazard(
                            "drop_in_place",
                            format!("Implicitly drops `*ptr` of type `{ty_str}`"),
                            format!("drop(*({ty_str}))"),
                            depth,
                        );
                        push_obligation(
                            "C4.1_DropInPlace",
                            make_site(
                                &bb_label,
                                term_idx,
                                term_span_raw,
                                format!("drop({place:?})"),
                            ),
                            guard.clone(),
                            vec![ub_rules::bind_deref_ptr_place(
                                tcx,
                                body,
                                &origin_ctx,
                                root_def_id,
                                &subst_ty,
                                "ptr",
                                place,
                                &deref_info,
                            )],
                            ub_rules::classify_type_validity(tcx, final_ty, 0),
                            None,
                            Vec::new(),
                            Vec::new(),
                            None,
                            Some(can_unwind),
                        );
                    }
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    unwind,
                    ..
                } => {
                    let can_unwind = ub_rules::unwind_action_can_unwind(unwind);
                    let dest_ty = Some(subst_ty(body.local_decls[destination.local].ty));
                    // Inspect call arguments for raw deref / union field / static mut / RuntimeChecks
                    for (arg_i, arg) in args.iter().enumerate() {
                        match &arg.node {
                            Operand::Copy(place) | Operand::Move(place) => {
                                if let Some(deref_info) = ub_rules::inspect_place_raw_deref(
                                    tcx,
                                    cur_def_id,
                                    body,
                                    place,
                                    &box_derefs,
                                ) {
                                    let ptr_ty = subst_ty(deref_info.raw_ptr_ty).to_string();
                                    let final_ty = subst_ty(deref_info.final_ty);
                                    let val_sens =
                                        ub_rules::classify_type_validity(tcx, final_ty, 0);
                                    let (pred_override, slot_override) =
                                        if val_sens == "uninit_allowed" {
                                            ub_rules::c1_uninit_exempt_overrides(
                                                spec,
                                                "C1.1_RawLoad",
                                            )
                                        } else {
                                            (None, None)
                                        };
                                    push_hazard(
                                        "raw_ptr_read",
                                        format!(
                                            "Dereferences raw pointer `{ptr_ty}` in call argument"
                                        ),
                                        format!("*({ptr_ty})"),
                                        depth,
                                    );
                                    push_obligation(
                                        "C1.1_RawLoad",
                                        make_site(
                                            &bb_label,
                                            term_idx,
                                            term_span_raw,
                                            format!("call_arg[{arg_i}] = {place:?}"),
                                        ),
                                        guard.clone(),
                                        vec![ub_rules::bind_deref_ptr_place(
                                            tcx,
                                            body,
                                            &origin_ctx,
                                            root_def_id,
                                            &subst_ty,
                                            "ptr",
                                            place,
                                            &deref_info,
                                        )],
                                        val_sens,
                                        pred_override,
                                        Vec::new(),
                                        Vec::new(),
                                        slot_override,
                                        Some(false),
                                    );
                                }
                                if let Some(union_field) = place_union_field(tcx, body, place) {
                                    let fty = subst_ty(place.ty(body, tcx).ty);
                                    let val_sens = ub_rules::classify_type_validity(tcx, fty, 0);
                                    if val_sens != "uninit_allowed" {
                                        push_hazard(
                                            "union_field_access",
                                            format!(
                                                "Reads union field `{union_field}` in call argument"
                                            ),
                                            union_field,
                                            depth,
                                        );
                                        push_obligation(
                                            "C3.2_UnionFieldRead",
                                            make_site(
                                                &bb_label,
                                                term_idx,
                                                term_span_raw,
                                                format!("call_arg[{arg_i}] = {place:?}"),
                                            ),
                                            guard.clone(),
                                            vec![ub_rules::bind_place(
                                                tcx,
                                                body,
                                                &origin_ctx,
                                                root_def_id,
                                                &subst_ty,
                                                "union_field",
                                                place,
                                            )],
                                            val_sens,
                                            None,
                                            Vec::new(),
                                            Vec::new(),
                                            None,
                                            Some(false),
                                        );
                                    }
                                }
                            }
                            Operand::Constant(c) => {
                                if let Some(static_def_id) = c.check_static_ptr(tcx) {
                                    let is_mut = tcx.is_mutable_static(static_def_id);
                                    let is_foreign = tcx.is_foreign_item(static_def_id);
                                    let static_path = tcx.def_path_str(static_def_id);
                                    if is_foreign {
                                        blockers.insert(format!(
                                            "References foreign extern static `{static_path}` (outside Miri scope)"
                                        ));
                                    } else if is_mut {
                                        push_hazard(
                                            "static_mut",
                                            format!(
                                                "Passes mutable static `{static_path}` as call argument"
                                            ),
                                            static_path.clone(),
                                            depth,
                                        );
                                        push_obligation(
                                            "C5.1_StaticMutAccess",
                                            make_site(
                                                &bb_label,
                                                term_idx,
                                                term_span_raw,
                                                format!("call_arg[{arg_i}] = {static_path}"),
                                            ),
                                            guard.clone(),
                                            vec![ub_rules::bind_operand(
                                                tcx,
                                                body,
                                                &origin_ctx,
                                                root_def_id,
                                                &subst_ty,
                                                "static",
                                                &arg.node,
                                            )],
                                            "generic_or_unknown",
                                            None,
                                            Vec::new(),
                                            Vec::new(),
                                            None,
                                            Some(false),
                                        );
                                    }
                                }
                            }
                            Operand::RuntimeChecks(_) => {
                                runtime_ub_checks.has_runtime_ub_check = true;
                            }
                        }
                    }

                    // Case A: Pure Rust indirect `unsafe fn` pointer call (Miri checks ABI & runs target!)
                    let Some(callee_def_id) = dep_callee_def_id(func) else {
                        let func_ty = subst_ty(func.ty(body, tcx));
                        if let TyKind::FnPtr(_, hdr) = func_ty.kind()
                            && hdr.safety() == Safety::Unsafe
                        {
                            let mut ops = vec![ub_rules::bind_operand(
                                tcx,
                                body,
                                &origin_ctx,
                                root_def_id,
                                &subst_ty,
                                "callee",
                                func,
                            )];
                            for (i, a) in args.iter().enumerate() {
                                ops.push(ub_rules::bind_operand(
                                    tcx,
                                    body,
                                    &origin_ctx,
                                    root_def_id,
                                    &subst_ty,
                                    &format!("arg{i}"),
                                    &a.node,
                                ));
                            }
                            push_hazard(
                                "fn_ptr_call",
                                format!("Calls indirect unsafe function pointer `{func_ty}`"),
                                func_ty.to_string(),
                                depth,
                            );
                            push_obligation(
                                "C6.2_TargetFeatureAndFnPtrAbi",
                                make_site(
                                    &bb_label,
                                    term_idx,
                                    term_span_raw,
                                    format!("indirect_call({func_ty})"),
                                ),
                                guard.clone(),
                                ops,
                                "not_applicable",
                                Some(vec![ub_rules::atomic_pred(
                                    "fn_ptr_abi_and_contract",
                                    &format!("Indirect unsafe function pointer `{func_ty}` must match declared ABI, signature layout, unwind behavior, and callee safety preconditions."),
                                    Some("fn_ptr.abi_and_contract"),
                                )]),
                                vec!["Indirect unsafe function pointer must satisfy target function's ABI and safety contract (`[undefined.call]`)".to_string()],
                                Vec::new(),
                                Some(vec!["fn_ptr.abi_and_contract".to_string()]),
                                Some(can_unwind),
                            );
                        }
                        continue;
                    };

                    // Case B: Direct DefId call (with monomorphized `GenericArgs` + `Instance::try_resolve` for trait method calls)
                    let mut resolved_impl_def_id: Option<DefId> = None;
                    let mut dispatch_kind = "direct";
                    let mut expand_target_def_id: Option<DefId> = Some(callee_def_id);
                    let inst_callee_args: Option<GenericArgsRef<'tcx>> =
                        if let Operand::Constant(c) = func
                            && let TyKind::FnDef(_, raw_callee_args) = c.const_.ty().kind()
                        {
                            Some(instantiate_args(raw_callee_args.skip_binder()))
                        } else {
                            None
                        };
                    let mut expand_target_args: Option<GenericArgsRef<'tcx>> = inst_callee_args;
                    let is_trait_method_call = tcx
                        .opt_associated_item(callee_def_id)
                        .and_then(|item| item.trait_container(tcx))
                        .is_some();

                    if is_trait_method_call {
                        let resolved = inst_callee_args.and_then(|args| {
                            resolve_instance(tcx, root_def_id, callee_def_id, args)
                        });

                        match resolved.map(|inst| (inst.def, inst.args)) {
                            Some((InstanceKind::Item(impl_did), inst_args))
                                if impl_did != callee_def_id =>
                            {
                                // Concrete static dispatch to a specific `impl` method:
                                // expand the concrete implementation body via BFS!
                                dispatch_kind = "concrete_trait_impl";
                                resolved_impl_def_id = Some(impl_did);
                                expand_target_def_id = Some(impl_did);
                                expand_target_args = Some(inst_args);
                            }
                            Some((InstanceKind::Item(impl_did), inst_args)) => {
                                // Concrete static dispatch to the trait's default provided body.
                                dispatch_kind = "concrete_trait_default";
                                expand_target_def_id = Some(impl_did);
                                expand_target_args = Some(inst_args);
                            }
                            Some((
                                InstanceKind::Shim(ShimKind::ClosureOnce { call_once, .. }),
                                inst_args,
                            )) => {
                                // Closure invoked via `FnOnce::call_once` shim: expand the closure body!
                                dispatch_kind = "closure_call";
                                resolved_impl_def_id = Some(call_once);
                                expand_target_def_id = Some(call_once);
                                expand_target_args = Some(inst_args);
                            }
                            _ => {
                                // Generic (`T: Trait`) or dynamic (`dyn Trait`) dispatch:
                                // NEVER expand a single concrete impl; rely strictly on the trait
                                // method's declared safety contract!
                                dispatch_kind = "generic_or_dyn_trait";
                                expand_target_def_id = None;
                                expand_target_args = None;
                            }
                        }
                    }

                    let def_path = tcx.def_path_str(callee_def_id);
                    let pub_path = public_def_path(tcx, callee_def_id);
                    let cleaned = get_cleaned_def_path_name(tcx, callee_def_id);
                    let is_unsafe = get_fn_safety(tcx, callee_def_id) == Safety::Unsafe
                        || resolved_impl_def_id
                            .is_some_and(|id| get_fn_safety(tcx, id) == Safety::Unsafe);
                    let is_foreign = tcx.is_foreign_item(callee_def_id);
                    let is_std_core_crate = matches!(
                        tcx.crate_name(callee_def_id.krate).as_str(),
                        "core" | "alloc" | "std"
                    );
                    let intrinsic_name =
                        compat::intrinsic_symbol(tcx, Some(callee_def_id)).map(|s| s.to_string());

                    let is_ub_check = def_path.contains("ub_checks::")
                        || cleaned.contains("ub_checks::")
                        || def_path.ends_with("::precondition_check")
                        || pub_path.ends_with("::precondition_check")
                        || def_path.contains("::precondition_check::");
                    if is_ub_check {
                        runtime_ub_checks.has_runtime_ub_check = true;
                    }
                    let is_panic = crate::def_ids::lang_api::is_panic_family(tcx, callee_def_id)
                        || def_path.contains("assert_failed")
                        || def_path.contains("panicking::")
                        || def_path.ends_with("::panic_impl");
                    if is_panic {
                        runtime_ub_checks.has_debug_assert_or_panic = true;
                    }

                    if let Some(excl_id) = ub_rules::detect_non_ub_exclusion_for_callee(
                        &pub_path,
                        &def_path,
                        intrinsic_name.as_deref(),
                        is_panic,
                        is_std_core_crate,
                        is_unsafe,
                    ) {
                        non_ub_notes.insert(ub_rules::format_non_ub_note(spec, excl_id, &pub_path));
                    }

                    if is_ub_check || is_panic {
                        continue;
                    }

                    // Option B Miri Scope: Foreign FFI call -> blocker & CalleeNode ONLY, NO UB obligation!
                    if is_foreign {
                        blockers.insert(format!(
                            "Calls foreign FFI item `{pub_path}` (Miri cannot execute arbitrary FFI)"
                        ));
                        if seen_callees.insert(callee_def_id) {
                            unsafe_callees.push(CalleeNode {
                                caller_def_path: caller_path.clone(),
                                def_path,
                                public_path: pub_path,
                                depth,
                                is_unsafe,
                                is_intrinsic: false,
                                intrinsic_name: None,
                                is_foreign: true,
                                dispatch_kind: "foreign".to_string(),
                                resolved_impl_path: None,
                                doc_safety_excerpt: None,
                            });
                        }
                        continue;
                    }

                    // Check `#[target_feature]` mismatch (`[safety.unsafe-target-feature-call]`),
                    // natively checked by Miri `check_fn_target_features`.
                    // Uses `effective_features` (inherited along the BFS call chain + caller's own attrs)
                    // so `#[inline(always)]` generic helpers without `#[target_feature]` do not trigger
                    // spurious C6.2 explosions on inner SIMD intrinsics.
                    let callee_enabled_features =
                        ub_rules::fn_enabled_target_features(tcx, callee_def_id);
                    let missing_features: Vec<String> = callee_enabled_features
                        .iter()
                        .filter(|f| !effective_features.contains(*f))
                        .cloned()
                        .collect();
                    if !missing_features.is_empty() {
                        let feat_list = missing_features.join(", ");
                        push_hazard(
                            "simd_or_target_feature",
                            format!(
                                "Calls `{pub_path}` requiring target feature(s) `{feat_list}` not enabled on caller"
                            ),
                            pub_path.clone(),
                            depth,
                        );
                        if let Some(obl_id) = push_obligation(
                            "C6.2_TargetFeatureAndFnPtrAbi",
                            make_site(
                                &bb_label,
                                term_idx,
                                term_span_raw,
                                format!("{pub_path}(...)"),
                            ),
                            guard.clone(),
                            args.iter()
                                .enumerate()
                                .map(|(i, a)| {
                                    ub_rules::bind_operand(
                                        tcx,
                                        body,
                                        &origin_ctx,
                                        root_def_id,
                                        &subst_ty,
                                        &format!("arg{i}"),
                                        &a.node,
                                    )
                                })
                                .collect(),
                            "not_applicable",
                            Some(vec![ub_rules::atomic_pred(
                                "target_feature_enabled",
                                &format!("Callee `{pub_path}` requires target feature(s): {feat_list}."),
                                Some("target_feature.cpu_support"),
                            )]),
                            vec![format!(
                                "Callee `{pub_path}` requires target feature(s): {feat_list}"
                            )],
                            Vec::new(),
                            Some(vec!["target_feature.cpu_support".to_string()]),
                            Some(can_unwind),
                        ) {
                            obl_target_features.insert(obl_id, missing_features.clone());
                        }
                    }

                    // Bind fine-grained Stage I `GuardedObligation`(s) ONLY for `unsafe` callees.
                    // Do NOT name-guess rules for ordinary non-std local callees that will be
                    // expanded via MIR BFS right below (their real MIR produces exact obligations).
                    let will_expand_locally = depth < max_depth
                        && expand_target_def_id
                            .is_some_and(|did| did.is_local() && tcx.is_mir_available(did));
                    let should_use_callee_summary =
                        !will_expand_locally || is_std_core_crate || intrinsic_name.is_some();
                    let callee_matches = if is_unsafe && should_use_callee_summary {
                        ub_rules::classify_callee_ub_rules(
                            &pub_path,
                            &def_path,
                            intrinsic_name.as_deref(),
                        )
                    } else {
                        Vec::new()
                    };
                    if !callee_matches.is_empty() {
                        let bound_args: Vec<BoundOperand> = args
                            .iter()
                            .enumerate()
                            .map(|(i, a)| {
                                let role = match i {
                                    0 => "arg0_ptr_or_self",
                                    1 => "arg1",
                                    2 => "arg2",
                                    _ => "arg",
                                };
                                ub_rules::bind_operand(
                                    tcx,
                                    body,
                                    &origin_ctx,
                                    root_def_id,
                                    &subst_ty,
                                    role,
                                    &a.node,
                                )
                            })
                            .collect();
                        let val_sens = dest_ty
                            .map(|t| ub_rules::classify_type_validity(tcx, t, 0))
                            .unwrap_or("generic_or_unknown");
                        let arg0_pointee_ty = args.first().and_then(|a| {
                            ub_rules::extract_ptr_pointee_ty(tcx, subst_ty(a.node.ty(body, tcx)))
                        });

                        for m in callee_matches {
                            // Avoid duplicate/spurious C6.2 fallback when `tcx.codegen_fn_attrs`
                            // already provided exact `#[target_feature]` checks above.
                            if m.rule_id == "C6.2_TargetFeatureAndFnPtrAbi"
                                && !callee_enabled_features.is_empty()
                            {
                                continue;
                            }
                            // Plan A: Type-sensitive refinement for non-inlined std `C1.4`/`C1.6`/`C1.1`
                            // primitive calls so `UnsafeCell` and `MaybeUninit` match `Rvalue::Ref`/`Use`.
                            let mut effective_rule_id = m.rule_id;
                            let mut effective_val_sens = val_sens;
                            let mut effective_pred_override = m.predicate_override;
                            let mut effective_slot_override = m.slot_override;
                            if matches!(
                                m.rule_id,
                                "C1.4_PtrToSharedRef" | "C1.6_PtrToMutRef" | "C1.1_RawLoad"
                            ) {
                                let pointee_val_sens = arg0_pointee_ty
                                    .map(|t| ub_rules::classify_type_validity(tcx, t, 0))
                                    .unwrap_or(val_sens);
                                if m.rule_id == "C1.4_PtrToSharedRef"
                                    && arg0_pointee_ty.is_some_and(|t| {
                                        ub_rules::ty_contains_direct_unsafe_cell(tcx, t, 0)
                                    })
                                {
                                    effective_rule_id = "C1.5_PtrToCellRef";
                                    effective_val_sens = "uninit_allowed";
                                    effective_pred_override = None;
                                    effective_slot_override = None;
                                } else if pointee_val_sens == "uninit_allowed"
                                    && effective_pred_override.is_none()
                                {
                                    effective_val_sens = pointee_val_sens;
                                    let (po, so) = ub_rules::c1_uninit_exempt_overrides(
                                        spec,
                                        effective_rule_id,
                                    );
                                    effective_pred_override = po;
                                    effective_slot_override = so;
                                } else if arg0_pointee_ty.is_some() {
                                    effective_val_sens = pointee_val_sens;
                                }
                            }
                            if let Some(rule) = spec.ub_rule(effective_rule_id) {
                                push_hazard(
                                    &rule.hazard_category,
                                    format!(
                                        "Matched Stage I rule `{effective_rule_id}` on `{pub_path}`"
                                    ),
                                    pub_path.clone(),
                                    depth,
                                );
                            }
                            let eff_unwind = if effective_rule_id == "C4.1_DropInPlace" {
                                Some(true)
                            } else {
                                Some(can_unwind)
                            };
                            push_obligation(
                                effective_rule_id,
                                make_site(
                                    &bb_label,
                                    term_idx,
                                    term_span_raw,
                                    format!("{pub_path}(...)"),
                                ),
                                guard.clone(),
                                bound_args.clone(),
                                effective_val_sens,
                                effective_pred_override,
                                Vec::new(),
                                Vec::new(),
                                effective_slot_override,
                                eff_unwind,
                            );

                            if root_is_const_fn
                                && effective_rule_id == "C3.1_TransmuteAndValidity"
                                && let Some(arg0) = args.first()
                                && let Some(ret_ty) = dest_ty
                                && ub_rules::ty_has_pointer_provenance(
                                    tcx,
                                    subst_ty(arg0.node.ty(body, tcx)),
                                    0,
                                )
                                && ub_rules::ty_has_raw_scalar_bytes(tcx, ret_ty, 0)
                            {
                                push_obligation(
                                    "C3.3_ConstProvenance",
                                    make_site(
                                        &bb_label,
                                        term_idx,
                                        term_span_raw,
                                        format!("{pub_path}(...)"),
                                    ),
                                    guard.clone(),
                                    bound_args.clone(),
                                    effective_val_sens,
                                    None,
                                    Vec::new(),
                                    Vec::new(),
                                    None,
                                    Some(false),
                                );
                            }
                        }
                    } else if is_unsafe && dispatch_kind == "generic_or_dyn_trait" {
                        // Generic / dynamic `unsafe trait fn` call with no specialized built-in rule:
                        // bind a `C7.2_UnsafeTraitContract` obligation referencing the trait method's
                        // declared safety contract (rather than guessing a concrete impl).
                        let bound_args: Vec<BoundOperand> = args
                            .iter()
                            .enumerate()
                            .map(|(i, a)| {
                                let role = match i {
                                    0 => "arg0_ptr_or_self",
                                    1 => "arg1",
                                    2 => "arg2",
                                    _ => "arg",
                                };
                                ub_rules::bind_operand(
                                    tcx,
                                    body,
                                    &origin_ctx,
                                    root_def_id,
                                    &subst_ty,
                                    role,
                                    &a.node,
                                )
                            })
                            .collect();
                        push_hazard(
                            "unsafe_trait",
                            format!(
                                "Calls generic/dyn unsafe trait method `{pub_path}` (contract depends on trait definition)"
                            ),
                            pub_path.clone(),
                            depth,
                        );
                        push_obligation(
                            "C7.2_UnsafeTraitContract",
                            make_site(
                                &bb_label,
                                term_idx,
                                term_span_raw,
                                format!("{pub_path}(...)"),
                            ),
                            guard.clone(),
                            bound_args,
                            "not_applicable",
                            Some(vec![ub_rules::atomic_pred(
                                "unsafe_trait_method_contract_upheld",
                                &format!(
                                    "Caller must satisfy the `# Safety` contract declared by trait method `{pub_path}`."
                                ),
                                Some("trait.implementor_invariants"),
                            )]),
                            vec![format!(
                                "Caller must uphold the declared safety contract of generic/dyn trait method `{pub_path}`"
                            )],
                            Vec::new(),
                            Some(vec!["trait.implementor_invariants".to_string()]),
                            Some(can_unwind),
                        );
                    } else if should_use_callee_summary {
                        let fallback = classify_callee_via_fallback_rules(
                            spec,
                            &pub_path,
                            intrinsic_name.as_deref(),
                        );
                        for (cat, desc) in fallback {
                            push_hazard(&cat, desc, pub_path.clone(), depth);
                        }
                    }

                    let callee_dedup_id = resolved_impl_def_id.unwrap_or(callee_def_id);
                    if (is_unsafe || intrinsic_name.is_some() || !missing_features.is_empty())
                        && seen_callees.insert(callee_dedup_id)
                    {
                        let doc_safety_excerpt = if redact_doc && callee_def_id.is_local() {
                            None
                        } else {
                            let impl_doc = resolved_impl_def_id.and_then(|id| {
                                let docs = compat::doc_strings(tcx, id);
                                extract_safety_fn(&docs)
                            });
                            impl_doc.or_else(|| {
                                let docs = compat::doc_strings(tcx, callee_def_id);
                                extract_safety_fn(&docs)
                            })
                        };
                        let resolved_impl_path =
                            resolved_impl_def_id.map(|id| tcx.def_path_str(id));
                        unsafe_callees.push(CalleeNode {
                            caller_def_path: caller_path.clone(),
                            def_path,
                            public_path: pub_path,
                            depth,
                            is_unsafe,
                            is_intrinsic: intrinsic_name.is_some(),
                            intrinsic_name,
                            is_foreign: false,
                            dispatch_kind: dispatch_kind.to_string(),
                            resolved_impl_path,
                            doc_safety_excerpt,
                        });
                    }

                    if depth < max_depth
                        && let Some(target_did) = expand_target_def_id
                        && target_did.is_local()
                        && tcx.is_mir_available(target_did)
                    {
                        let callee_param_origins: Vec<String> = args
                            .iter()
                            .map(|a| {
                                ub_rules::format_operand_origin(
                                    tcx,
                                    body,
                                    &a.node,
                                    &origin_ctx.local_origins,
                                )
                            })
                            .collect();
                        enqueue_target(
                            &mut queue,
                            &mut visited,
                            &mut visited_per_def_id,
                            target_did,
                            expand_target_args,
                            depth + 1,
                            &effective_features,
                            callee_param_origins,
                        );
                    }
                }
                TerminatorKind::TailCall { func, .. } => {
                    if let Some(callee_def_id) = dep_callee_def_id(func)
                        && tcx.is_foreign_item(callee_def_id)
                    {
                        let pub_path = public_def_path(tcx, callee_def_id);
                        blockers.insert(format!(
                            "Tail-calls foreign FFI item `{pub_path}` (Miri cannot execute arbitrary FFI)"
                        ));
                    }
                }
                _ => {}
            }
        }
    }

    if !obl_target_features.is_empty() {
        for obl in &mut guarded_obligations {
            if let Some(feats) = obl_target_features.remove(&obl.obligation_id) {
                obl.required_target_features = feats;
            }
        }
    }

    if runtime_ub_checks.has_runtime_ub_check {
        runtime_ub_checks.warning = Some(
            "MIR contains runtime UB checks (e.g. `assert_unsafe_precondition!` / `ub_checks`). \
             These checks are often partial/cheap subsets and MUST NOT be treated as exhaustive safety contracts."
                .to_string(),
        );
    }

    let blockers_vec: Vec<String> = blockers.into_iter().collect();
    let miri_testable = blockers_vec.is_empty();

    MirAnalysisResult {
        hazards,
        guarded_obligations,
        active_non_ub_notes: non_ub_notes.into_iter().collect(),
        unsafe_callees,
        runtime_ub_checks,
        miri_scope: MiriScopeHint {
            miri_testable,
            blockers: blockers_vec,
        },
        body_def_ids,
    }
}

/// Evaluate a declarative `attribution_policy` against the API's static parameter types.
fn evaluate_attribution_policy(
    policy: &str,
    has_raw_ptr_param: bool,
    has_nonnull_param: bool,
    has_self_ref_only: bool,
) -> (&'static str, String) {
    let has_any_ptr_like_param = has_raw_ptr_param || has_nonnull_param;
    match policy {
        "ptr_non_null" => {
            if has_raw_ptr_param {
                (
                    "caller_required",
                    "Function accepts raw pointer parameter(s); nullability must be specified (including zero-size/zero-len exemption if applicable).".to_string(),
                )
            } else if has_nonnull_param {
                (
                    "statically_enforced",
                    "Non-nullness is statically enforced by `NonNull<T>`; do NOT restate non-null redundantly.".to_string(),
                )
            } else if has_self_ref_only {
                (
                    "self_invariant_or_caller",
                    "Pointer originates from `self` internal fields; state only externally visible receiver/index preconditions.".to_string(),
                )
            } else {
                (
                    "verify_with_miri",
                    "Check whether pointer originates from caller input or an internal invariant.".to_string(),
                )
            }
        }
        "ptr_general" => {
            if has_any_ptr_like_param {
                (
                    "caller_required",
                    "Caller supplies pointer parameter(s) directly.".to_string(),
                )
            } else if has_self_ref_only {
                (
                    "self_invariant_or_caller",
                    "Raw pointer access occurs through `self` internal representation; translate to caller-visible receiver/parameter invariants.".to_string(),
                )
            } else {
                (
                    "verify_with_miri",
                    "Verify whether this precondition is discharged internally or delegated to the caller.".to_string(),
                )
            }
        }
        "verify_with_miri" => (
            "verify_with_miri",
            "Verify exact boundary exemption or CTFE semantics with Miri / const-eval.".to_string(),
        ),
        _ => (
            "caller_required",
            "Obligation cannot be discharged statically by parameter types alone.".to_string(),
        ),
    }
}

/// Data-driven canonical slot builder derived purely from Stage I
/// `GuardedObligation`s (falling back to coarse `hazards` only when
/// `obligations` is empty).
pub fn build_canonical_slots_with_obligations(
    spec: &AgentSafetySpec,
    hazards: &[HazardFinding],
    obligations: &[GuardedObligation],
    params: &[ParamInfo],
    is_const_fn: bool,
    kind: &str,
) -> Vec<CanonicalSlot> {
    let has_raw_ptr_param = params.iter().any(|p| {
        p.wrapper_tags
            .iter()
            .any(|t| t == "raw_ptr_const" || t == "raw_ptr_mut")
    });
    let has_nonnull_param = params
        .iter()
        .any(|p| p.wrapper_tags.iter().any(|t| t == "non_null"));
    let has_self_ref_only = !(has_raw_ptr_param || has_nonnull_param)
        && params.first().is_some_and(|p| {
            p.name == "self"
                && p.wrapper_tags
                    .iter()
                    .any(|t| t == "shared_ref" || t == "mut_ref")
        });

    let mut active: BTreeMap<String, (String, String)> = BTreeMap::new();

    if !obligations.is_empty() {
        for obl in obligations {
            let cat = spec
                .ub_rule(&obl.rule_id)
                .map(|r| r.hazard_category.clone())
                .unwrap_or_else(|| obl.family.clone());
            for sid in &obl.canonical_slot_ids {
                active
                    .entry(sid.clone())
                    .or_insert_with(|| (cat.clone(), format!("ub_rule:{}", obl.rule_id)));
            }
        }
    } else {
        for h in hazards {
            if let Some(slot_ids) = spec.hazard_to_slots.get(&h.category) {
                for sid in slot_ids {
                    active.entry(sid.clone()).or_insert_with(|| {
                        (h.category.clone(), format!("mir_hazard:{}", h.category))
                    });
                }
            }
        }
    }

    if kind == "unsafe trait"
        && let Some(slot_ids) = spec.hazard_to_slots.get("unsafe_trait")
    {
        for sid in slot_ids {
            active.entry(sid.clone()).or_insert_with(|| {
                ("unsafe_trait".to_string(), "item_kind:unsafe_trait".to_string())
            });
        }
    }

    if is_const_fn && !active.is_empty() {
        active
            .entry("const_eval.provenance_and_ctfe".to_string())
            .or_insert_with(|| ("const_fn".to_string(), "item_modifier:const_fn".to_string()));
    }

    let mut out = Vec::new();
    for slot_spec in &spec.slot_catalog {
        if let Some((cat, source)) = active.get(&slot_spec.slot_id) {
            let (attribution, reason) = evaluate_attribution_policy(
                &slot_spec.attribution_policy,
                has_raw_ptr_param,
                has_nonnull_param,
                has_self_ref_only,
            );
            out.push(CanonicalSlot {
                slot_id: slot_spec.slot_id.clone(),
                tier: slot_spec.tier,
                hazard_category: cat.clone(),
                source: source.clone(),
                requirement_template: slot_spec.requirement_template.clone(),
                attribution: attribution.to_string(),
                attribution_reason: reason,
            });
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nonnull_param_marks_non_null_slot_statically_enforced() {
        let spec = AgentSafetySpec::builtin();
        let rule = spec.ub_rule("C1.1_RawLoad").unwrap();
        let obl = ub_rules::instantiate_obligation(
            "obl_0".to_string(),
            rule,
            MirSiteInfo {
                caller_def_path: "demo::read_nn".to_string(),
                depth: 0,
                bb: "bb0".to_string(),
                stmt_idx: 0,
                span: "src/lib.rs:1".to_string(),
                source_snippet: None,
                mir_syntax: "*p".to_string(),
            },
            GuardConditionInfo::default(),
            Vec::new(),
            "arbitrary_init_bits",
            None,
            Vec::new(),
            Vec::new(),
            None,
            Some(false),
        );
        let params = vec![ParamInfo {
            index: 0,
            name: "p".to_string(),
            ty: "NonNull<T>".to_string(),
            wrapper_tags: vec!["non_null".to_string()],
            is_generic_or_unsized: true,
        }];
        let slots =
            build_canonical_slots_with_obligations(&spec, &[], &[obl], &params, false, "unsafe fn");
        let nn = slots.iter().find(|s| s.slot_id == "ptr.non_null").unwrap();
        let align = slots.iter().find(|s| s.slot_id == "ptr.aligned").unwrap();
        assert_eq!(nn.attribution, "statically_enforced");
        assert_eq!(align.attribution, "caller_required");
        assert!(nn.tier <= align.tier);
    }

    #[test]
    fn stage1_cell_ref_obligation_omits_initialized_slot_and_adds_sync_slot() {
        let spec = AgentSafetySpec::builtin();
        let rule = spec.ub_rule("C1.5_PtrToCellRef").unwrap();
        let obl = ub_rules::instantiate_obligation(
            "obl_0".to_string(),
            rule,
            MirSiteInfo {
                caller_def_path: "demo::from_ptr".to_string(),
                depth: 0,
                bb: "bb0".to_string(),
                stmt_idx: 0,
                span: "src/lib.rs:1".to_string(),
                source_snippet: None,
                mir_syntax: "_0 = &(*_1)".to_string(),
            },
            GuardConditionInfo::default(),
            Vec::new(),
            "uninit_allowed",
            None,
            Vec::new(),
            Vec::new(),
            None,
            Some(false),
        );
        let params = vec![ParamInfo {
            index: 0,
            name: "p".to_string(),
            ty: "*const AtomicU32".to_string(),
            wrapper_tags: vec!["raw_ptr_const".to_string()],
            is_generic_or_unsized: false,
        }];
        let slots =
            build_canonical_slots_with_obligations(&spec, &[], &[obl], &params, false, "unsafe fn");
        assert!(!slots.iter().any(|s| s.slot_id == "ptr.initialized_value"));
        assert!(
            slots
                .iter()
                .any(|s| s.slot_id == "sync.aliasing_and_race_freedom")
        );
    }

    #[test]
    fn stage1_unaligned_obligation_omits_aligned_slot() {
        let spec = AgentSafetySpec::builtin();
        let rule = spec.ub_rule("C1.3_UnalignedLoadStore").unwrap();
        let obl = ub_rules::instantiate_obligation(
            "obl_0".to_string(),
            rule,
            MirSiteInfo {
                caller_def_path: "demo::read_u".to_string(),
                depth: 0,
                bb: "bb0".to_string(),
                stmt_idx: 0,
                span: "src/lib.rs:1".to_string(),
                source_snippet: None,
                mir_syntax: "core::ptr::read_unaligned(...)".to_string(),
            },
            GuardConditionInfo::default(),
            Vec::new(),
            "arbitrary_init_bits",
            None,
            Vec::new(),
            Vec::new(),
            None,
            Some(false),
        );
        let params = vec![ParamInfo {
            index: 0,
            name: "p".to_string(),
            ty: "*const u32".to_string(),
            wrapper_tags: vec!["raw_ptr_const".to_string()],
            is_generic_or_unsized: false,
        }];
        let slots =
            build_canonical_slots_with_obligations(&spec, &[], &[obl], &params, false, "unsafe fn");
        assert!(!slots.iter().any(|s| s.slot_id == "ptr.aligned"));
        assert!(slots.iter().any(|s| s.slot_id == "ptr.valid_for_reads"));
    }
}
