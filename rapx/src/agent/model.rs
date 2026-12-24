use crate::agent::spec::AtomicPredicate;
use serde::Serialize;
use std::collections::BTreeMap;

/// Crate-level unsafe API inventory report for AI Agent triage and sibling discovery.
#[derive(Debug, Clone, Serialize)]
pub struct InventoryReport {
    pub crate_name: String,
    pub summary: InventorySummary,
    pub apis: Vec<InventoryEntry>,
    /// Grouped by `(owner_type or module_path)` so Agents can enforce cross-API consistency.
    pub sibling_groups: BTreeMap<String, Vec<String>>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct InventorySummary {
    pub total: usize,
    pub public: usize,
    pub private: usize,
    pub unsafe_apis: usize,
    pub safe_with_unsafe_block: usize,
    pub has_safety_doc: usize,
    pub non_standard_safety_heading: usize,
    pub doc_without_safety: usize,
    pub no_doc: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct InventoryEntry {
    pub def_path: String,
    pub public_path: String,
    pub symbol_name: String,
    pub module_path: String,
    pub owner_type: Option<String>,
    pub kind: String,
    pub visibility: String,
    pub is_unsafe_api: bool,
    pub has_unsafe_block: bool,
    pub doc_status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub safety_heading: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub safety_heading_format_warning: Option<String>,
    pub location: String,
    pub signature: String,
    pub sibling_group: String,
}

/// Response wrapper for `cargo rapx agent query --api <pattern>`.
#[derive(Debug, Clone, Serialize)]
pub struct QueryReport {
    pub crate_name: String,
    pub query: String,
    pub matched_count: usize,
    pub items: Vec<ApiSafetyContext>,
}

/// Index written by `cargo rapx agent batch`.
#[derive(Debug, Clone, Serialize)]
pub struct BatchIndex {
    pub crate_name: String,
    pub total_exported: usize,
    pub redacted: bool,
    pub entries: Vec<BatchIndexEntry>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BatchIndexEntry {
    pub def_path: String,
    pub kind: String,
    pub visibility: String,
    pub doc_status: String,
    pub miri_testable: bool,
    pub hazard_categories: Vec<String>,
    pub ub_rule_ids: Vec<String>,
    pub obligation_count: usize,
    pub discharged_predicate_count: usize,
    pub residual_predicate_count: usize,
    pub file: String,
}

/// Deep static safety context for a single API item, consumed on demand by an AI Agent.
#[derive(Debug, Clone, Serialize)]
pub struct ApiSafetyContext {
    pub crate_name: String,
    pub def_path: String,
    pub public_path: String,
    pub symbol_name: String,
    pub module_path: String,
    pub owner_type: Option<String>,
    pub kind: String,
    pub visibility: String,
    pub location: String,
    pub signature: String,
    pub is_unsafe_api: bool,
    pub is_const_fn: bool,
    pub in_unsafe_trait_impl: bool,
    pub has_mir_body: bool,
    /// Static analysis scope:
    /// `"mir_analyzed"` | `"bodyless_trait_method"` | `"trait_decl"` | `"bodyless_intrinsic_or_decl"`.
    pub analysis_scope: String,
    /// Populated for `"bodyless_trait_method"` (required `unsafe trait fn` with no MIR body):
    /// provides the parent trait's docs and all methods defined on the trait so Stage III Agent
    /// can infer from trait-level design context or explicitly declare insufficient information.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parent_trait_context: Option<ParentTraitContext>,
    pub params: Vec<ParamInfo>,
    pub return_ty: Option<String>,
    pub doc: DocInfo,
    pub hazards: Vec<HazardFinding>,
    pub obligation_summary: ObligationSummary,
    pub guarded_obligations: Vec<GuardedObligation>,
    pub stage2_inference: Stage2InferenceReport,
    pub active_non_ub_notes: Vec<String>,
    pub canonical_slots: Vec<CanonicalSlot>,
    pub unsafe_callees: Vec<CalleeNode>,
    pub runtime_ub_checks: RuntimeUbCheckInfo,
    pub miri_scope: MiriScopeHint,
    pub type_fingerprints: Vec<TypeFingerprint>,
    pub siblings: Vec<SiblingInfo>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ParamInfo {
    pub index: usize,
    pub name: String,
    pub ty: String,
    /// Wrapper/pointer classification tags, e.g. `raw_ptr_const`, `raw_ptr_mut`,
    /// `shared_ref`, `mut_ref`, `non_null`, `maybe_uninit`, `unsafe_cell`, `slice`.
    pub wrapper_tags: Vec<String>,
    pub is_generic_or_unsized: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct DocInfo {
    pub status: String,
    pub redacted: bool,
    pub safety_section: Option<String>,
    /// Matched heading/label (e.g. `"# Safety"`, `"## Safety"`, `"**Safety:**"`), if any.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub safety_heading: Option<String>,
    /// Non-`None` when safety documentation exists but does not use standard Markdown H1 `# Safety`,
    /// allowing Stage III Agents to report a formatting issue rather than a missing safety doc.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub safety_heading_format_warning: Option<String>,
    pub full_doc: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct HazardFinding {
    pub category: String,
    pub evidence: String,
    pub op_or_callee: String,
    pub depth: usize,
}

/// Mandatory canonical SCIR slot derived from RAPx contract tags or MIR hazards,
/// paired with static responsibility attribution to prevent over-restriction and implicit bloat.
#[derive(Debug, Clone, Serialize)]
pub struct CanonicalSlot {
    pub slot_id: String,
    pub tier: u8,
    pub hazard_category: String,
    pub source: String,
    pub requirement_template: String,
    /// One of `caller_required`, `statically_enforced`, `self_invariant_or_caller`, `verify_with_miri`.
    pub attribution: String,
    pub attribution_reason: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct CalleeNode {
    pub caller_def_path: String,
    pub def_path: String,
    pub public_path: String,
    pub depth: usize,
    pub is_unsafe: bool,
    pub is_intrinsic: bool,
    pub intrinsic_name: Option<String>,
    pub is_foreign: bool,
    /// Call dispatch classification:
    /// `"direct"` | `"concrete_trait_impl"` | `"concrete_trait_default"` |
    /// `"generic_or_dyn_trait"` | `"foreign"`.
    pub dispatch_kind: String,
    /// When a trait method call resolves statically via `Instance::try_resolve` to a concrete
    /// impl method, records the resolved impl `def_path`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub resolved_impl_path: Option<String>,
    /// Existing `# Safety` excerpt of local/std callee (omitted if redacted).
    pub doc_safety_excerpt: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct RuntimeUbCheckInfo {
    pub has_runtime_ub_check: bool,
    pub has_debug_assert_or_panic: bool,
    pub warning: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct MiriScopeHint {
    pub miri_testable: bool,
    pub blockers: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct TypeFingerprint {
    pub type_name: String,
    pub adt_kind: String,
    pub fields: Vec<FieldFingerprint>,
    /// High-signal wrapper markers such as `NonNull`, `Unique`, `BoxRaw`, `UnsafeCell`,
    /// `MaybeUninit`, `ManuallyDrop`, `RawPtr`, `PhantomData`.
    pub wrapper_markers: Vec<String>,
    pub constructors: Vec<String>,
    pub mut_methods: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct FieldFingerprint {
    pub name: String,
    pub ty: String,
    pub visibility: String,
    pub markers: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct SiblingInfo {
    pub def_path: String,
    pub symbol_name: String,
    pub kind: String,
    pub is_unsafe_api: bool,
    pub doc_status: String,
    pub safety_section: Option<String>,
}

/// Parent trait context attached to bodyless required `unsafe trait fn` declarations
/// where static MIR analysis is not applicable.
#[derive(Debug, Clone, Serialize)]
pub struct ParentTraitContext {
    pub trait_def_path: String,
    pub is_unsafe_trait: bool,
    pub trait_doc: Option<String>,
    pub trait_safety_section: Option<String>,
    pub trait_methods: Vec<TraitMethodSummary>,
}

#[derive(Debug, Clone, Serialize)]
pub struct TraitMethodSummary {
    pub def_path: String,
    pub symbol_name: String,
    pub signature: String,
    pub is_unsafe: bool,
    pub has_default_body: bool,
    pub safety_section: Option<String>,
}

/// Summary of Stage I guarded UB obligations bound for an API.
#[derive(Debug, Clone, Default, Serialize)]
pub struct ObligationSummary {
    pub total_obligations: usize,
    pub rule_counts: BTreeMap<String, usize>,
    pub family_counts: BTreeMap<String, usize>,
    pub conditional_obligations: usize,
    pub unwinding_obligations: usize,
}

/// Stage I output: A fine-grained Miri-detectable UB operation site in MIR
/// bound to its operands, dominating path guard, native atomic precondition
/// predicates, exemptions, state transitions, and normal/unwind exit semantics.
#[derive(Debug, Clone, Serialize)]
pub struct GuardedObligation {
    /// Deterministic per-API ID (`"obl_0"`, `"obl_1"`, ...).
    pub obligation_id: String,
    /// Fine-grained UB rule ID from `AgentSafetySpec::ub_operation_rules` (e.g. `"C1.5_PtrToCellRef"`).
    pub rule_id: String,
    /// Family ID (e.g. `"F1_DerefAndRef"`).
    pub family: String,
    /// Official Rust Reference clause anchors (`[safety.*]`, `[unsafe.*]`, `[undefined.*]`).
    pub reference_clauses: Vec<String>,
    /// Native atomic precondition sub-items owned by this UB operation rule
    /// (for per-predicate `Discharged` vs `Residual` evaluation in Stage II).
    pub atomic_predicates: Vec<AtomicPredicate>,
    /// MIR program point (`Site`).
    pub site: MirSiteInfo,
    /// Dominating CFG branch guard leading to `site` (`Guard`, excluding `ub_checks`).
    pub guard: GuardConditionInfo,
    /// Concrete MIR operands bound at `site` (`Binding`), with def-chain origin hints.
    pub operands: Vec<BoundOperand>,
    /// Pointee/destination bit-validity sensitivity:
    /// `"uninit_allowed"`, `"arbitrary_init_bits"`, `"restricted_bit_pattern"`,
    /// `"generic_or_unknown"`, or `"not_applicable"`.
    pub validity_sensitivity: String,
    /// Instantiated safety preconditions (`Predicate / Requires`).
    pub requires_predicates: Vec<String>,
    /// Applicable boundary exemptions (`ZST`, `len == 0`, `UnsafeCell`, `MaybeUninit`, `p1 == p2`, etc.).
    pub exemptions: Vec<String>,
    /// Post-state fact updates (`Transition`) for Stage II forward analysis.
    pub transitions: Vec<String>,
    /// Modified memory/places (`Modifies`) for Stage II preservation/invalidation.
    pub modifies: Vec<String>,
    /// Exit behavior (`Normal · Unwind`) at this MIR site.
    pub exits: SiteExitsInfo,
    /// Associated canonical slot IDs from `slot_catalog`.
    pub canonical_slot_ids: Vec<String>,
    /// Required `#[target_feature]` capability names for `C6.2_TargetFeatureAndFnPtrAbi` sites.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub required_target_features: Vec<String>,
}

/// Machine-extracted layout summary for a bound operand or its pointee type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OperandLayoutInfo {
    pub target_ty: String,
    pub is_sized: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub size_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub align_bytes: Option<u64>,
    pub is_zst: bool,
    pub is_generic: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct MirSiteInfo {
    pub caller_def_path: String,
    pub depth: usize,
    pub bb: String,
    pub stmt_idx: usize,
    pub span: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_snippet: Option<String>,
    pub mir_syntax: String,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct GuardConditionInfo {
    pub is_conditional: bool,
    pub branch_conditions: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BoundOperand {
    /// Semantic role in the rule (`"ptr"`, `"src"`, `"dst"`, `"count"`, `"len"`, `"value"`, `"cond"`, `"callee"`, `"receiver"`, ...).
    pub role: String,
    /// MIR surface syntax (`"_1"`, `"(*_1).0"`, `"const 1_usize"`).
    pub mir_expr: String,
    /// Static Rust type at the site.
    pub ty: String,
    /// Pointee type if `ty` is `*const T`, `*mut T`, `&T`, `&mut T`, or `NonNull<T>`.
    pub pointee_ty: Option<String>,
    /// Def-chain origin traced toward function entry (`"param:0(ptr)"`, `"param:0(self).ptr"`, `"static:FOO"`, `"const:0"`, `"local:_5"`).
    pub entry_origin: String,
    /// Wrapper/pointer classification tags on this operand's type.
    pub wrapper_tags: Vec<String>,
    /// Compiler-extracted layout metadata for this operand (or its pointee type when pointer-like).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub layout: Option<OperandLayoutInfo>,
}

#[derive(Debug, Clone, Serialize)]
pub struct SiteExitsInfo {
    pub normal: String,
    pub can_unwind: bool,
    pub unwind_note: String,
}

/// Stage II (`II. Infer contracts & invariants`) output report attached to each API context.
#[derive(Debug, Clone, Default, Serialize)]
pub struct Stage2InferenceReport {
    /// Entry-level static facts derived from parameter types & layouts (Stage II-A seed).
    pub entry_facts: Vec<EntryFact>,
    /// Aggregate counts of atomic predicates across all Stage I obligations.
    pub discharge_summary: DischargeSummary,
    /// Per-obligation, per-atomic-predicate verdicts with machine-checked certificates.
    pub obligation_verdicts: Vec<ObligationVerdict>,
    /// Backward-sliced candidate contract clauses (`guard => condition`) for every residual predicate.
    pub candidate_contract_clauses: Vec<CandidateContractClause>,
    /// Deduplicated residual clauses grouped by `(rule_id, predicate_id, slot_id, normalized_target)`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub grouped_residual_clauses: Vec<GroupedResidualClause>,
    /// Stage II-C ADT representation invariant view (populated when `Self` is a local ADT with unsafe wrappers or capability-token invariants).
    pub struct_invariant_view: Option<StructInvariantView>,
}

#[derive(Debug, Clone, Serialize)]
pub struct EntryFact {
    pub param_name: String,
    pub param_ty: String,
    pub fact_kind: String,
    pub discharged_predicates: Vec<String>,
    pub reason: String,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct DischargeSummary {
    pub total_predicates: usize,
    pub discharged: usize,
    pub residual: usize,
    pub conditional_residual: usize,
    pub miri_probe_candidates: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct ObligationVerdict {
    pub obligation_id: String,
    pub rule_id: String,
    pub site_bb: String,
    pub site_stmt_idx: usize,
    pub predicate_verdicts: Vec<PredicateVerdict>,
}

#[derive(Debug, Clone, Serialize)]
pub struct PredicateVerdict {
    pub predicate_id: String,
    pub slot_id: Option<String>,
    /// One of `"discharged"`, `"residual"`, `"conditional_residual"`.
    pub status: String,
    /// Machine certificate when `status == "discharged"`:
    /// `"TypeLayoutIdentity"` | `"StaticParamType"` | `"DominatingPriorStore"` |
    /// `"LocallyFreshSource"` | `"CheckedStructInvariant"`.
    pub certificate_kind: Option<String>,
    pub certificate_detail: String,
    /// Active non-debug dominating path guards (`Rule B3`).
    pub path_guard: Vec<String>,
    /// Whether Stage III should run a Miri counterfactual falsification probe (`¬d_i`).
    pub miri_falsification_probe_applicable: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct CandidateContractClause {
    pub clause_id: String,
    pub obligation_id: String,
    pub predicate_id: String,
    pub slot_id: Option<String>,
    /// `"residual"` or `"conditional_residual"`.
    pub status: String,
    pub guard_conditions: Vec<String>,
    pub target_expr: String,
    pub bound_entry_targets: Vec<String>,
    pub mentions_private_self_field: bool,
    pub candidate_formula: String,
    pub mir_slice: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_snippet: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rust_explanation: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub operand_layout: Option<OperandLayoutInfo>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mitigation_hints: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct GroupedResidualClause {
    pub group_id: String,
    pub rule_id: String,
    pub predicate_id: String,
    pub slot_id: Option<String>,
    /// `"residual"` if any merged clause is `"residual"`, else `"conditional_residual"`.
    pub status: String,
    pub target_expr: String,
    pub bound_entry_targets: Vec<String>,
    pub mentions_private_self_field: bool,
    pub site_count: usize,
    pub sites: Vec<String>,
    pub obligation_ids: Vec<String>,
    pub clause_ids: Vec<String>,
    pub distinct_guards: Vec<String>,
    pub representative_formula: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub source_snippets: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub operand_layout: Option<OperandLayoutInfo>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mitigation_hints: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct StructInvariantView {
    pub adt_name: String,
    pub encapsulation_closed: bool,
    pub private_unsafe_fields: Vec<String>,
    pub public_unsafe_fields: Vec<String>,
    pub safe_constructors: Vec<ConstructorSummary>,
    pub unsafe_constructors: Vec<ConstructorSummary>,
    pub safe_mutators: Vec<MutatorSummary>,
    pub unsafe_mutators: Vec<MutatorSummary>,
    pub safe_consumers_and_drop: Vec<ConsumerObligationSummary>,
    pub verified_invariant_protected_fields: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub guaranteed_target_features: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invariant_existence_triggers: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pure_safe_unsafe_methods: Vec<String>,
    pub inferred_invariant_hints: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ConstructorSummary {
    pub def_path: String,
    pub is_unsafe: bool,
    pub field_initializers: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub established_target_features: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct MutatorSummary {
    pub def_path: String,
    pub is_unsafe: bool,
    pub modified_fields: Vec<String>,
    pub guards: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ConsumerObligationSummary {
    pub def_path: String,
    pub is_drop: bool,
    pub rule_ids: Vec<String>,
    pub relied_fields: Vec<String>,
    pub required_predicates: Vec<String>,
}
