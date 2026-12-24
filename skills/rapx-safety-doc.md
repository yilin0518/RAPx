---
name: rapx-safety-doc
description: Use when generating, auditing, or verifying `# Safety` (and companion `# Panics`/behavioral) documentation for Unsafe Rust APIs using RAPx Stage I (19 Miri-scope UB obligations), Stage II (compiler-fact attribution, source-level projection, and E1–E4 struct invariant view — no formal proof / no SMT), and Stage III (deterministic Bidirectional Miri Oracle via `cargo rapx agent verify-miri`, three-layer consistency rendering, and `Contract D` audit triage).
---

# RAPx Agent-Assisted Unsafe Rust Safety Documentation Generation & Auditing

This skill defines the end-to-end **Stage I -> Stage II -> Stage III** protocol for generating and auditing Unsafe Rust safety documentation with `cargo rapx agent`.

## Core Principles

1. **Dual-Channel Separation (UB vs Non-UB Behavior)**:
   - `# Safety` MUST contain **only** caller/implementor preconditions whose violation can cause Undefined Behavior (UB) under the Rust Reference.
   - Non-UB behaviors (`E1`–`E6`: memory leaks / skipped `Drop`, deadlocks, wrapping/saturating/checked arithmetic, explicit panics/aborts, safe logic errors, pointer-to-address casts) MUST **never** be placed inside `# Safety` as UB preconditions.
   - Instead, `E1`–`E6` MUST be checked and documented in companion non-UB documentation sections (`# Panics` for `E4`, or main body / behavior notes for `E1`/`E2`/`E3`/`E5`/`E6`) because they directly affect program correctness and caller expectations.
2. **Evidence Over Guessing**: Never invent UB obligations without Stage I/II MIR evidence or Miri witnesses. When static & dynamic evidence is genuinely insufficient (e.g., `bodyless_trait_method` or out-of-Miri-scope FFI/`asm!`), declare uncertainty explicitly instead of hallucinating.
3. **Miri Non-Detection Is Not a Soundness Proof**: Miri failing to trigger UB on a test harness does not prove safety for concurrency, generic `T`, or untested paths. Never silently drop real static residual obligations that Miri cannot exercise.

---

## Step 1: Collect Stage I + Stage II Static Evidence

Run `cargo rapx agent` inside the target crate directory:

```shell
# 1. Discover unsafe APIs, doc coverage, and sibling groups
cargo rapx agent inventory --pub-only --output inventory.json

# 2. Query deep Stage I + Stage II context for a specific API
cargo rapx agent query --api "<def_path_or_substring>" --output api_ctx.json

# (Use `--redact-doc` during blind generation benchmarks to prevent doc leakage)
cargo rapx agent batch --pub-only --output-dir ./rapx_out
```

Inspect `api_ctx.json` in this exact routing order:

1. **Check `analysis_scope`**:
   - `"bodyless_trait_method"` (required `unsafe trait fn` with no MIR body):
     - **Do NOT fabricate static MIR obligations or run Miri.**
     - Read `parent_trait_context` (`trait_doc`, `trait_safety_section`, and all `trait_methods` signatures/safety sections).
     - Attempt to infer the method's safety contract strictly from the trait's documented invariants and sibling trait methods. If context is insufficient to determine a unique contract, output an explicit `[UNRESOLVED / INSUFFICIENT CONTEXT]` note listing what design intent is missing.
   - `"trait_decl"` (`unsafe trait`): Focus on implementor-side obligations (`C7.2_UnsafeTraitContract`) relied upon by safe generic consumers.
   - `"mir_analyzed"`: Proceed to Step 2.
2. **Check `miri_scope`**:
   - If `miri_scope.miri_testable == false`, record `miri_scope.blockers` (e.g. foreign FFI, `asm!`), skip Step 2 Miri execution for the blocked paths, and annotate output with `[NOT MIRI-VERIFIED: <blocker>]`.
3. **Inspect Stage I & Stage II Outputs**:
   - `guarded_obligations`: 19-rule Miri-detectable UB operations (`C1.1`–`C7.2`), `atomic_predicates`, `guard`, `site.source_snippet`, `operands` (with compiler-extracted `layout`: `size_bytes`, `align_bytes`, `is_sized`, `is_zst`, `is_generic` and cross-call `entry_origin`), `exemptions`, `exits`.
   - `stage2_inference.obligation_verdicts`: per-predicate `status` (`discharged` / `residual` / `conditional_residual`), compiler-fact certificate (`TypeLayoutIdentity`, `StaticParamType`, `DominatingPriorStore`, `LocallyFreshSource`, `CheckedStructInvariant` — no SMT/Z3), and **`miri_falsification_probe_applicable`**.
   - `stage2_inference.grouped_residual_clauses`: **primary deduplicated Stage III checklist** merging repeated loop/branch sites by `(rule_id, predicate_id, slot_id, normalized_target)` with `site_count`, `sites`, `distinct_guards`, `source_snippets`, `operand_layout`, `mitigation_hints`, and `obligation_ids` / `clause_ids` linking back to per-site `mir_slice`.
   - `stage2_inference.candidate_contract_clauses`: full per-site backward-sliced `guard => condition` formulas, `source_snippet`, `rust_explanation`, `operand_layout`, non-binding `mitigation_hints`, `bound_entry_targets`, `mir_slice`, and **`mentions_private_self_field`** (use for drill-down from `grouped_residual_clauses`).
   - `stage2_inference.struct_invariant_view`: `encapsulation_closed`, `invariant_existence_triggers` (`E1_SafeConsumerUsesUnsafe`, `E2_PureSafeUnsafeMethod`, `E3_ConstructorTargetFeature`, `E4_PrivateUnsafePrimitiveField` — all gated on private-field prerequisite), `pure_safe_unsafe_methods`, `verified_invariant_protected_fields`, `guaranteed_target_features` (constructor-gated capability-token invariants collected across all structs), `inferred_invariant_hints`.
   - `canonical_slots`: check which slots rolled up to `"discharged_in_stage2"`.
   - `active_non_ub_notes`: observed `E1`–`E6` non-UB behaviors for companion doc checking/generation.
   - `unsafe_callees`: check `dispatch_kind` (`concrete_trait_impl` was already expanded via MIR BFS; `generic_or_dyn_trait` relies on the callee trait method's `doc_safety_excerpt`).

---

## Step 2: Stage III Bidirectional Miri Oracle (`cargo rapx agent verify-miri`)

For `"mir_analyzed"` APIs with `miri_scope.miri_testable == true`, construct a JSON `MiriBatchRequest` and run:

```shell
cargo rapx agent verify-miri --request miri_req.json --output miri_verdicts.json --timeout-secs 60
```

`miri_req.json` schema:

```json
{
  "target_crate": { "name": "my_crate", "path": "/abs/path/to/my_crate", "features": [] },
  "shared_target_dir": "/abs/path/to/shared_miri_target",
  "edition": "2024",
  "offline": false,
  "probes": [
    {
      "case_id": "pos_baseline",
      "probe_kind": "positive_baseline",
      "expected_outcome": "pass",
      "harness_code": "#[test] fn t() { /* valid call */ }"
    },
    {
      "case_id": "neg_obl0_ptr_aligned",
      "probe_kind": "negative_witness",
      "obligation_id": "obl_0",
      "predicate_id": "ptr_aligned",
      "target_rule_id": "C1.1_RawLoad",
      "target_api_symbol": "my_crate::read_raw",
      "disable_debug_assertions": false,
      "expected_outcome": "ub",
      "harness_code": "#[test] fn t() { /* violates ONLY ptr_aligned */ }"
    },
    {
      "case_id": "falsify_obl0_mem_init",
      "probe_kind": "discharge_falsification",
      "obligation_id": "obl_0",
      "predicate_id": "mem_initialized",
      "target_rule_id": "C1.1_RawLoad",
      "target_api_symbol": "my_crate::read_raw",
      "expected_outcome": "pass",
      "harness_code": "#[test] fn t() { /* passes uninit to probe ¬d_j */ }"
    }
  ]
}
```

### Mandatory Probe Discipline

1. **Positive Baseline (`probe_kind: "positive_baseline"`)**: Always run a minimal valid call first. Every `harness_code` MUST contain at least one `#[test]` function (`running 0 tests` yields `no_tests_executed` and never counts as passing). If `baseline_gate_passed == false` (`Baseline_Failed_UB` or `Baseline_Failed_Compile_Or_Panic`), check `warnings` and fix the harness before trusting any witness in that batch!
2. **Negative Witness (`probe_kind: "negative_witness"`)**: Drive probe construction from `stage2_inference.grouped_residual_clauses` (avoiding duplicate probes for repeated loop/branch sites of the same entry target + predicate). For each grouped `residual` / `conditional_residual` predicate $r_i$ (satisfying its `guard` first if conditional), violate **only** $r_i$ while keeping all other conditions valid:
   - `Verified_UB_Witness` -> confirmed necessary UB precondition.
   - `Verified_UB_Witness_SB_Only` -> Stacked Borrows reported aliasing UB, while Tree Borrows passed; review before hard-requiring.
   - `Probe_UB_In_Harness_Or_Different_Family` -> UB occurred outside the target crate/API backtrace or in the wrong rule family; fix the harness and re-run.
   - `Unverified_Panic_Or_Assert` -> panicked even with `-Cdebug-assertions=off` (real `assert!`/`E4` non-UB panic or harness setup panic); NOT classified as UB and NOT refuted without review.
   - `Refuted_By_Miri` -> strictly `pass` under Miri; re-check whether $r_i$ is over-restrictive OR requires a different witness (e.g., generic `T`, multi-threaded data race).
   - `Unverified_Unsupported_Or_Compile` -> keep conservatively as `Unverified_Static_Residual`.
3. **Discharge Falsification Probe (`probe_kind: "discharge_falsification"`)**: For every `discharged` predicate with `miri_falsification_probe_applicable == true`, probe $\neg d_j$:
   - `Discharge_Confirmed` -> strictly `pass` under Miri; Stage II discharge corroborated.
   - `Discharge_Falsified_Demote_To_Residual` (`demote_discharge_to_residual == true`) -> **immediately restore** $d_j$ to `Residual` and include it in the `# Safety` contract!
   - `Probe_SB_Only_Aliasing` / `Probe_UB_In_Harness_Or_Different_Family` / `Probe_Inconclusive` -> do NOT auto-demote or claim `Discharge_Confirmed`; inspect harness or aliasing model semantics.
4. **Audit Witness (`probe_kind: "audit_witness"`)**: Confirm `target_crate_in_backtrace` and rule-family matching:
   - `Confirmed_Defect` -> UB matched the target rule family inside the target crate/API backtrace.
   - `Unresolved_SB_Only_Aliasing` / `Probe_UB_In_Harness_Or_Different_Family` / `Unverified_Panic_Or_Assert` -> do NOT blindly report as `Confirmed_Defect` or filter as `Refuted_False_Positive`.
5. **Memory Model, `debug_assert!` Retry & CTFE Rules**:
   - `verify-miri` isolates `MIRIFLAGS`/`RUSTFLAGS` and runs Stacked Borrows by default.
   - If a witness/falsification probe hits `panic`, `verify-miri` automatically retries once with `--release` (disabling `debug_assert!` and default `-Zub-checks` runtime panics in both the harness and dependencies while preserving Miri UB checks) to separate `debug_assert!`-masked UB from real `assert!`/`E4` panics.
   - Tree Borrows (`-Zmiri-tree-borrows`) runs when explicitly requested (`check_tree_borrows`), on aliasing rules (`C1.4`/`C1.5`/`C1.6`/`C5.*`) or `alias_*` predicates, OR whenever Stacked Borrows reports `aliasing_stacked_borrows` (to avoid SB-only false positives).
   - CTFE (`cargo check`) runs when `check_ctfe: true` or `target_rule_id` starts with `C3.3` (`const fn`).

---

## Step 3A: Task A — Safety Documentation Generation (Three-Layer Consistency + Non-UB Companion Check)

Produce documentation from `Checked P` (Stage II verdicts updated by Step 2 Miri Oracle):

### Layer 1: Canonical Slot Skeleton (`# Safety`)
- Order bullets deterministically by Canonical Slot Tier (32 slots, **Tier 1–8**, matching `agent-safety-spec.json` and `docs/safety-ub-rules.md`):
  - **Tier 1 (Pointer Non-Null & Validity)**: `ptr.non_null` -> `ptr.valid_for_reads` -> `ptr.valid_for_writes` -> `ptr.valid_trait_object_metadata`
  - **Tier 2 (Alignment)**: `ptr.aligned`
  - **Tier 3 (Initialization, Bit Validity & String Invariants)**: `ptr.initialized_value` -> `mem.initialized_and_valid` -> `mem.valid_bit_pattern` -> `mem.no_uninit_padding` -> `transmute.valid_bit_pattern` -> `union.active_field_valid` -> `slice.utf8_invariant` -> `slice.cstr_nul_invariant`
  - **Tier 4 (Range, Bounds & Arithmetic Overflow)**: `slice.total_byte_size_le_isize_max` -> `slice.valid_and_initialized_range` -> `ptr_arith.isize_overflow` -> `value.bounds_or_no_overflow`
  - **Tier 5 (Provenance, Allocation & Liveness)**: `ptr_arith.same_allocated_object` -> `alloc.same_allocator_and_layout` -> `mem.ownership_and_liveness`
  - **Tier 6 (Aliasing, Concurrency, Target Features & ABI)**: `ptr.non_overlap` -> `ptr.aliasing_and_lifetime` -> `static_mut.exclusive_sync` -> `sync.aliasing_and_race_freedom` -> `target_feature.cpu_support` -> `fn_ptr.abi_and_contract`
  - **Tier 7 (Drop, Type & Trait Invariants)**: `drop.valid_and_no_double_drop` -> `type_invariant.preserved` -> `pin.structural_pinning_invariant` -> `trait.implementor_invariants`
  - **Tier 8 (Boundary Exemptions & CTFE)**: `ptr.zst_or_zero_len_exemption` -> `const_eval.provenance_and_ctfe`
- **Omit** every slot with `attribution == "discharged_in_stage2"` (unless demoted by Step 2 Miri falsification).
- **Never** include `E1`–`E6` non-UB items inside `# Safety`.
- Include explicit boundary exemptions from `guarded_obligations[].exemptions` where applicable (e.g., ZST / `len == 0` / `MaybeUninit` / `UnsafeCell` / `p1 == p2`).

### Layer 2: Parameter Binding, Guards & Private-Field Translation
- Reference exact parameter names from `params` (`src`, `dst`, `count`, `idx`).
- For `conditional_residual` clauses, explicitly state the guard condition (e.g., `When n > 0, p must ...`).
- Whenever `mentions_private_self_field == true`, translate private field names (`self.ptr`, `self.len`, `self.cap`) into public API terms (e.g., `self.len()`, "the elements of `self`") using `struct_invariant_view`.

### Layer 3: Cross-API Sibling Consistency
- Inspect `siblings` in the same `sibling_group` and align terminology, bullet phrasing, and granularity across sibling methods (e.g., `get_unchecked` vs `get_unchecked_mut`, `read` vs `read_volatile`).

### Dual-Channel Companion Documentation Check (`E1`–`E6` Non-UB Behavior)
For every entry in `active_non_ub_notes` (`E1`–`E6`):
- Check whether the API's existing non-`# Safety` documentation already describes the behavior accurately:
  - **`E4_ExplicitPanicOrAbort`**: Check/supplement `# Panics` (documenting panic conditions such as OOB or assertion failures).
  - **`E1_MemoryLeakOrSkipDrop`**: Check/supplement behavior note explaining that destructors (`Drop`) are skipped / memory may leak if not manually dropped.
  - **`E3_CheckedOrWrappingOverflow`**: Check/supplement behavior note explaining wrapping/saturating/checked arithmetic semantics (so callers do not misinterpret wrapped results as UB or errors).
  - **`E2` / `E5` / `E6`**: Check/supplement relevant non-UB behavioral notes if missing, or flag inaccuracies if existing docs contradict the implementation.

---

## Step 3B: Task B — Existing Documentation Auditing (`Contract D` + Four-Tier Triage)

When auditing an API that already has documentation (`doc.safety_section` / `doc.full_doc`):

1. **Translate Existing `# Safety` -> `Contract D`**:
   - Map every sentence in `doc.safety_section` (keeping verbatim `quote`) onto the same Stage I/II vocabulary (`rule_id`, `atomic_predicate_id`, `slot_id`, `guard_condition`, `exemptions`).
   - Also extract any non-UB claims (`E1`–`E6`) from both `# Safety` (potential misplacement) and `# Panics` / main doc body.
2. **Compare `Checked P` vs `Contract D`**:
   - `Missing Requirement`: predicate in `Checked P` absent from `D`.
   - `Conditional Error`: `conditional_residual` guard missing or wrong in `D`.
   - `Incorrect Requirement` / `Over-restriction`: claim in `D` contradicts Stage II `discharged` certificate, Rust Reference exemptions (e.g., alignment required on `read_unaligned`), or misplaces `E1`–`E6` inside `# Safety`.
   - `Misattributed Obligation`: `D` shifts `StaticParamType` / `LocallyFreshSource` / `CheckedStructInvariant` / `DominatingPriorStore` duties onto the caller.
   - `Ambiguity` / `Inconsistency` / `Broken Reference` / `Insufficient Precision`: cross-check with `siblings` and parameter bindings.
3. **Run `audit_witness` Probes via `cargo rapx agent verify-miri`**:
   - For each `Missing Requirement` / `Conditional Error`, build a harness obeying `D` while violating the missing predicate ($D(x) \land \neg S(x)$).
4. **Classify Every Finding into the Four-Tier UB Triage + Companion Non-UB Channels**:
   - **`Confirmed_Defect` (P0 — Must Fix)**: `audit_witness` reproduced UB under Miri, or hard semantic contradiction (e.g., `E1`–`E6` written as UB inside `# Safety`, alignment demanded on `read_unaligned`). Include minimal `Safety Patch` diff.
   - **`Potential_Over_Restriction` (P1 — Design-Intent Review)**: $S(x) \land \neg D(x)$ (implementation currently allows input forbidden by `D`, which may be an intentional conservative public contract). Do NOT blindly assert it is wrong.
   - **`Unresolved_Static_Concern` (P2 — Human Review)**: Supported by Stage I/II static evidence, but Miri cannot directly trigger/verify it (concurrency, generic `T`, FFI/`asm!`, `bodyless_trait_method`). Retain transparently without polluting P0 precision.
   - **`Refuted_False_Positive` (Filtered — Logged for Metrics)**: Disproved by Stage II machine certificate or Miri witness. Hide from actionable developer alert list; retain in structured audit log for FP-reduction accounting.
   - **Companion Non-UB & Formatting Channels**:
     - **`Formatting_Issue`**: When `doc.safety_heading_format_warning` is non-null (e.g., crate used Markdown level-2..6 headings like `## Safety` .. `###### Safety` instead of standard Markdown H1 `# Safety`), report a **formatting-only issue** suggesting conversion to `# Safety` — do **NOT** falsely classify the API as missing safety documentation if its requirements are already present.
     - **`Non_UB_Behavior_Doc_Suggestion`**: Source doc omits `# Panics` (`E4`) or behavioral note (`E1`/`E3`/etc.) that affects correctness; provide ready-to-add non-`# Safety` text.
     - **`Behavior_Doc_Mismatch`**: Existing non-`# Safety` doc contradicts actual MIR behavior (e.g., claims panic on overflow while code uses `wrapping_add`).

---

## Evidence Record Output Format

Every generated draft or audit report MUST attach a structured Evidence Record containing:
- `api_def_path`, `analysis_scope`, `miri_testable`
- `checked_predicates`: list of `(obligation_id, rule_id, predicate_id, stage2_status, certificate_kind, miri_verdict, final_status)`
- `non_ub_behavior_checks`: list of `(exclusion_id, present_in_safety_wrongly, present_in_behavior_doc, accuracy_status, suggested_note)`
- `audit_findings` (for Task B): grouped by `Confirmed_Defect` / `Potential_Over_Restriction` / `Unresolved_Static_Concern` / `Refuted_False_Positive` / `Behavior_Doc_Mismatch` / `Non_UB_Behavior_Doc_Suggestion`, each citing `site`, `mir_slice`, `miri_diagnostic_excerpt`, and minimal `patch`.
