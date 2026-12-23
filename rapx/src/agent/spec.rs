//! Declarative safety specification loader for `cargo rapx agent`.
//!
//! Decouples the compiler MIR/HIR analysis engine from the 7-family / 19-rule
//! Miri-detectable UB operation taxonomy (`C1.1`..`C7.2`), each rule's native
//! structured `atomic_predicates`, Rust Reference Non-UB exclusion rules
//! (`E1`..`E6`), and canonical `# Safety` slot templates.
//!
//! Ships with a built-in default spec (`assets/agent-safety-spec.json`) and
//! supports runtime extension/override via `--spec <path.json>`.

use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fs, path::Path};

const DEFAULT_SPEC_JSON: &str = include_str!("assets/agent-safety-spec.json");

#[derive(Debug, Clone, Deserialize)]
pub struct AgentSafetySpec {
    #[serde(default = "default_version")]
    pub version: u32,
    #[serde(default)]
    pub slot_catalog: Vec<SlotSpec>,
    #[serde(default)]
    pub hazard_to_slots: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub callee_fallback_rules: Vec<CalleeFallbackRule>,
    #[serde(default)]
    pub ub_operation_rules: Vec<UbOperationRuleSpec>,
    #[serde(default)]
    pub non_ub_exclusions: Vec<NonUbExclusionSpec>,
}

fn default_version() -> u32 {
    3
}

#[derive(Debug, Clone, Deserialize)]
pub struct SlotSpec {
    pub slot_id: String,
    pub tier: u8,
    pub default_category: String,
    pub requirement_template: String,
    /// Policy evaluated by the generic attribution engine:
    /// `ptr_non_null`, `ptr_general`, `always_caller`, `verify_with_miri`.
    pub attribution_policy: String,
}

#[derive(Debug, Clone, Deserialize)]
pub struct CalleeFallbackRule {
    pub category: String,
    pub evidence: String,
    #[serde(default)]
    pub intrinsic_exact: Vec<String>,
    #[serde(default)]
    pub intrinsic_prefixes: Vec<String>,
    #[serde(default)]
    pub intrinsic_contains: Vec<String>,
    #[serde(default)]
    pub path_contains: Vec<String>,
    #[serde(default)]
    pub path_suffixes: Vec<String>,
    #[serde(default)]
    pub require_path_contains_any_for_suffix: Vec<String>,
    #[serde(default)]
    pub exclude_path_contains: Vec<String>,
    #[serde(default)]
    pub exclude_intrinsic_contains: Vec<String>,
}

impl CalleeFallbackRule {
    pub fn matches(&self, lower_public_path: &str, intrinsic_name: Option<&str>) -> bool {
        if let Some(intr) = intrinsic_name {
            if self
                .exclude_intrinsic_contains
                .iter()
                .any(|ex| intr.contains(ex))
            {
                return false;
            }
        }
        if self
            .exclude_path_contains
            .iter()
            .any(|ex| lower_public_path.contains(ex))
        {
            return false;
        }
        if let Some(intr) = intrinsic_name {
            if self.intrinsic_exact.iter().any(|e| e == intr)
                || self.intrinsic_prefixes.iter().any(|p| intr.starts_with(p))
                || self.intrinsic_contains.iter().any(|c| intr.contains(c))
            {
                return true;
            }
        }
        if self
            .path_contains
            .iter()
            .any(|pat| lower_public_path.contains(pat))
        {
            return true;
        }
        if self
            .path_suffixes
            .iter()
            .any(|suf| lower_public_path.ends_with(suf))
        {
            if self.require_path_contains_any_for_suffix.is_empty()
                || intrinsic_name.is_some()
                || self
                    .require_path_contains_any_for_suffix
                    .iter()
                    .any(|req| lower_public_path.contains(req))
            {
                return true;
            }
        }
        false
    }
}

/// Native atomic precondition sub-item owned directly by a fine-grained UB
/// operation rule, designed for per-predicate `Discharged` vs `Residual`
/// tracking in Stage II forward analysis.
#[derive(Debug, Clone, Deserialize, Serialize, PartialEq, Eq)]
pub struct AtomicPredicate {
    pub id: String,
    pub desc: String,
    #[serde(default)]
    pub slot_id: Option<String>,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct UbOperationRuleSpec {
    pub rule_id: String,
    pub family: String,
    pub hazard_category: String,
    pub reference_clauses: Vec<String>,
    pub atomic_predicates: Vec<AtomicPredicate>,
    pub match_pattern: String,
    pub requires: Vec<String>,
    #[serde(default)]
    pub exemptions: Vec<String>,
    #[serde(default)]
    pub transition: Vec<String>,
    #[serde(default)]
    pub modifies: Vec<String>,
    pub exits: RuleExitsSpec,
    #[serde(default)]
    pub default_slots: Vec<String>,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct RuleExitsSpec {
    pub normal: String,
    pub unwind: String,
    #[serde(default)]
    pub can_unwind_by_default: bool,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct NonUbExclusionSpec {
    pub exclusion_id: String,
    pub title: String,
    pub reference_clauses: Vec<String>,
    pub rationale: String,
}

impl AgentSafetySpec {
    /// Load the embedded default specification.
    pub fn builtin() -> Self {
        serde_json::from_str(DEFAULT_SPEC_JSON)
            .expect("built-in assets/agent-safety-spec.json must be valid JSON")
    }

    /// Load the built-in specification and optionally merge a user-supplied JSON overlay.
    pub fn load(override_path: Option<&Path>) -> Result<Self, String> {
        let mut spec = Self::builtin();
        if let Some(path) = override_path {
            let raw = fs::read_to_string(path)
                .map_err(|e| format!("failed to read spec `{}`: {e}", path.display()))?;
            let overlay: AgentSafetySpec = serde_json::from_str(&raw)
                .map_err(|e| format!("failed to parse spec `{}`: {e}", path.display()))?;
            spec.merge(overlay);
        }
        Ok(spec)
    }

    /// Merge an overlay spec: matching `slot_id` / `rule_id` / `exclusion_id` / map keys
    /// override built-in entries, new entries are appended.
    pub fn merge(&mut self, overlay: AgentSafetySpec) {
        for slot in overlay.slot_catalog {
            if let Some(existing) = self
                .slot_catalog
                .iter_mut()
                .find(|s| s.slot_id == slot.slot_id)
            {
                *existing = slot;
            } else {
                self.slot_catalog.push(slot);
            }
        }
        self.slot_catalog
            .sort_by_key(|s| (s.tier, s.slot_id.clone()));
        for (cat, slots) in overlay.hazard_to_slots {
            self.hazard_to_slots.insert(cat, slots);
        }
        self.callee_fallback_rules
            .extend(overlay.callee_fallback_rules);

        for rule in overlay.ub_operation_rules {
            if let Some(existing) = self
                .ub_operation_rules
                .iter_mut()
                .find(|r| r.rule_id == rule.rule_id)
            {
                *existing = rule;
            } else {
                self.ub_operation_rules.push(rule);
            }
        }
        for excl in overlay.non_ub_exclusions {
            if let Some(existing) = self
                .non_ub_exclusions
                .iter_mut()
                .find(|e| e.exclusion_id == excl.exclusion_id)
            {
                *existing = excl;
            } else {
                self.non_ub_exclusions.push(excl);
            }
        }
    }

    /// Look up a slot definition by `slot_id`.
    pub fn slot(&self, slot_id: &str) -> Option<&SlotSpec> {
        self.slot_catalog.iter().find(|s| s.slot_id == slot_id)
    }

    /// Look up a Stage I UB operation rule by `rule_id`.
    pub fn ub_rule(&self, rule_id: &str) -> Option<&UbOperationRuleSpec> {
        self.ub_operation_rules
            .iter()
            .find(|r| r.rule_id == rule_id)
    }

    /// Look up a Rust Reference Non-UB exclusion entry by `exclusion_id`.
    pub fn non_ub_exclusion(&self, exclusion_id: &str) -> Option<&NonUbExclusionSpec> {
        self.non_ub_exclusions
            .iter()
            .find(|e| e.exclusion_id == exclusion_id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn builtin_spec_loads_and_all_referenced_slots_exist() {
        let spec = AgentSafetySpec::builtin();
        assert_eq!(spec.version, 3);
        assert!(!spec.slot_catalog.is_empty());
        assert!(!spec.hazard_to_slots.is_empty());
        assert_eq!(spec.ub_operation_rules.len(), 19);
        assert_eq!(spec.non_ub_exclusions.len(), 6);

        let known: HashSet<&str> = spec
            .slot_catalog
            .iter()
            .map(|s| s.slot_id.as_str())
            .collect();

        for (cat, slots) in &spec.hazard_to_slots {
            for sid in slots {
                assert!(
                    known.contains(sid.as_str()),
                    "hazard_to_slots[{cat}] references unknown slot `{sid}`"
                );
            }
        }
        for rule in &spec.ub_operation_rules {
            assert!(
                !rule.reference_clauses.is_empty(),
                "ub_operation_rules[{}] missing reference_clauses",
                rule.rule_id
            );
            assert!(
                !rule.atomic_predicates.is_empty(),
                "ub_operation_rules[{}] missing atomic_predicates",
                rule.rule_id
            );
            assert!(
                !rule.requires.is_empty(),
                "ub_operation_rules[{}] missing requires",
                rule.rule_id
            );
            for pred in &rule.atomic_predicates {
                if let Some(sid) = &pred.slot_id {
                    assert!(
                        known.contains(sid.as_str()),
                        "ub_operation_rules[{}].atomic_predicates[{}] references unknown slot `{sid}`",
                        rule.rule_id,
                        pred.id
                    );
                }
            }
            for sid in &rule.default_slots {
                assert!(
                    known.contains(sid.as_str()),
                    "ub_operation_rules[{}] references unknown slot `{sid}`",
                    rule.rule_id
                );
            }
        }

        for expected in [
            "C1.1_RawLoad",
            "C1.2_RawStore",
            "C1.3_UnalignedLoadStore",
            "C1.4_PtrToSharedRef",
            "C1.5_PtrToCellRef",
            "C1.6_PtrToMutRef",
            "C2.1_InBoundsOffset",
            "C2.2_PtrDiff",
            "C2.3_WidePtrMeta",
            "C3.1_TransmuteAndValidity",
            "C3.2_UnionFieldRead",
            "C3.3_ConstProvenance",
            "C4.1_DropInPlace",
            "C4.2_AllocLifecycle",
            "C5.1_StaticMutAccess",
            "C6.1_UncheckedIntrinsic",
            "C6.2_TargetFeatureAndFnPtrAbi",
            "C7.1_TypeSafetyInvariant",
            "C7.2_UnsafeTraitContract",
        ] {
            assert!(
                spec.ub_rule(expected).is_some(),
                "missing Miri-scope UB operation rule `{expected}`"
            );
        }

        // Verify non-Miri FFI/asm/extern-static rules were removed
        assert!(spec.ub_rule("C5.1_StaticMutAndExtern").is_none());
        assert!(spec.ub_rule("C6.2_TargetFeatureAndFfiAsm").is_none());

        for expected_excl in [
            "E1_MemoryLeakOrSkipDrop",
            "E2_DeadlockOrRaceFreeStall",
            "E3_CheckedOrWrappingOverflow",
            "E4_ExplicitPanicOrAbort",
            "E5_SafeLogicError",
            "E6_PointerAddrInteger",
        ] {
            assert!(
                spec.non_ub_exclusion(expected_excl).is_some(),
                "missing non-UB exclusion `{expected_excl}`"
            );
        }
    }

    #[test]
    fn native_atomic_predicates_distinguish_cell_ref_and_unaligned_exemptions() {
        let spec = AgentSafetySpec::builtin();
        let shared_ref = spec.ub_rule("C1.4_PtrToSharedRef").unwrap();
        let cell_ref = spec.ub_rule("C1.5_PtrToCellRef").unwrap();
        let unaligned = spec.ub_rule("C1.3_UnalignedLoadStore").unwrap();

        assert!(
            shared_ref
                .atomic_predicates
                .iter()
                .any(|p| p.id == "mem_initialized")
        );
        assert!(
            !cell_ref
                .atomic_predicates
                .iter()
                .any(|p| p.id == "mem_initialized")
        );
        assert!(
            !unaligned
                .atomic_predicates
                .iter()
                .any(|p| p.id == "ptr_aligned")
        );
    }

    #[test]
    fn fallback_exclusions_separate_unaligned_and_wrapping_ops() {
        let spec = AgentSafetySpec::builtin();
        let matched_unaligned: Vec<&str> = spec
            .callee_fallback_rules
            .iter()
            .filter(|r| r.matches("core::ptr::read_unaligned", None))
            .map(|r| r.category.as_str())
            .collect();
        assert_eq!(matched_unaligned, vec!["raw_ptr_unaligned_read"]);

        let matched_wrapping: Vec<&str> = spec
            .callee_fallback_rules
            .iter()
            .filter(|r| r.matches("core::ptr::const_ptr::wrapping_add", None))
            .map(|r| r.category.as_str())
            .collect();
        assert!(
            matched_wrapping.is_empty(),
            "wrapping_add should not match raw_ptr_arith: {matched_wrapping:?}"
        );
    }

    #[test]
    fn overlay_merge_adds_custom_ub_rule_and_slot_without_recompiling() {
        let mut spec = AgentSafetySpec::builtin();
        let overlay_json = r#"{
            "slot_catalog": [
                {
                    "slot_id": "lock.order_hierarchy",
                    "tier": 6,
                    "default_category": "custom_lock",
                    "requirement_template": "Locks must be acquired in global lock-order rank.",
                    "attribution_policy": "always_caller"
                }
            ],
            "ub_operation_rules": [
                {
                    "rule_id": "C9.1_CustomRule",
                    "family": "F9_Custom",
                    "hazard_category": "custom_lock",
                    "reference_clauses": ["[custom]"],
                    "atomic_predicates": [
                        {
                            "id": "lock_order_held",
                            "desc": "Global lock order must hold.",
                            "slot_id": "lock.order_hierarchy"
                        }
                    ],
                    "match_pattern": "custom_lock_fn",
                    "requires": ["Global lock order holds"],
                    "exits": {
                        "normal": "Acquires lock.",
                        "unwind": "Does not unwind."
                    },
                    "default_slots": ["lock.order_hierarchy"]
                }
            ]
        }"#;
        let overlay: AgentSafetySpec = serde_json::from_str(overlay_json).unwrap();
        spec.merge(overlay);
        assert!(spec.slot("lock.order_hierarchy").is_some());
        assert!(spec.ub_rule("C9.1_CustomRule").is_some());
    }
}
