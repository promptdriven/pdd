// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

//! Central offline lint rule registry encoding proof class, rollout stage,
//! default severity, documentation anchor, and warning-limit participation.
//!
//! Architectural invariant (enforced by unit tests):
//! - Heuristic rules must NEVER default to `"error"` or `RuleStage::Error`.
//! - `Preview` rules must NEVER default to `"error"` and must NOT count toward
//!   `--fail-on-warning` / `--max-warnings`.

pub const CODE_SELF_BOUND_PORT_PROMPT: &str = "self-bound-port-prompt";
pub const CODE_PORT_PROMPT_CYCLE: &str = "port-prompt-recursion-cycle";
pub const CODE_UNBACKED_WORLD_MUTATION: &str = "unbacked-world-mutation";
pub const CODE_UNBACKED_WORLD_SEED: &str = "unbacked-world-seed";
pub const CODE_UNDECLARED_HTML_SELECTOR: &str = "undeclared-html-selector";
pub const CODE_UNDECLARED_SCREEN_ACTION: &str = "undeclared-screen-action";
pub const CODE_MOCKED_PORT_OWNER_SHADOW: &str = "mocked-port-owner-shadow";
pub const CODE_MOCKED_PORT_OWNER_RETURN_SHAPE: &str = "mocked-port-return-shape";
pub const CODE_MOCKED_PORT_OWNER_MISMATCH: &str = "mocked-port-owner-mismatch";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofClass {
    /// Established scenario/document schema or structural syntax contract.
    Schema,
    /// Deterministic static contradiction proven from complete established contracts.
    ProvenContradiction,
    /// Heuristic or incomplete static inference; must never default to blocking `error`.
    Heuristic,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuleStage {
    /// Non-blocking rollout stage: default `"off"` or uncounted advisory `"warn"`.
    Preview,
    /// Graduated warning rule (counts toward `--fail-on-warning` unless explicitly advisory).
    Warn,
    /// Blocking default `error` rule backed by proven contradiction or schema contract.
    Error,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RuleSpec {
    pub code: &'static str,
    pub proof_class: ProofClass,
    pub stage: RuleStage,
    pub docs_anchor: &'static str,
    pub default_severity: &'static str,
    pub counts_toward_warning_limit: bool,
}

const REGISTRY: &[RuleSpec] = &[
    // Scenario runtime-parity rules
    RuleSpec {
        code: CODE_UNBACKED_WORLD_SEED,
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Preview,
        docs_anchor: "docs/cli-internals.md#scenario-runtime-parity-rules",
        default_severity: "off",
        counts_toward_warning_limit: false,
    },
    RuleSpec {
        code: CODE_UNBACKED_WORLD_MUTATION,
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Preview,
        docs_anchor: "docs/cli-internals.md#scenario-runtime-parity-rules",
        default_severity: "warn",
        counts_toward_warning_limit: false,
    },
    RuleSpec {
        code: CODE_SELF_BOUND_PORT_PROMPT,
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Preview,
        docs_anchor: "docs/cli-internals.md#scenario-runtime-parity-rules",
        default_severity: "warn",
        counts_toward_warning_limit: false,
    },
    RuleSpec {
        code: CODE_PORT_PROMPT_CYCLE,
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Preview,
        docs_anchor: "docs/cli-internals.md#scenario-runtime-parity-rules",
        default_severity: "warn",
        counts_toward_warning_limit: false,
    },
    RuleSpec {
        code: CODE_UNDECLARED_HTML_SELECTOR,
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Preview,
        docs_anchor: "docs/cli-internals.md#scenario-runtime-parity-rules",
        default_severity: "warn",
        counts_toward_warning_limit: false,
    },
    RuleSpec {
        code: CODE_UNDECLARED_SCREEN_ACTION,
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Preview,
        docs_anchor: "docs/cli-internals.md#scenario-runtime-parity-rules",
        default_severity: "warn",
        counts_toward_warning_limit: false,
    },
    RuleSpec {
        code: CODE_MOCKED_PORT_OWNER_SHADOW,
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Preview,
        docs_anchor: "docs/cli-internals.md#scenario-runtime-parity-rules",
        default_severity: "warn",
        counts_toward_warning_limit: false,
    },
    RuleSpec {
        code: CODE_MOCKED_PORT_OWNER_RETURN_SHAPE,
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Preview,
        docs_anchor: "docs/cli-internals.md#scenario-runtime-parity-rules",
        default_severity: "warn",
        counts_toward_warning_limit: false,
    },
    RuleSpec {
        code: CODE_MOCKED_PORT_OWNER_MISMATCH,
        proof_class: ProofClass::ProvenContradiction,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#scenario-runtime-parity-rules",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    // Advisory migration reminder
    RuleSpec {
        code: "legacy-criteria",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: false,
    },
    // Core structural scenario & hygiene rules
    RuleSpec {
        code: "invalid-document",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-check",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-pointer",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-simulation-binding",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "impossible-result-value-pointer",
        proof_class: ProofClass::ProvenContradiction,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "seed-file-missing",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "patch-null-deletes-key",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "scenario-oversized",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-json",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-criteria-scope",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "seed-cycle",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-step-ref",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "unknown-criterion",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "story-criterion-mismatch",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "scalar-input",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "dropped-negative-probes",
        proof_class: ProofClass::ProvenContradiction,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "duplicate-criterion",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-criterion",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-seed",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-step",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "missing-steps",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    // Repo hygiene, boundary, ownership, prompt, UI, config, and diff-spotlight rules
    RuleSpec {
        code: "boundary-unlinked-prompts",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "product-boundary-violation",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "product-prompt-inventory-drift",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "deprecated-source-config",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "pdd-config-invalid",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "retired-verify-key",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "contract-owner-collision",
        proof_class: ProofClass::ProvenContradiction,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "port-kind-collision",
        proof_class: ProofClass::ProvenContradiction,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "diff-gitattributes-tamper",
        proof_class: ProofClass::ProvenContradiction,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "diff-binary-entry",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "broken-prompt-header",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "duplicate-owner",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "file-not-utf8",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "source-missing",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "native-only-stale-path",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "broken-dependency-link",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "broken-relative-link",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "conflict-marker",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "contract-anchor-missing",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "prompt-card-missing",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "truncated-markdown-fence",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "unresolved-markdown-fragment",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "inverted-native-only-dependency",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "prompt-dependency-cycle",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "ui-missing-fresh-open",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "ui-dead-end-screen",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "ui-one-way-screen",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "ui-unreachable-screen",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "sparse-checkout-dependency",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "cli-version-drift",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "invalid-cli-version-constraint",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-duplicate-run",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-unknown-need",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-owns-empty",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-owns-invalid",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-empty-owns",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-invalid-owns-path",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-claims-frozen-stage0",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-dependency-cycle",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-owns-overlap",
        proof_class: ProofClass::Schema,
        stage: RuleStage::Error,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "error",
        counts_toward_warning_limit: true,
    },
    RuleSpec {
        code: "slice-overloaded",
        proof_class: ProofClass::Heuristic,
        stage: RuleStage::Warn,
        docs_anchor: "docs/cli-internals.md#lint-rules-and-screen-checks",
        default_severity: "warn",
        counts_toward_warning_limit: true,
    },
];

pub fn all_registered_rules() -> &'static [RuleSpec] {
    REGISTRY
}

pub fn lookup_rule(code: &str) -> Option<&'static RuleSpec> {
    REGISTRY.iter().find(|r| r.code == code)
}

/// Lookup a rule's registered default severity. Fails closed to `"error"` for any
/// unregistered structural refusal code so compiler/simulation refusals can never silently
/// downgrade to warnings.
pub fn rule_default_severity(code: &str) -> &'static str {
    lookup_rule(code)
        .map(|r| r.default_severity)
        .unwrap_or("error")
}

/// Returns `false` for uncounted advisory warnings (such as `legacy-criteria` and `Preview`
/// parity rules) so they never fail `pdd lint --fail-on-warning` or `--max-warnings`.
pub fn rule_counts_toward_warning_limit(code: &str) -> bool {
    lookup_rule(code).is_none_or(|r| r.counts_toward_warning_limit)
}

/// Legacy umbrella rule code for split Guard 4 rules so existing repository suppressions
/// (`lint_suppress` / `<!-- pdd-lint-disable -->` / `pdd.json`) targeting
/// `mocked-port-owner-mismatch` continue to silence the split advisory rules as well.
pub fn legacy_umbrella_code(code: &str) -> Option<&'static str> {
    match code {
        CODE_MOCKED_PORT_OWNER_SHADOW | CODE_MOCKED_PORT_OWNER_RETURN_SHAPE => {
            Some(CODE_MOCKED_PORT_OWNER_MISMATCH)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::path::PathBuf;

    fn slugify_heading(title: &str) -> String {
        let mut out = String::new();
        for ch in title.trim().chars() {
            if ch.is_ascii_alphanumeric() {
                out.push(ch.to_ascii_lowercase());
            } else if ch == ' ' || ch == '-' {
                out.push('-');
            }
        }
        out
    }

    #[test]
    fn heuristic_rules_never_default_to_error_and_preview_rules_are_uncounted() {
        let mut seen = HashSet::new();
        for rule in all_registered_rules() {
            assert!(
                !rule.code.is_empty(),
                "registered rule code must be non-empty"
            );
            assert!(
                seen.insert(rule.code),
                "duplicate rule code in registry: {}",
                rule.code
            );
            assert!(
                matches!(rule.default_severity, "off" | "warn" | "error"),
                "invalid default_severity {:?} for {}",
                rule.default_severity,
                rule.code
            );
            if rule.proof_class == ProofClass::Heuristic {
                assert_ne!(
                    rule.default_severity, "error",
                    "heuristic rule `{}` MUST NOT default to error",
                    rule.code
                );
                assert_ne!(
                    rule.stage,
                    RuleStage::Error,
                    "heuristic rule `{}` MUST NOT be in Error stage",
                    rule.code
                );
            }
            if rule.stage == RuleStage::Preview {
                assert_ne!(
                    rule.default_severity, "error",
                    "preview rule `{}` MUST NOT default to error",
                    rule.code
                );
                assert!(
                    !rule.counts_toward_warning_limit,
                    "preview rule `{}` MUST NOT count toward --fail-on-warning / --max-warnings",
                    rule.code
                );
            }
        }
    }

    #[test]
    fn all_registered_rules_point_to_existing_docs_anchors() {
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf();
        for rule in all_registered_rules() {
            let (rel_file, anchor) = rule
                .docs_anchor
                .split_once('#')
                .unwrap_or_else(|| panic!("rule {} missing #anchor in docs_anchor", rule.code));
            let text = std::fs::read_to_string(repo_root.join(rel_file)).unwrap_or_else(|e| {
                panic!("rule {} docs file {rel_file} unreadable: {e}", rule.code)
            });
            let has_heading = text.lines().any(|line| {
                let trimmed = line.trim();
                trimmed.starts_with('#')
                    && slugify_heading(trimmed.trim_start_matches('#')) == anchor
            });
            assert!(
                has_heading,
                "rule {} docs_anchor `{}` heading not found in {rel_file}",
                rule.code, rule.docs_anchor
            );
        }
    }

    #[test]
    fn every_parity_rule_code_is_registered_and_uses_registry_severity() {
        let parity_codes = [
            CODE_SELF_BOUND_PORT_PROMPT,
            CODE_PORT_PROMPT_CYCLE,
            CODE_UNBACKED_WORLD_MUTATION,
            CODE_UNBACKED_WORLD_SEED,
            CODE_UNDECLARED_HTML_SELECTOR,
            CODE_UNDECLARED_SCREEN_ACTION,
            CODE_MOCKED_PORT_OWNER_SHADOW,
            CODE_MOCKED_PORT_OWNER_RETURN_SHAPE,
            CODE_MOCKED_PORT_OWNER_MISMATCH,
            "scenario-oversized",
        ];
        for code in parity_codes {
            assert!(
                lookup_rule(code).is_some(),
                "parity/scenario rule `{code}` MUST be registered in RULES"
            );
        }

        // Static source-level guardrail: verify no CODE_* constant in scenario_parity.rs
        // or scenario_takes_parity.rs is unregistered, and no finding in those modules
        // hardcodes `"error"` bypassing `rule_default_severity(...)`.
        let lint_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/rules");
        let raw_finding_re = regex::Regex::new(
            r#"(?s)RawFinding::(?:new|with_fix)\s*\((.*?)\)\s*(?:\.with_rerun|;|\))"#,
        )
        .expect("re");
        for rel in [
            "registry.rs",
            "scenario_parity/mod.rs",
            "scenario_parity/html_controls.rs",
            "scenario_parity/takes.rs",
            "scenario_compile_lint.rs",
        ] {
            let src = std::fs::read_to_string(lint_dir.join(rel))
                .unwrap_or_else(|e| panic!("failed reading {rel}: {e}"));
            let prod_src = src.split("#[cfg(test)]").next().unwrap_or(&src);
            for line in prod_src.lines() {
                let trimmed = line.trim();
                if trimmed.contains("const CODE_") {
                    if let Some((_, rhs)) = trimmed.split_once('=') {
                        let code = rhs.trim().trim_end_matches(';').trim_matches('"');
                        assert!(
                            lookup_rule(code).is_some(),
                            "declared constant `{code}` in {rel} is missing from RULES registry"
                        );
                    }
                }
            }
            for cap in raw_finding_re.captures_iter(prod_src) {
                let call_body = &cap[1];
                assert!(
                    call_body.contains("rule_default_severity("),
                    "RawFinding emission in {rel} bypasses Rule Registry `rule_default_severity(...)`:\n{call_body}"
                );
                assert!(
                    !call_body.contains("\"error\",") && !call_body.contains("\"warn\","),
                    "hardcoded literal severity in {rel} bypasses Rule Registry:\n{call_body}"
                );
            }
        }

        // Verify every `ScenarioRefusal::new("<code>", ...)` and `Err(("<code>", ...))` in
        // `crates/pdd-core/src/scenario/` is registered in `REGISTRY`.
        let core_scen_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("pdd-core/src/scenario");
        // Verify every literal finding code constructed via `RawFinding::new` / `RawFinding::with_fix`
        // across ALL files in `crates/pdd-lint/src/rules/` is registered in `REGISTRY`.
        let raw_lit_re = regex::Regex::new(
            r#"(?s)RawFinding::(?:new|with_fix)\s*\(\s*[^,]+,\s*[^,]+,\s*[^,]+,\s*"([a-z][a-z0-9-]+)""#,
        )
        .expect("raw_lit_re");
        let mut rules_stack = vec![PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/rules")];
        while let Some(dir) = rules_stack.pop() {
            for entry in std::fs::read_dir(dir).expect("read_dir") {
                let path = entry.expect("entry").path();
                if path.is_dir() {
                    rules_stack.push(path);
                } else if path.extension().is_some_and(|e| e == "rs") {
                    let src = std::fs::read_to_string(&path).expect("read");
                    let prod = src.split("#[cfg(test)]").next().unwrap_or(&src);
                    for cap in raw_lit_re.captures_iter(prod) {
                        let code = &cap[1];
                        assert!(
                            lookup_rule(code).is_some(),
                            "pdd-lint rule `{code}` in {} MUST be registered in REGISTRY",
                            path.display()
                        );
                    }
                }
            }
        }

        let refusal_re = regex::Regex::new(
            r#"(?s)(?:ScenarioRefusal::new\s*\(|Err\s*\(\s*\()\s*"([a-z][a-z0-9-]+)""#,
        )
        .expect("re");
        let mut stack = vec![core_scen_dir];
        while let Some(dir) = stack.pop() {
            for entry in std::fs::read_dir(dir).expect("read_dir") {
                let path = entry.expect("entry").path();
                if path.is_dir() {
                    stack.push(path);
                } else if path.extension().is_some_and(|e| e == "rs") {
                    let src = std::fs::read_to_string(&path).expect("read");
                    let prod = src.split("#[cfg(test)]").next().unwrap_or(&src);
                    for cap in refusal_re.captures_iter(prod) {
                        let code = &cap[1];
                        assert!(
                            lookup_rule(code).is_some(),
                            "pdd-core scenario refusal `{code}` in {} MUST be registered in RULES",
                            path.display()
                        );
                    }
                }
            }
        }
        assert_eq!(rule_default_severity("scalar-input"), "error");
        assert_eq!(
            rule_default_severity("unregistered-future-refusal"),
            "error"
        );
    }
}
