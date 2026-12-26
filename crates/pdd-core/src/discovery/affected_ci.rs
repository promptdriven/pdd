// Prompt: prompts/cli/test-selection.prompt.md

use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

pub const FALLBACK_SHARED_CONFIG_OR_UNOWNED_CODE: &str = "shared-config-or-unowned-code";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum AffectedCiMode {
    #[serde(rename = "prompt-only")]
    PromptOnly,
    #[serde(rename = "code-affected")]
    CodeAffected,
    #[serde(rename = "code-full")]
    CodeFull,
}

impl AffectedCiMode {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::PromptOnly => "prompt-only",
            Self::CodeAffected => "code-affected",
            Self::CodeFull => "code-full",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AffectedCiScopePlan {
    pub mode: AffectedCiMode,
    pub run_prompt_space: bool,
    pub run_code_space: bool,
    pub selected_code_scenarios: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fallback_reason: Option<String>,
}

fn normalize_path(raw: &str) -> &str {
    raw.trim().strip_prefix("./").unwrap_or_else(|| raw.trim())
}

pub fn is_shared_config_manifest(raw: &str) -> bool {
    let path = normalize_path(raw);
    matches!(
        path,
        "package.json"
            | "package-lock.json"
            | "Cargo.toml"
            | "Cargo.lock"
            | "pdd.json"
            | "pdd-workspace.json"
            | "pdd-source.json"
            | "pyproject.toml"
            | "go.mod"
            | "go.sum"
    ) || path.starts_with(".github/workflows/")
}

pub fn is_non_code_pdd_or_doc_path(raw: &str) -> bool {
    let path = normalize_path(raw);
    if path.is_empty() || is_shared_config_manifest(path) {
        return false;
    }
    matches!(path, "AGENTS.md" | "CLAUDE.md" | "README.md")
        || path.starts_with("prompts/")
        || path.starts_with("contracts/")
        || path.starts_with("user_stories/")
        || path.starts_with("tests/")
        || path.starts_with("test/runtime/")
        || path.starts_with("product/")
        || path.starts_with("docs/")
        || path.starts_with(".pdd/cards/")
        || path.starts_with("skills/")
}

/// Plans Prompt-Space vs Code-Space `--affected` CI execution from `changed_files`,
/// the file-to-prompt ownership map `code_owners`, and `stories_by_prompt`.
///
/// Empty `changed_files` fails closed to `AffectedCiMode::CodeFull` (never `PromptOnly`).
pub fn plan_affected_ci_scope(
    changed_files: &[String],
    code_owners: &BTreeMap<String, String>,
    stories_by_prompt: &BTreeMap<String, Vec<String>>,
) -> AffectedCiScopePlan {
    if changed_files.is_empty() {
        return AffectedCiScopePlan {
            mode: AffectedCiMode::CodeFull,
            run_prompt_space: true,
            run_code_space: true,
            selected_code_scenarios: Vec::new(),
            fallback_reason: Some(FALLBACK_SHARED_CONFIG_OR_UNOWNED_CODE.to_string()),
        };
    }

    let normalized: Vec<&str> = changed_files.iter().map(|p| normalize_path(p)).collect();

    // Rule 1: non-empty diff containing strictly non-code PDD/doc paths skips Code Space.
    if normalized.iter().all(|p| is_non_code_pdd_or_doc_path(p)) {
        return AffectedCiScopePlan {
            mode: AffectedCiMode::PromptOnly,
            run_prompt_space: true,
            run_code_space: false,
            selected_code_scenarios: Vec::new(),
            fallback_reason: None,
        };
    }

    // Rule 2 & 3: inspect changed implementation code paths and shared manifests.
    let mut owning_prompts: BTreeSet<&str> = BTreeSet::new();
    for path in &normalized {
        if is_shared_config_manifest(path) {
            return AffectedCiScopePlan {
                mode: AffectedCiMode::CodeFull,
                run_prompt_space: true,
                run_code_space: true,
                selected_code_scenarios: Vec::new(),
                fallback_reason: Some(FALLBACK_SHARED_CONFIG_OR_UNOWNED_CODE.to_string()),
            };
        }
        if is_non_code_pdd_or_doc_path(path) {
            continue;
        }
        let owner = code_owners
            .get(*path)
            .map(String::as_str)
            .map(normalize_path)
            .filter(|o| !o.is_empty() && o.ends_with(".prompt.md"));
        match owner {
            Some(prompt_path) => {
                owning_prompts.insert(prompt_path);
            }
            None => {
                return AffectedCiScopePlan {
                    mode: AffectedCiMode::CodeFull,
                    run_prompt_space: true,
                    run_code_space: true,
                    selected_code_scenarios: Vec::new(),
                    fallback_reason: Some(FALLBACK_SHARED_CONFIG_OR_UNOWNED_CODE.to_string()),
                };
            }
        }
    }

    let mut selected_code_scenarios: BTreeSet<String> = BTreeSet::new();
    for prompt in owning_prompts {
        if let Some(scenarios) = stories_by_prompt.get(prompt) {
            for scenario in scenarios {
                selected_code_scenarios.insert(scenario.clone());
            }
        }
    }

    AffectedCiScopePlan {
        mode: AffectedCiMode::CodeAffected,
        run_prompt_space: true,
        run_code_space: true,
        selected_code_scenarios: selected_code_scenarios.into_iter().collect(),
        fallback_reason: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_owners() -> BTreeMap<String, String> {
        BTreeMap::from([
            (
                "src/orders.ts".to_string(),
                "prompts/orders.prompt.md".to_string(),
            ),
            (
                "src/billing.ts".to_string(),
                "prompts/billing.prompt.md".to_string(),
            ),
        ])
    }

    fn sample_stories() -> BTreeMap<String, Vec<String>> {
        BTreeMap::from([
            (
                "prompts/orders.prompt.md".to_string(),
                vec!["tests/orders.json".to_string()],
            ),
            (
                "prompts/billing.prompt.md".to_string(),
                vec!["tests/billing.json".to_string()],
            ),
        ])
    }

    #[test]
    fn prompt_only_diff_skips_code_space() {
        let changed = vec![
            "prompts/orders.prompt.md".to_string(),
            "user_stories/orders.md".to_string(),
            "tests/orders.json".to_string(),
            "contracts/orders.md".to_string(),
            "docs/workflows.md".to_string(),
            ".pdd/cards/orders.prompt.svg".to_string(),
            "skills/pdd/references/stories.md".to_string(),
            "AGENTS.md".to_string(),
            "CLAUDE.md".to_string(),
            "README.md".to_string(),
        ];
        let plan = plan_affected_ci_scope(&changed, &sample_owners(), &sample_stories());
        assert_eq!(plan.mode, AffectedCiMode::PromptOnly);
        assert!(plan.run_prompt_space);
        assert!(!plan.run_code_space);
        assert!(plan.selected_code_scenarios.is_empty());
        assert_eq!(plan.fallback_reason, None);
    }

    #[test]
    fn empty_changed_files_fails_closed_to_code_full() {
        let plan = plan_affected_ci_scope(&[], &sample_owners(), &sample_stories());
        assert_eq!(plan.mode, AffectedCiMode::CodeFull);
        assert!(plan.run_prompt_space);
        assert!(plan.run_code_space);
        assert!(plan.selected_code_scenarios.is_empty());
        assert_eq!(
            plan.fallback_reason.as_deref(),
            Some(FALLBACK_SHARED_CONFIG_OR_UNOWNED_CODE)
        );
    }

    #[test]
    fn code_diff_scopes_strictly_to_changed_code_modules() {
        let changed = vec![
            "src/billing.ts".to_string(),
            "prompts/orders.prompt.md".to_string(),
        ];
        let plan = plan_affected_ci_scope(&changed, &sample_owners(), &sample_stories());
        assert_eq!(plan.mode, AffectedCiMode::CodeAffected);
        assert!(plan.run_prompt_space);
        assert!(plan.run_code_space);
        assert_eq!(
            plan.selected_code_scenarios,
            vec!["tests/billing.json".to_string()]
        );
        assert_eq!(plan.fallback_reason, None);
    }

    #[test]
    fn shared_config_and_unowned_code_fallback_to_code_full() {
        for path in [
            "pdd.json",
            "pdd-source.json",
            "Cargo.toml",
            "package.json",
            "pyproject.toml",
            ".github/workflows/ci.yml",
            "src/legacy-helper.ts",
        ] {
            let plan =
                plan_affected_ci_scope(&[path.to_string()], &sample_owners(), &sample_stories());
            assert_eq!(plan.mode, AffectedCiMode::CodeFull, "path={path}");
            assert!(plan.run_code_space, "path={path}");
            assert_eq!(
                plan.fallback_reason.as_deref(),
                Some(FALLBACK_SHARED_CONFIG_OR_UNOWNED_CODE),
                "path={path}"
            );
        }
    }
}
