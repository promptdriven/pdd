// Prompt: prompts/cli/live-local-integrity.prompt.md

//! Offline proof hash verification and weak-Story mutation checking.
//!
//! Zero network, AI, or sandbox calls for hash verification: compares `engine`,
//! `fixtures`, `os`, `prompt`, and `story` (plus recorded `selection` and
//! `sandbox_policy`) digests completely offline. Mutation checks evaluate
//! whether removing each behavioral prompt rule breaks its owning Story/check.

use super::common::{current_os_version_key, sha256_hex, SANDBOX_POLICY_VERSION};
use super::schema::{ProofClause, ProofLevel};
use pdd_infra::cli_version::current_cli_version;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Offline proof digest manifest bound to a local proof receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofHashManifest {
    pub prompt: String,
    pub story: String,
    pub fixtures: String,
    pub engine: String,
    pub os: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub selection: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sandbox_policy: Option<String>,
}

/// Offline verification verdict returned by `verify_proof_hashes`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofHashVerification {
    pub state: String,
    pub stale_fields: Vec<String>,
    pub affected_clauses: Vec<String>,
    pub coverage: BTreeMap<String, String>,
    pub exit_code: i32,
}

/// Outcome of running the owning Story/check after removing one rule from its prompt.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MutantStoryResult {
    Failed,
    Passed,
    NotProved,
}

/// Observed outcome for a single mutated prompt rule.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationRuleOutcome {
    pub id: String,
    pub rule: String,
    pub mutant_story_result: MutantStoryResult,
}

/// Aggregated verdict from `check_story_mutation`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationCheckResult {
    pub status: String,
    pub outcome: String,
    pub exit_code: i32,
    pub killed_rules: Vec<String>,
    pub surviving_rules: Vec<String>,
    pub unevaluated_rules: Vec<String>,
    pub diagnostic: String,
}

/// Compare recorded vs current `ProofHashManifest` completely offline.
pub fn verify_proof_hashes(
    recorded: Option<&ProofHashManifest>,
    current: &ProofHashManifest,
    clauses: &BTreeMap<String, ProofClause>,
) -> ProofHashVerification {
    let live_clauses: Vec<String> = clauses
        .iter()
        .filter(|(_, c)| c.level() == ProofLevel::LiveLocal)
        .map(|(id, _)| id.clone())
        .collect();

    let Some(rec) = recorded else {
        let coverage = live_clauses
            .iter()
            .map(|id| (id.clone(), "Not proved".to_string()))
            .collect();
        return ProofHashVerification {
            state: "missing".to_string(),
            stale_fields: Vec::new(),
            affected_clauses: live_clauses,
            coverage,
            exit_code: 3,
        };
    };

    let mut stale_set = BTreeSet::new();
    let required: [(&str, &str, &str); 5] = [
        ("engine", &rec.engine, &current.engine),
        ("fixtures", &rec.fixtures, &current.fixtures),
        ("os", &rec.os, &current.os),
        ("prompt", &rec.prompt, &current.prompt),
        ("story", &rec.story, &current.story),
    ];
    for (name, r_val, c_val) in required {
        if r_val.trim().is_empty() || c_val.trim().is_empty() || r_val != c_val {
            stale_set.insert(name.to_string());
        }
    }
    if let Some(ref r_sel) = rec.selection {
        if current.selection.as_deref() != Some(r_sel.as_str()) {
            stale_set.insert("selection".to_string());
        }
    }
    if let Some(ref r_pol) = rec.sandbox_policy {
        if current.sandbox_policy.as_deref() != Some(r_pol.as_str()) {
            stale_set.insert("sandbox_policy".to_string());
        }
    }

    let stale_fields: Vec<String> = stale_set.into_iter().collect();
    if !stale_fields.is_empty() {
        let coverage = live_clauses
            .iter()
            .map(|id| (id.clone(), "Not proved".to_string()))
            .collect();
        return ProofHashVerification {
            state: "stale".to_string(),
            stale_fields,
            affected_clauses: live_clauses,
            coverage,
            exit_code: 3,
        };
    }

    let coverage = live_clauses
        .iter()
        .map(|id| (id.clone(), "Live-local".to_string()))
        .collect();
    ProofHashVerification {
        state: "current".to_string(),
        stale_fields: Vec::new(),
        affected_clauses: Vec::new(),
        coverage,
        exit_code: 0,
    }
}

/// Evaluate mutated prompt rule outcomes and return strict verdict precedence:
/// `weak` (exit 1) > `not_proved` (exit 3) > `strong` (exit 0).
pub fn check_story_mutation(
    _prompt_path: &str,
    story_path: &str,
    rules: &[MutationRuleOutcome],
) -> Result<MutationCheckResult, String> {
    if rules.is_empty() {
        return Err("empty_rules".to_string());
    }
    let mut killed_rules = Vec::new();
    let mut surviving_rules = Vec::new();
    let mut unevaluated_rules = Vec::new();
    for r in rules {
        match r.mutant_story_result {
            MutantStoryResult::Failed => killed_rules.push(r.id.clone()),
            MutantStoryResult::Passed => surviving_rules.push(r.id.clone()),
            MutantStoryResult::NotProved => unevaluated_rules.push(r.id.clone()),
        }
    }

    if !surviving_rules.is_empty() {
        let joined = surviving_rules.join(", ");
        return Ok(MutationCheckResult {
            status: "weak".to_string(),
            outcome: "Failed".to_string(),
            exit_code: 1,
            killed_rules,
            surviving_rules,
            unevaluated_rules,
            diagnostic: format!("Weak Story: removing rule(s) {joined} still passed {story_path}."),
        });
    }

    if !unevaluated_rules.is_empty() {
        let joined = unevaluated_rules.join(", ");
        return Ok(MutationCheckResult {
            status: "not_proved".to_string(),
            outcome: "Not proved".to_string(),
            exit_code: 3,
            killed_rules,
            surviving_rules,
            unevaluated_rules,
            diagnostic: format!("Mutation check incomplete: {joined} not proved."),
        });
    }

    let n = rules.len();
    Ok(MutationCheckResult {
        status: "strong".to_string(),
        outcome: "Proved".to_string(),
        exit_code: 0,
        killed_rules,
        surviving_rules,
        unevaluated_rules,
        diagnostic: format!("Mutation check passed: {n}/{n} prompt rules killed by {story_path}."),
    })
}

/// Extract concrete behavioral bullet rules `(rule_id, line_text, 0_based_line_index)`
/// from a prompt markdown document for disposable mutation testing.
pub fn extract_prompt_rules(prompt_markdown: &str) -> Vec<(String, String, usize)> {
    let mut out = Vec::new();
    let mut in_fence = false;
    let mut in_details = false;
    let mut seq = 0usize;
    for (idx, line) in prompt_markdown.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            in_fence = !in_fence;
            continue;
        }
        if trimmed.starts_with("<details") {
            in_details = true;
            continue;
        }
        if trimmed.starts_with("</details") {
            in_details = false;
            continue;
        }
        if in_fence || in_details {
            continue;
        }
        if let Some(body) = trimmed
            .strip_prefix("- ")
            .or_else(|| trimmed.strip_prefix("* "))
        {
            let text = body.trim();
            if text.len() >= 12 {
                seq += 1;
                out.push((format!("rule-{seq}"), text.to_string(), idx));
            }
        }
    }
    out
}

/// Compute offline SHA-256 `ProofHashManifest` for a repository checkout.
pub fn compute_repo_proof_hashes(repo_root: &Path) -> ProofHashManifest {
    let prompt_hash = hash_matching_files(repo_root, &["prompts"], ".prompt.md");
    let story_hash = hash_matching_files(repo_root, &["user_stories", "stories"], ".md");
    let fixtures_hash = hash_matching_files(repo_root, &["tests", "test"], ".json");
    let engine_hash = sha256_hex(format!("pdd-{}", current_cli_version()).as_bytes());
    let os_hash = sha256_hex(current_os_version_key().as_bytes());
    ProofHashManifest {
        prompt: prompt_hash,
        story: story_hash,
        fixtures: fixtures_hash,
        engine: engine_hash,
        os: os_hash,
        selection: None,
        sandbox_policy: Some(SANDBOX_POLICY_VERSION.to_string()),
    }
}

fn hash_matching_files(root: &Path, subdirs: &[&str], suffix: &str) -> String {
    let mut files = Vec::new();
    for sub in subdirs {
        collect_files_rec(&root.join(sub), suffix, &mut files);
    }
    files.sort();
    let mut acc = String::new();
    for f in files {
        let rel = f
            .strip_prefix(root)
            .ok()
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .unwrap_or_default();
        if let Ok(bytes) = fs::read(&f) {
            acc.push_str(&rel);
            acc.push(':');
            acc.push_str(&sha256_hex(&bytes));
            acc.push('\n');
        }
    }
    sha256_hex(acc.as_bytes())
}

fn collect_files_rec(dir: &Path, suffix: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        let Ok(meta) = fs::symlink_metadata(&p) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            collect_files_rec(&p, suffix, out);
        } else if meta.is_file()
            && p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.ends_with(suffix))
        {
            out.push(p);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_proof_hashes_flags_exact_stale_fields_lexically() {
        let mut clauses = BTreeMap::new();
        clauses.insert(
            "sync".to_string(),
            ProofClause::new(vec!["app".to_string()], ProofLevel::LiveLocal, vec![]),
        );
        let rec = ProofHashManifest {
            prompt: "p1".into(),
            story: "s1".into(),
            fixtures: "f1".into(),
            engine: "e1".into(),
            os: "o1".into(),
            selection: None,
            sandbox_policy: Some("p0-v2".into()),
        };
        let mut cur = rec.clone();
        let ok = verify_proof_hashes(Some(&rec), &cur, &clauses);
        assert_eq!(ok.state, "current");
        assert_eq!(ok.exit_code, 0);

        cur.engine = "e2".into();
        cur.prompt = "p2".into();
        let stale = verify_proof_hashes(Some(&rec), &cur, &clauses);
        assert_eq!(stale.state, "stale");
        assert_eq!(stale.exit_code, 3);
        assert_eq!(stale.stale_fields, vec!["engine", "prompt"]);
        assert_eq!(stale.coverage["sync"], "Not proved");
    }

    #[test]
    fn check_story_mutation_enforces_weak_over_not_proved_over_strong() {
        assert_eq!(
            check_story_mutation("p.prompt.md", "s.md", &[]),
            Err("empty_rules".to_string())
        );

        let weak = check_story_mutation(
            "prompts/billing.prompt.md",
            "user_stories/billing.md",
            &[
                MutationRuleOutcome {
                    id: "rule-1".into(),
                    rule: "cap-check".into(),
                    mutant_story_result: MutantStoryResult::Failed,
                },
                MutationRuleOutcome {
                    id: "rule-2".into(),
                    rule: "mask-secret".into(),
                    mutant_story_result: MutantStoryResult::Passed,
                },
            ],
        )
        .unwrap();
        assert_eq!(weak.status, "weak");
        assert_eq!(weak.outcome, "Failed");
        assert_eq!(weak.exit_code, 1);
        assert_eq!(weak.surviving_rules, vec!["rule-2"]);
        assert_eq!(
            weak.diagnostic,
            "Weak Story: removing rule(s) rule-2 still passed user_stories/billing.md."
        );
    }
}
