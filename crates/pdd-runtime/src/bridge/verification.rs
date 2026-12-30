// Prompt: prompts/cli/runtime-seam.prompt.md

use super::CheckOptionsExt;
use pdd_core::discovery::discover_project_with_runtime_policy;
use pdd_core::runtime_scope::load_runtime_upload_policy;
use pdd_core::verification_records::{VerificationRun, VerificationScope};
use pdd_infra::git::git_root;
use serde_json::Value;
use std::collections::BTreeSet;
use std::path::Path;

/// Captured outcome from a hosted Check run so callers can merge `live_local` JSON fields
/// and persist `prompt` verification records only after the full local-proof run passes.
pub struct CapturedCheckRun {
    pub exit_code: i32,
    pub stdout: Option<String>,
    pub passed_tests: BTreeSet<String>,
    pub failed_tests: BTreeSet<String>,
    pub failed_stories: BTreeSet<String>,
    pub verification: Option<VerificationRun>,
}

impl CapturedCheckRun {
    pub fn save_prompt_verification(&mut self) {
        if let Some(verification) = self.verification.take() {
            verification.save_passed(VerificationScope::Prompt, &self.passed_tests);
        }
    }

    pub fn save_prompt_failure(&mut self) {
        if let Some(verification) = self.verification.take() {
            verification.save_failed_with_stories(
                VerificationScope::Prompt,
                &self.failed_tests,
                &self.failed_stories,
            );
        }
    }
}

pub(super) fn capture_verification_run(
    cwd: &Path,
    words: &[String],
    ext: &CheckOptionsExt,
) -> Option<VerificationRun> {
    if !is_verification(ext) {
        return None;
    }
    let root = git_root(cwd)?;
    let exclude_fixture_projects = ext
        .base
        .exclude_fixture_projects
        .unwrap_or(words.is_empty() || ext.whole_repo_verification);
    let runtime_policy = load_runtime_upload_policy(&root).ok()?;
    let found =
        discover_project_with_runtime_policy(&root, exclude_fixture_projects, &runtime_policy)
            .ok()?;
    Some(VerificationRun::capture(
        &found,
        found.tests(),
        false,
        exclude_fixture_projects,
    ))
}

pub(super) fn is_verification(ext: &CheckOptionsExt) -> bool {
    // Historical --request lookups use run_request_mode and never enter this check path.
    let opts = &ext.base;
    !(opts.scenario_only
        || opts.lint_only
        || opts.local_only
        || opts.remote
        || opts.files
        || opts.explain_bindings
        || opts.last_failed
        || opts.read.is_some()
        || opts.retry.is_some()
        || opts.reconcile.is_some()
        || opts.reconcile_stale
        || !opts.steps.is_empty())
}

pub(crate) fn passed_tests(summary: &str) -> BTreeSet<String> {
    let Some(summary) = serde_json::from_str::<Value>(summary).ok() else {
        return BTreeSet::new();
    };
    if summary["exit_code"].as_u64() != Some(0)
        || summary["scenario_only"].as_bool() == Some(true)
        || summary["partial_story"].as_bool() == Some(true)
        || summary["diagnostic_subset"].as_bool() == Some(true)
    {
        return BTreeSet::new();
    }
    summary["rows"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|row| {
            let total = row["checks"]["total"].as_u64().unwrap_or_default();
            row["state"].as_str() == Some("passed")
                && row["unsent"].as_bool() != Some(true)
                && row["diagnostic_subset"].as_bool() != Some(true)
                && total > 0
                && row["checks"]["passed"].as_u64() == Some(total)
        })
        .filter_map(|row| row["test"].as_str().map(str::to_string))
        .collect()
}
