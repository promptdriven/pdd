// Prompt: prompts/cli/runtime-seam.prompt.md

use super::CheckOptionsExt;
use serde_json::Value;
use std::collections::BTreeSet;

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
        || !opts.steps.is_empty()
        || ext.live_local.enabled)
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
