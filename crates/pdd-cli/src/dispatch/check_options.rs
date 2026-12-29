// Prompt: prompts/cli/pdd-cli.prompt.md

use crate::parser::{OptionValue, ParsedPlan};
use pdd_runtime::CheckOptions;
use std::collections::BTreeMap;

pub(super) fn has_flag(options: &BTreeMap<String, OptionValue>, key: &str) -> bool {
    options.get(key).is_some_and(OptionValue::is_flag)
}

pub(super) fn opt_str<'a>(
    options: &'a BTreeMap<String, OptionValue>,
    key: &str,
) -> Option<&'a str> {
    options.get(key).and_then(OptionValue::as_str)
}

pub(crate) fn opt_list(options: &BTreeMap<String, OptionValue>, key: &str) -> Vec<String> {
    match options.get(key) {
        Some(OptionValue::List(items)) => items.clone(),
        Some(OptionValue::Text(item)) => vec![item.clone()],
        _ => Vec::new(),
    }
}

pub(super) fn opt_u64(options: &BTreeMap<String, OptionValue>, key: &str) -> Option<u64> {
    opt_str(options, key).and_then(|s| s.parse::<u64>().ok())
}

pub(super) fn opt_minutes_to_secs(
    options: &BTreeMap<String, OptionValue>,
    key: &str,
) -> Option<u64> {
    opt_u64(options, key).map(|mins| mins.saturating_mul(60))
}

/// Build `CheckOptions` for `pdd lint --remote`, converting CLI `--timeout MIN` to seconds.
pub fn build_lint_remote_check_options(plan: &ParsedPlan) -> CheckOptions {
    CheckOptions {
        lint_only: true,
        scenario_only: has_flag(&plan.options, "--scenario-only"),
        local_only: false,
        remote: has_flag(&plan.options, "--remote"),
        details: has_flag(&plan.options, "--details"),
        json: has_flag(&plan.options, "--json"),
        max_calls: opt_u64(&plan.options, "--max-calls"),
        timeout_secs: opt_minutes_to_secs(&plan.options, "--timeout"),
        maintenance_timeout_secs: opt_u64(&plan.options, "--maintenance-timeout"),
        fail_fast: has_flag(&plan.options, "--fail-fast"),
        ..CheckOptions::default()
    }
}

/// Build `CheckOptions` for `pdd test`, converting CLI `--timeout MIN` and
/// `--batch-timeout MIN` from minutes to seconds.
pub fn build_test_check_options(plan: &ParsedPlan) -> CheckOptions {
    let read_opt = plan
        .options
        .get("--read")
        .map(|v| v.as_str().map(String::from));
    let journeys_opt = plan
        .options
        .get("--journeys")
        .map(|v| v.as_str().map(String::from));

    CheckOptions {
        lint_only: false,
        scenario_only: has_flag(&plan.options, "--scenario-only"),
        local_only: false,
        remote: false,
        affected: has_flag(&plan.options, "--affected"),
        affected_base_sha: None,
        journeys: journeys_opt,
        files: has_flag(&plan.options, "--files"),
        explain_bindings: has_flag(&plan.options, "--explain-bindings"),
        read: read_opt,
        retry: opt_str(&plan.options, "--retry").map(String::from),
        reconcile: None,
        reconcile_stale: false,
        last_failed: has_flag(&plan.options, "--lf"),
        fresh: has_flag(&plan.options, "--fresh"),
        cache_clear: has_flag(&plan.options, "--cache-clear"),
        details: has_flag(&plan.options, "--details") || has_flag(&plan.options, "--verbose"),
        json: has_flag(&plan.options, "--json"),
        no_open: has_flag(&plan.options, "--no-open"),
        no_repo_metadata: has_flag(&plan.options, "--no-repo-metadata"),
        max_calls: opt_u64(&plan.options, "--max-calls"),
        max_total_calls: opt_u64(&plan.options, "--max-total-calls"),
        timeout_secs: opt_minutes_to_secs(&plan.options, "--timeout"),
        batch_timeout_secs: opt_minutes_to_secs(&plan.options, "--batch-timeout"),
        maintenance_timeout_secs: opt_u64(&plan.options, "--maintenance-timeout"),
        fail_fast: has_flag(&plan.options, "--fail-fast"),
        no_restart_replacement: has_flag(&plan.options, "--no-restart-replacement"),
        single_request: has_flag(&plan.options, "--single-request"),
        steps: opt_list(&plan.options, "--step"),
        poll_ms: None,
        exclude_fixture_projects: None,
    }
}
