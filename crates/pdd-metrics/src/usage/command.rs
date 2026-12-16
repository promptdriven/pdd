// Prompt: prompts/cli/usage-telemetry.prompt.md

//! CLI runner for `pdd usage` and `pdd metrics --runtime`.

use super::format::{format_usage_markdown, format_usage_text};
use super::loader::{load_local_batches, resolve_runtime_state_dir, RepoWorktreeScope};
use super::model::{
    calculate_usage_report, UsageReport, UsageWindowSummary, DEFAULT_TOP_STORIES, MAX_TOP_STORIES,
};
use crate::core::tz::now_utc_ms;
use crate::metrics::universal::{
    parse_positive_int_option, resolve_time_window, MetricsInputError, TimeWindowRequest,
};
use serde_json::json;
use std::collections::BTreeMap;
use std::path::Path;

#[derive(Debug, Clone, Default)]
pub struct ParsedUsageArgs {
    pub tz: Option<String>,
    pub day_start: Option<String>,
    pub days: Option<String>,
    pub weeks: Option<String>,
    pub window: Option<String>,
    pub since: Option<String>,
    pub until: Option<String>,
    pub top: Option<usize>,
    pub all: bool,
    pub json_mode: bool,
    pub markdown_mode: bool,
}

#[derive(Debug, Clone)]
pub struct UsageCommandResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub report: Option<UsageReport>,
}

pub fn parse_usage_argv(argv: &[String]) -> Result<ParsedUsageArgs, MetricsInputError> {
    let mut out = ParsedUsageArgs::default();
    let mut i = 0usize;
    while i < argv.len() {
        let tok = &argv[i];
        i += 1;
        match tok.as_str() {
            "--json" => out.json_mode = true,
            "--markdown" => out.markdown_mode = true,
            "--all" => out.all = true,
            // Accepted cleanly when invoked via `pdd metrics --runtime`.
            "--runtime" | "--offline" | "--details" => {}
            "--tz" | "--timezone" | "--day-start" | "--days" | "--weeks" | "--window"
            | "--since" | "--until" | "--top" => {
                let val = argv
                    .get(i)
                    .map(|s| s.trim())
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        MetricsInputError::new(
                            "missing_value",
                            format!("Option \"{tok}\" requires a value."),
                        )
                    })?;
                i += 1;
                match tok.as_str() {
                    "--tz" | "--timezone" => out.tz = Some(val.to_string()),
                    "--day-start" => out.day_start = Some(val.to_string()),
                    "--days" => out.days = Some(val.to_string()),
                    "--weeks" => out.weeks = Some(val.to_string()),
                    "--window" => out.window = Some(val.to_string()),
                    "--since" => out.since = Some(val.to_string()),
                    "--until" => out.until = Some(val.to_string()),
                    "--top" => {
                        let n = parse_positive_int_option(
                            val,
                            "--top",
                            1,
                            MAX_TOP_STORIES as i64,
                            "invalid_top",
                        )?;
                        out.top = Some(n as usize);
                    }
                    _ => {}
                }
            }
            other => {
                return Err(MetricsInputError::new(
                    "invalid_options",
                    format!("Unknown usage option \"{other}\"."),
                ));
            }
        }
    }
    if out.json_mode && out.markdown_mode {
        return Err(MetricsInputError::new(
            "conflicting_format",
            "Choose either --json or --markdown, not both.",
        ));
    }
    Ok(out)
}

pub fn run_usage_command(
    argv: &[String],
    cwd: &Path,
    state_dir_override: Option<&Path>,
    env: &BTreeMap<String, String>,
    now_ms_override: Option<i64>,
) -> UsageCommandResult {
    let parsed = match parse_usage_argv(argv) {
        Ok(p) => p,
        Err(err) => {
            return UsageCommandResult {
                exit_code: err.exit_code,
                stdout: String::new(),
                stderr: format!("{}\n", err.message),
                report: None,
            };
        }
    };

    let has_window = parsed.window.is_some()
        || parsed.days.is_some()
        || parsed.weeks.is_some()
        || parsed.since.is_some()
        || parsed.until.is_some();

    let (window_bounds, window_summary) = if has_window {
        let now_ms = now_ms_override.unwrap_or_else(now_utc_ms);
        let tz = parsed.tz.as_deref().unwrap_or("UTC");
        let day_start = parsed.day_start.as_deref().unwrap_or("00:00");
        match resolve_time_window(&TimeWindowRequest {
            now_ms,
            tz,
            day_start,
            window: parsed.window.as_deref(),
            days: parsed.days.as_deref(),
            weeks: parsed.weeks.as_deref(),
            group_by: None,
            since: parsed.since.as_deref(),
            until: parsed.until.as_deref(),
        }) {
            Ok(w) => (
                Some((w.since_ms, w.until_ms, w.inclusive_end)),
                Some(UsageWindowSummary {
                    label: w.label,
                    timezone: w.timezone,
                    since_iso: w.since_iso,
                    until_iso: w.until_iso,
                }),
            ),
            Err(err) => {
                return UsageCommandResult {
                    exit_code: err.exit_code,
                    stdout: String::new(),
                    stderr: format!("{}\n", err.message),
                    report: None,
                };
            }
        }
    } else {
        (None, None)
    };

    let state_dir = state_dir_override
        .map(Path::to_path_buf)
        .unwrap_or_else(|| resolve_runtime_state_dir(env));
    let repo_scope = (!parsed.all).then(|| RepoWorktreeScope::detect(cwd));
    let loaded = load_local_batches(&state_dir, repo_scope.as_ref(), window_bounds);
    let top = parsed.top.unwrap_or(DEFAULT_TOP_STORIES);
    let scope_label = if parsed.all { "all" } else { "repo" };

    let report = match calculate_usage_report(
        &loaded.batches,
        scope_label,
        window_summary,
        top,
        loaded.skipped,
    ) {
        Ok(r) => r,
        Err(msg) => {
            return UsageCommandResult {
                exit_code: 2,
                stdout: String::new(),
                stderr: format!("{msg}\n"),
                report: None,
            };
        }
    };

    let body = if parsed.json_mode {
        serde_json::to_string_pretty(&report).unwrap_or_else(|_| json!({}).to_string())
    } else if parsed.markdown_mode {
        format_usage_markdown(&report)
    } else {
        format_usage_text(&report)
    };

    UsageCommandResult {
        exit_code: 0,
        stdout: format!("{body}\n"),
        stderr: String::new(),
        report: Some(report),
    }
}
