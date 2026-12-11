// Prompt: prompts/cli/metrics-command.prompt.md

//! Universal `pdd metrics` model, formatter, and command runner.
//! Supports `--tz`, `--day-start`, `--days`, `--weeks`, `--by`, `--window`,
//! `--since`, `--until`, `--repo`, `--scope`, `--details`, `--markdown`,
//! `--json`, and `--offline`, producing `pdd.metrics.v1`.

mod command;
mod format;
mod model;
mod window;

pub use command::{
    has_universal_metrics_flags, load_machine_metrics_config, parse_universal_metrics_argv,
    resolve_machine_metrics_config_path, run_universal_metrics, MachineMetricsConfig,
    ParsedUniversalMetricsArgs, UniversalMetricsCommandResult,
};
pub use format::{
    format_universal_metrics_markdown, format_universal_metrics_markdown_with_options,
    format_universal_metrics_text, format_universal_metrics_text_with_options,
};
pub use model::{
    calculate_universal_metrics_report, calculate_universal_metrics_report_with_scope,
    classify_ledger_run, detect_autopilot_pr_signals, LedgerRunCounts, MetricsCountSummary,
    UniversalDailyRow, UniversalIssueInput, UniversalMetricsReport, UniversalPrInput,
    UniversalPrRow, UniversalRepoInput, UniversalRepoSummary, UniversalRunsSummary,
    UniversalSourcesSummary, UniversalWindowMeta, METRICS_SCHEMA,
};
pub use window::{
    bucket_day_for_ms, format_day_boundary_label, parse_day_start, parse_group_by,
    parse_positive_int_option, parse_scope, resolve_time_window, short_timezone_label,
    validate_universal_timezone, week_start_for_bucket_day, BucketDay, DailyBucketSpec, DayStart,
    MetricsInputError, TimeWindowRequest, UniversalWindowSpec,
};
