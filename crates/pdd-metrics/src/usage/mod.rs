// Prompt: prompts/cli/usage-telemetry.prompt.md

//! Local hosted Prompt Interpreter batch telemetry indexing, rollup, and formatting (`pdd.usage.v1`).

mod command;
mod format;
mod loader;
mod model;

pub use command::{parse_usage_argv, run_usage_command, ParsedUsageArgs, UsageCommandResult};
pub use format::{format_usage_markdown, format_usage_text};
pub use loader::{
    load_local_batches, parse_batch_name_timestamp_ms, parse_summary_value,
    resolve_runtime_state_dir, LoadedBatches, RepoWorktreeScope,
};
pub use model::{
    calculate_usage_report, estimate_cost_micros, micros_to_usd, nearest_rank_percentile,
    weighted_tokens, BatchRowInput, BatchSummaryInput, CallUsageRecord, ModelTier, StoryUsageRow,
    TierUsageRow, UsageLatencySummary, UsageOutcomeSummary, UsageReport, UsageTokenSummary,
    UsageWindowSummary, DEFAULT_TOP_STORIES, MAX_TOP_STORIES, USAGE_SCHEMA,
};
