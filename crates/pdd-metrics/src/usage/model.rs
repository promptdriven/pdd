// Prompt: prompts/cli/usage-telemetry.prompt.md

//! Pure telemetry rollup model for local hosted Prompt Interpreter batch receipts (`pdd.usage.v1`).

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const USAGE_SCHEMA: &str = "pdd.usage.v1";

/// Micro-dollars per 1,000,000 tokens ($1.00 = 1_000_000 micros).
pub const PRIMARY_UNCACHED_INPUT_MICROS_PER_M: u128 = 2_500_000; // $2.50 / 1M
pub const PRIMARY_CACHED_INPUT_MICROS_PER_M: u128 = 250_000; // $0.25 / 1M
pub const PRIMARY_OUTPUT_MICROS_PER_M: u128 = 10_000_000; // $10.00 / 1M

pub const FAST_UNCACHED_INPUT_MICROS_PER_M: u128 = 400_000; // $0.40 / 1M
pub const FAST_CACHED_INPUT_MICROS_PER_M: u128 = 40_000; // $0.04 / 1M
pub const FAST_OUTPUT_MICROS_PER_M: u128 = 1_600_000; // $1.60 / 1M

pub const DEFAULT_TOP_STORIES: usize = 10;
pub const MAX_TOP_STORIES: usize = 100;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ModelTier {
    Primary,
    Fast,
    Other,
}

impl ModelTier {
    pub fn parse(raw: Option<&str>) -> Self {
        match raw.map(str::trim).map(str::to_ascii_lowercase).as_deref() {
            Some("primary") => Self::Primary,
            Some("fast") => Self::Fast,
            _ => Self::Other,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Primary => "primary",
            Self::Fast => "fast",
            Self::Other => "other",
        }
    }
}

/// Pure integer weighted-token formula:
/// `uncached_input + round_half_up(cached_input / 10) + output * 4`.
pub fn weighted_tokens(input_tokens: u64, cached_input_tokens: u64, output_tokens: u64) -> u64 {
    let clamped_cached = cached_input_tokens.min(input_tokens);
    let uncached = input_tokens - clamped_cached;
    let cached_weighted = (u128::from(clamped_cached) + 5) / 10;
    let total = u128::from(uncached) + cached_weighted + u128::from(output_tokens) * 4;
    u64::try_from(total).unwrap_or(u64::MAX)
}

/// Pure integer micro-dollar cost estimator rounded half-up to the nearest micro-dollar.
pub fn estimate_cost_micros(
    input_tokens: u64,
    cached_input_tokens: u64,
    output_tokens: u64,
    tier: ModelTier,
) -> u64 {
    let clamped_cached = cached_input_tokens.min(input_tokens);
    let uncached = input_tokens - clamped_cached;
    let (r_uncached, r_cached, r_output) = match tier {
        ModelTier::Fast => (
            FAST_UNCACHED_INPUT_MICROS_PER_M,
            FAST_CACHED_INPUT_MICROS_PER_M,
            FAST_OUTPUT_MICROS_PER_M,
        ),
        ModelTier::Primary | ModelTier::Other => (
            PRIMARY_UNCACHED_INPUT_MICROS_PER_M,
            PRIMARY_CACHED_INPUT_MICROS_PER_M,
            PRIMARY_OUTPUT_MICROS_PER_M,
        ),
    };
    let numer = u128::from(uncached) * r_uncached
        + u128::from(clamped_cached) * r_cached
        + u128::from(output_tokens) * r_output
        + 500_000;
    u64::try_from(numer / 1_000_000).unwrap_or(u64::MAX)
}

pub fn round1(value: f64) -> f64 {
    (value * 10.0).round() / 10.0
}

pub fn round4(value: f64) -> f64 {
    (value * 10_000.0).round() / 10_000.0
}

pub fn micros_to_usd(micros: u64) -> f64 {
    round4((micros as f64) / 1_000_000.0)
}

pub fn nearest_rank_percentile(sorted: &[f64], percentile: usize) -> Option<f64> {
    if sorted.is_empty() {
        return None;
    }
    let p = percentile.clamp(1, 100);
    let idx = (p * sorted.len()).div_ceil(100).saturating_sub(1);
    sorted.get(idx).copied().map(round1)
}

#[derive(Debug, Clone, Default)]
pub struct CallUsageRecord {
    pub tier: Option<String>,
    pub input_tokens: u64,
    pub cached_input_tokens: u64,
    pub output_tokens: u64,
    pub reasoning_output_tokens: u64,
    pub attempt: u64,
    pub dispatch_state: String,
    pub duration_ms: Option<u64>,
}

#[derive(Debug, Clone, Default)]
pub struct BatchRowInput {
    pub story: String,
    pub test: String,
    pub state: String,
    pub cached: bool,
    pub unsent: bool,
    pub calls: Option<u64>,
    pub calls_unknown: bool,
    pub seconds: Option<f64>,
    pub input_tokens: Option<u64>,
    pub cached_input_tokens: Option<u64>,
    pub output_tokens: Option<u64>,
    pub reasoning_output_tokens: u64,
    pub tokens_unknown: bool,
    pub refusal_codes: Vec<String>,
    pub note_code: Option<String>,
    pub request_id: Option<String>,
    pub call_records: Vec<CallUsageRecord>,
}

#[derive(Debug, Clone, Default)]
pub struct BatchSummaryInput {
    pub batch: String,
    pub created_ms: Option<i64>,
    pub worktree_key: Option<String>,
    pub unmetered_calls: u64,
    pub extra_reasoning_output_tokens: u64,
    pub extra_call_records: Vec<CallUsageRecord>,
    pub rows: Vec<BatchRowInput>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct UsageWindowSummary {
    pub label: String,
    pub timezone: String,
    pub since_iso: String,
    pub until_iso: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct UsageOutcomeSummary {
    pub total: u64,
    pub passed: u64,
    pub failed: u64,
    pub refused: u64,
    pub budget_exceeded: u64,
    pub not_run: u64,
    pub cached_rows: u64,
    pub pass_rate_pct: Option<f64>,
    pub fail_rate_pct: Option<f64>,
    pub refusal_rate_pct: Option<f64>,
    pub budget_exceeded_rate_pct: Option<f64>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct UsageTokenSummary {
    pub ai_calls: u64,
    pub unmetered_calls: u64,
    pub first_try_calls: u64,
    pub retry_calls: u64,
    pub wasted_retry_tokens: u64,
    pub input_tokens: u64,
    pub cached_input_tokens: u64,
    pub uncached_input_tokens: u64,
    pub output_tokens: u64,
    pub reasoning_output_tokens: u64,
    pub total_tokens: u64,
    pub cache_hit_pct: Option<f64>,
    pub weighted_tokens: u64,
    pub estimated_cost_micros: u64,
    pub estimated_cost_usd: f64,
    pub unknown_token_rows: u64,
    pub unknown_call_rows: u64,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct UsageLatencySummary {
    pub wall_seconds: f64,
    pub server_hours: f64,
    pub timed_rows: u64,
    pub p50_seconds: Option<f64>,
    pub p95_seconds: Option<f64>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct TierUsageRow {
    pub tier: String,
    pub calls: u64,
    pub call_share_pct: Option<f64>,
    pub input_tokens: u64,
    pub cached_input_tokens: u64,
    pub uncached_input_tokens: u64,
    pub output_tokens: u64,
    pub weighted_tokens: u64,
    pub estimated_cost_micros: u64,
    pub estimated_cost_usd: f64,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct StoryUsageRow {
    pub story: String,
    pub runs: u64,
    pub passed: u64,
    pub failed: u64,
    pub refused: u64,
    pub budget_exceeded: u64,
    pub not_run: u64,
    pub ai_calls: u64,
    pub input_tokens: u64,
    pub cached_input_tokens: u64,
    pub uncached_input_tokens: u64,
    pub output_tokens: u64,
    pub cache_hit_pct: Option<f64>,
    pub weighted_tokens: u64,
    pub estimated_cost_micros: u64,
    pub estimated_cost_usd: f64,
    pub wall_seconds: f64,
    pub p50_seconds: Option<f64>,
    pub p95_seconds: Option<f64>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct UsageReport {
    pub schema: String,
    pub scope: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub window: Option<UsageWindowSummary>,
    pub batches: u64,
    pub skipped_batches: u64,
    pub worktrees_indexed: u64,
    pub outcomes: UsageOutcomeSummary,
    pub tokens: UsageTokenSummary,
    pub latency: UsageLatencySummary,
    pub by_tier: Vec<TierUsageRow>,
    pub top_stories: Vec<StoryUsageRow>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RowOutcome {
    BudgetExceeded,
    Passed,
    Failed,
    Refused,
    NotRun,
}

fn classify_row_outcome(row: &BatchRowInput) -> RowOutcome {
    let st = row.state.trim().to_ascii_lowercase();
    let is_budget = st == "budget_exceeded"
        || row
            .refusal_codes
            .iter()
            .any(|c| c.eq_ignore_ascii_case("budget_exceeded"))
        || row
            .note_code
            .as_deref()
            .is_some_and(|c| c.eq_ignore_ascii_case("budget_exceeded"));
    if is_budget {
        return RowOutcome::BudgetExceeded;
    }
    match st.as_str() {
        "passed" => RowOutcome::Passed,
        "failed" => RowOutcome::Failed,
        "refused" => RowOutcome::Refused,
        _ => RowOutcome::NotRun,
    }
}

fn sanitize_story_label(raw: &str) -> String {
    let trimmed = raw.trim();
    // Never leak absolute local filesystem paths (POSIX or Windows drive/UNC) into reports.
    let is_abs = trimmed.starts_with('/')
        || trimmed.starts_with('\\')
        || (trimmed.len() >= 3
            && trimmed.as_bytes()[0].is_ascii_alphabetic()
            && trimmed.as_bytes()[1] == b':'
            && (trimmed.as_bytes()[2] == b'\\' || trimmed.as_bytes()[2] == b'/'));
    if is_abs {
        return trimmed
            .rsplit(['/', '\\'])
            .find(|seg| !seg.is_empty())
            .unwrap_or("unknown")
            .to_string();
    }
    trimmed.to_string()
}

fn canonical_story_name(row: &BatchRowInput) -> String {
    let s = row.story.trim();
    if !s.is_empty() && s != "-" {
        return sanitize_story_label(s);
    }
    let t = row.test.trim();
    if !t.is_empty() && t != "-" {
        return sanitize_story_label(t);
    }
    "unknown".to_string()
}

#[derive(Default)]
struct StoryAcc {
    runs: u64,
    passed: u64,
    failed: u64,
    refused: u64,
    budget_exceeded: u64,
    not_run: u64,
    ai_calls: u64,
    input_tokens: u64,
    cached_input_tokens: u64,
    output_tokens: u64,
    weighted_tokens: u64,
    estimated_cost_micros: u64,
    wall_seconds: f64,
    durations: Vec<f64>,
}

#[derive(Default)]
struct TierAcc {
    calls: u64,
    input_tokens: u64,
    cached_input_tokens: u64,
    output_tokens: u64,
    weighted_tokens: u64,
    estimated_cost_micros: u64,
}

fn pct(num: u64, den: u64) -> Option<f64> {
    (den > 0).then(|| round1((num as f64 / den as f64) * 100.0))
}

fn record_call_telemetry(
    call: &CallUsageRecord,
    tiers: &mut BTreeMap<ModelTier, TierAcc>,
    first_try_calls: &mut u64,
    retry_calls: &mut u64,
    wasted_retry_tokens: &mut u64,
) -> (u64, u64) {
    let tier = ModelTier::parse(call.tier.as_deref());
    let cached = call.cached_input_tokens.min(call.input_tokens);
    let wt = weighted_tokens(call.input_tokens, cached, call.output_tokens);
    let cost = estimate_cost_micros(call.input_tokens, cached, call.output_tokens, tier);

    let entry = tiers.entry(tier).or_default();
    entry.calls = entry.calls.saturating_add(1);
    entry.input_tokens = entry.input_tokens.saturating_add(call.input_tokens);
    entry.cached_input_tokens = entry.cached_input_tokens.saturating_add(cached);
    entry.output_tokens = entry.output_tokens.saturating_add(call.output_tokens);
    entry.weighted_tokens = entry.weighted_tokens.saturating_add(wt);
    entry.estimated_cost_micros = entry.estimated_cost_micros.saturating_add(cost);

    let is_retry = call.attempt > 1
        || (!call.dispatch_state.is_empty()
            && !call.dispatch_state.eq_ignore_ascii_case("completed"));
    if is_retry {
        *retry_calls = retry_calls.saturating_add(1);
        *wasted_retry_tokens = wasted_retry_tokens
            .saturating_add(call.input_tokens.saturating_add(call.output_tokens));
    } else {
        *first_try_calls = first_try_calls.saturating_add(1);
    }
    (wt, cost)
}

pub fn calculate_usage_report(
    batches: &[BatchSummaryInput],
    scope: &str,
    window: Option<UsageWindowSummary>,
    top: usize,
    skipped_batches: u64,
) -> Result<UsageReport, String> {
    if !(1..=MAX_TOP_STORIES).contains(&top) {
        return Err(format!(
            "Invalid --top \"{top}\". Use an integer between 1 and {MAX_TOP_STORIES}."
        ));
    }

    let mut worktrees: BTreeSet<String> = BTreeSet::new();
    let mut outcomes = UsageOutcomeSummary::default();
    let mut tokens = UsageTokenSummary::default();
    let mut all_durations: Vec<f64> = Vec::new();
    let mut total_wall_seconds: f64 = 0.0;
    let mut by_tier_map: BTreeMap<ModelTier, TierAcc> = BTreeMap::new();
    let mut by_story: BTreeMap<String, StoryAcc> = BTreeMap::new();

    for batch in batches {
        if let Some(ref wt) = batch.worktree_key {
            if !wt.is_empty() {
                worktrees.insert(wt.clone());
            }
        }
        tokens.unmetered_calls = tokens.unmetered_calls.saturating_add(batch.unmetered_calls);
        tokens.reasoning_output_tokens = tokens
            .reasoning_output_tokens
            .saturating_add(batch.extra_reasoning_output_tokens);

        for call in &batch.extra_call_records {
            let (c_wt, c_cost) = record_call_telemetry(
                call,
                &mut by_tier_map,
                &mut tokens.first_try_calls,
                &mut tokens.retry_calls,
                &mut tokens.wasted_retry_tokens,
            );
            let c_cached = call.cached_input_tokens.min(call.input_tokens);
            tokens.ai_calls = tokens.ai_calls.saturating_add(1);
            tokens.input_tokens = tokens.input_tokens.saturating_add(call.input_tokens);
            tokens.cached_input_tokens = tokens.cached_input_tokens.saturating_add(c_cached);
            tokens.output_tokens = tokens.output_tokens.saturating_add(call.output_tokens);
            tokens.weighted_tokens = tokens.weighted_tokens.saturating_add(c_wt);
            tokens.estimated_cost_micros = tokens.estimated_cost_micros.saturating_add(c_cost);
        }

        for row in &batch.rows {
            outcomes.total = outcomes.total.saturating_add(1);
            let outcome = classify_row_outcome(row);
            match outcome {
                RowOutcome::BudgetExceeded => {
                    outcomes.budget_exceeded = outcomes.budget_exceeded.saturating_add(1);
                }
                RowOutcome::Passed => outcomes.passed = outcomes.passed.saturating_add(1),
                RowOutcome::Failed => outcomes.failed = outcomes.failed.saturating_add(1),
                RowOutcome::Refused => outcomes.refused = outcomes.refused.saturating_add(1),
                RowOutcome::NotRun => outcomes.not_run = outcomes.not_run.saturating_add(1),
            }
            if row.cached {
                outcomes.cached_rows = outcomes.cached_rows.saturating_add(1);
            }

            let row_calls = row.calls.unwrap_or(0);
            if row.calls_unknown {
                tokens.unknown_call_rows = tokens.unknown_call_rows.saturating_add(1);
            }
            tokens.ai_calls = tokens.ai_calls.saturating_add(row_calls);

            let row_in = row.input_tokens.unwrap_or(0);
            let row_cached = row.cached_input_tokens.unwrap_or(0).min(row_in);
            let row_out = row.output_tokens.unwrap_or(0);
            if row.tokens_unknown {
                tokens.unknown_token_rows = tokens.unknown_token_rows.saturating_add(1);
            }

            let row_wt = weighted_tokens(row_in, row_cached, row_out);
            let mut row_cost_micros = 0u64;
            let mut call_reasoning = 0u64;
            if !row.call_records.is_empty() {
                for call in &row.call_records {
                    let (_, c_cost) = record_call_telemetry(
                        call,
                        &mut by_tier_map,
                        &mut tokens.first_try_calls,
                        &mut tokens.retry_calls,
                        &mut tokens.wasted_retry_tokens,
                    );
                    row_cost_micros = row_cost_micros.saturating_add(c_cost);
                    call_reasoning = call_reasoning.saturating_add(call.reasoning_output_tokens);
                }
                // If call records had 0 tokens (incomplete) while row summary reported tokens,
                // fall back to primary-tier estimate from the row summary.
                if row_cost_micros == 0 && (row_in > 0 || row_out > 0) {
                    row_cost_micros =
                        estimate_cost_micros(row_in, row_cached, row_out, ModelTier::Primary);
                }
            } else {
                row_cost_micros =
                    estimate_cost_micros(row_in, row_cached, row_out, ModelTier::Primary);
            }

            tokens.input_tokens = tokens.input_tokens.saturating_add(row_in);
            tokens.cached_input_tokens = tokens.cached_input_tokens.saturating_add(row_cached);
            tokens.output_tokens = tokens.output_tokens.saturating_add(row_out);
            tokens.reasoning_output_tokens = tokens
                .reasoning_output_tokens
                .saturating_add(row.reasoning_output_tokens.max(call_reasoning));
            tokens.weighted_tokens = tokens.weighted_tokens.saturating_add(row_wt);
            tokens.estimated_cost_micros = tokens
                .estimated_cost_micros
                .saturating_add(row_cost_micros);

            let story_name = canonical_story_name(row);
            let sacc = by_story.entry(story_name).or_default();
            sacc.runs = sacc.runs.saturating_add(1);
            match outcome {
                RowOutcome::BudgetExceeded => {
                    sacc.budget_exceeded = sacc.budget_exceeded.saturating_add(1);
                }
                RowOutcome::Passed => sacc.passed = sacc.passed.saturating_add(1),
                RowOutcome::Failed => sacc.failed = sacc.failed.saturating_add(1),
                RowOutcome::Refused => sacc.refused = sacc.refused.saturating_add(1),
                RowOutcome::NotRun => sacc.not_run = sacc.not_run.saturating_add(1),
            }
            sacc.ai_calls = sacc.ai_calls.saturating_add(row_calls);
            sacc.input_tokens = sacc.input_tokens.saturating_add(row_in);
            sacc.cached_input_tokens = sacc.cached_input_tokens.saturating_add(row_cached);
            sacc.output_tokens = sacc.output_tokens.saturating_add(row_out);
            sacc.weighted_tokens = sacc.weighted_tokens.saturating_add(row_wt);
            sacc.estimated_cost_micros = sacc
                .estimated_cost_micros
                .saturating_add(row_cost_micros);

            if let Some(secs) = row.seconds.filter(|s| s.is_finite() && *s >= 0.0) {
                total_wall_seconds += secs;
                sacc.wall_seconds += secs;
                if !row.cached {
                    all_durations.push(secs);
                    sacc.durations.push(secs);
                }
            }
        }
    }

    outcomes.pass_rate_pct = pct(outcomes.passed, outcomes.total);
    outcomes.fail_rate_pct = pct(outcomes.failed, outcomes.total);
    outcomes.refusal_rate_pct = pct(outcomes.refused, outcomes.total);
    outcomes.budget_exceeded_rate_pct = pct(outcomes.budget_exceeded, outcomes.total);

    tokens.uncached_input_tokens = tokens
        .input_tokens
        .saturating_sub(tokens.cached_input_tokens);
    tokens.total_tokens = tokens.input_tokens.saturating_add(tokens.output_tokens);
    tokens.cache_hit_pct = pct(tokens.cached_input_tokens, tokens.input_tokens);
    tokens.estimated_cost_usd = micros_to_usd(tokens.estimated_cost_micros);

    all_durations.sort_by(|a, b| a.total_cmp(b));
    let latency = UsageLatencySummary {
        wall_seconds: round1(total_wall_seconds),
        server_hours: round4(total_wall_seconds / 3600.0),
        timed_rows: all_durations.len() as u64,
        p50_seconds: nearest_rank_percentile(&all_durations, 50),
        p95_seconds: nearest_rank_percentile(&all_durations, 95),
    };

    let total_tier_calls: u64 = by_tier_map.values().map(|t| t.calls).sum();
    let by_tier: Vec<TierUsageRow> = by_tier_map
        .into_iter()
        .map(|(tier, acc)| TierUsageRow {
            tier: tier.as_str().to_string(),
            calls: acc.calls,
            call_share_pct: pct(acc.calls, total_tier_calls),
            input_tokens: acc.input_tokens,
            cached_input_tokens: acc.cached_input_tokens,
            uncached_input_tokens: acc.input_tokens.saturating_sub(acc.cached_input_tokens),
            output_tokens: acc.output_tokens,
            weighted_tokens: acc.weighted_tokens,
            estimated_cost_micros: acc.estimated_cost_micros,
            estimated_cost_usd: micros_to_usd(acc.estimated_cost_micros),
        })
        .collect();

    let mut top_stories: Vec<StoryUsageRow> = by_story
        .into_iter()
        .map(|(story, mut acc)| {
            acc.durations.sort_by(|a, b| a.total_cmp(b));
            StoryUsageRow {
                story,
                runs: acc.runs,
                passed: acc.passed,
                failed: acc.failed,
                refused: acc.refused,
                budget_exceeded: acc.budget_exceeded,
                not_run: acc.not_run,
                ai_calls: acc.ai_calls,
                input_tokens: acc.input_tokens,
                cached_input_tokens: acc.cached_input_tokens,
                uncached_input_tokens: acc.input_tokens.saturating_sub(acc.cached_input_tokens),
                output_tokens: acc.output_tokens,
                cache_hit_pct: pct(acc.cached_input_tokens, acc.input_tokens),
                weighted_tokens: acc.weighted_tokens,
                estimated_cost_micros: acc.estimated_cost_micros,
                estimated_cost_usd: micros_to_usd(acc.estimated_cost_micros),
                wall_seconds: round1(acc.wall_seconds),
                p50_seconds: nearest_rank_percentile(&acc.durations, 50),
                p95_seconds: nearest_rank_percentile(&acc.durations, 95),
            }
        })
        .collect();

    top_stories.sort_by(|a, b| {
        b.weighted_tokens
            .cmp(&a.weighted_tokens)
            .then_with(|| b.ai_calls.cmp(&a.ai_calls))
            .then_with(|| b.wall_seconds.total_cmp(&a.wall_seconds))
            .then_with(|| a.story.cmp(&b.story))
    });
    top_stories.truncate(top);

    Ok(UsageReport {
        schema: USAGE_SCHEMA.to_string(),
        scope: scope.to_string(),
        window,
        batches: batches.len() as u64,
        skipped_batches,
        worktrees_indexed: worktrees.len() as u64,
        outcomes,
        tokens,
        latency,
        by_tier,
        top_stories,
    })
}
