//! `pdd test`, `pdd lint --remote`, `--read`, `--retry`, `--retry-unresolved`, `--files`,
//! `--affected --files`, `--explain-bindings`, `--reconcile`, `--reconcile-stale`, and
//! `--live-local` orchestration over the pure-Rust Runtime HTTP/SSE client.

pub mod binding_plan;
pub mod concurrency;
pub mod ergonomics;
pub(crate) mod modes;
pub mod outcome;
pub(crate) mod parse;
pub mod reconcile;
pub mod render;
pub mod selection;
pub mod uncited;

pub use concurrency::{run_request_mode, AdaptiveConcurrency};

use crate::check::binding_plan::{
    binding_plan_lines, build_binding_coverage, build_binding_plan, build_explain_bindings_plans,
};
use crate::check::concurrency::{
    declaration_cache_eligibility, pass_identity_is_valid, DEFAULT_CHECK_CONCURRENCY,
};
use crate::check::ergonomics::{
    auto_reconcile_stale_if_needed, compute_eligible_targeted_slices, load_repo_check_batch,
    select_unresolved_batch_tests,
};
use crate::check::modes::{
    collect_captured_simulated_resources, run_files_preview, run_local_scenario_lint,
    run_read_mode, run_reconcile_mode, run_reconcile_stale_mode, validate_check_mode_mix,
    verify_batch_owner,
};
use crate::check::outcome::{
    client_advice_for_test, emit_maintenance_runtime_outcome, emit_unreachable_runtime_outcome,
    format_sse_stage_progress, is_clause_table_invalid_request, lint_fail_closed,
    maybe_promote_targeted_slice, post_error_batch_row, render_remote_lint_outcome_with_cap,
    selected_compatibility_for_test,
};
use crate::check::parse::{empty_batch_row, is_service_restarted, parse_job_into_row};
use crate::check::reconcile::reconcile_check_batch;
use crate::check::render::{
    format_check_plan_lines, normalize_runtime_hints, outcome_exit_code, render_json,
    render_json_with_meta, render_text, CheckJsonMeta, CheckRowMeta,
};
use crate::check::selection::{
    find_inverted_native_only_story, select_affected_stories, select_journeys_checked,
};
use crate::client::archive::{
    capture_source, compute_story_source_footprint, CaptureSourceOptions,
};
use crate::client::auth::{
    host_key_for_origin, now_epoch_secs, resolve_runtime_state_dir, CLIENT_VERSION,
};
use crate::client::clauses::index_clause_table;
use crate::client::state::{
    acquire_slot, ci_disables_cache, clear_test_cache, generate_batch_id, load_batch,
    load_batch_summary, load_repo_state, prune_expired_batches, read_cached_lint,
    read_cached_pass_opt_checked, read_last_failed, save_batch, save_batch_summary,
    save_repo_state, save_run_receipt, write_cached_lint, write_cached_pass, write_last_failed,
    BatchRecord, BatchRow, CachedLintReceipt, CachedPassEntry,
};
use crate::client::{
    append_source_provenance, capacity_has_feature, engine_mismatch_warning,
    extract_post_maintenance, parse_iso_timestamp_utc, CapacityInfo, MaintenanceDetails,
    MultipartJobRequest, RuntimeClient, WaitRunOptions,
};
use crate::live_local::bridge::{LiveLocalBridgeConfig, LocalCommandBridge};
use crate::live_local::{
    compile_local_manifest, manifest_is_in_source, parse_local_json,
    prompt_terminal_write_confirmation, validate_live_local_cli_options, LiveLocalOptions,
};
use pdd_core::discovery::scenario_cmds::{
    normalize_selection_words, run_bind_criteria, run_emit_v1,
};
use pdd_core::discovery::{discover_project, select_tests, MatchedTest, NO_TESTS};
use pdd_infra::git::git_root;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};
use uuid::Uuid;

const DEFAULT_CHECK_TIMEOUT_SECS: u64 = 180;
const DEFAULT_BATCH_TIMEOUT_SECS: u64 = 900;

#[derive(Debug, Clone, Default)]
pub struct CheckOptions {
    pub lint_only: bool,
    pub local_only: bool,
    pub remote: bool,
    pub emit_v1: bool,
    pub write: bool,
    pub bind_criteria: bool,
    pub affected: bool,
    pub journeys: Option<Option<String>>,
    pub files: bool,
    pub explain_bindings: bool,
    pub read: Option<Option<String>>,
    pub retry: Option<String>,
    pub reconcile: Option<String>,
    pub reconcile_stale: bool,
    pub last_failed: bool,
    pub fresh: bool,
    pub cache_clear: bool,
    pub details: bool,
    pub json: bool,
    pub max_calls: Option<u64>,
    pub max_total_calls: Option<u64>,
    pub timeout_secs: Option<u64>,
    pub batch_timeout_secs: Option<u64>,
    pub maintenance_timeout_secs: Option<u64>,
    pub fail_fast: bool,
    pub no_restart_replacement: bool,
    pub app_map: Option<String>,
    pub poll_ms: Option<u64>,
}

/// Resolve effective maintenance policy from CLI flags and environment variables
/// (`--fail-fast` / `PDD_FAIL_FAST`, `--maintenance-timeout` / `PDD_MAINTENANCE_TIMEOUT`)
/// matching `@promptdriven/runtime-client@2.0.1`.
pub fn resolve_maintenance_policy(
    cli_fail_fast: bool,
    cli_timeout_secs: Option<u64>,
    env: &BTreeMap<String, String>,
) -> Result<(bool, Option<u64>), (i32, String)> {
    let env_fail_fast = !cli_fail_fast
        && env
            .get("PDD_FAIL_FAST")
            .map(|v| v.trim().to_ascii_lowercase())
            .is_some_and(|v| matches!(v.as_str(), "1" | "true" | "yes"));
    let fail_fast = cli_fail_fast || env_fail_fast;
    let timeout_secs = if let Some(sec) = cli_timeout_secs {
        Some(sec)
    } else if let Some(raw) = env
        .get("PDD_MAINTENANCE_TIMEOUT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        match raw.parse::<f64>() {
            Ok(v) if v.is_finite() && v >= 0.0 => Some(v.round() as u64),
            _ => {
                return Err((
                    2,
                    "PDD_MAINTENANCE_TIMEOUT must be a non-negative number of seconds.".to_string(),
                ));
            }
        }
    } else {
        None
    };
    if fail_fast {
        return Ok((true, Some(0)));
    }
    Ok((false, timeout_secs))
}

const MIN_MAINTENANCE_POLL_SECS: u64 = 5;
const MAX_MAINTENANCE_POLL_SECS: u64 = 60;

#[derive(Debug, Clone)]
pub struct CapacityCheckError {
    pub exit_code: i32,
    pub code: String,
    pub message: String,
    pub maintenance: Option<MaintenanceDetails>,
}

/// Compute the sleep duration before re-checking maintenance, honoring `retry_after_secs`
/// (and `until` remaining time) with a production floor of 5s and cap of 60s matching
/// `@promptdriven/runtime-client@2.0.1`, while allowing tests to inject a fast `poll_ms_override`.
pub fn compute_maintenance_poll_delay(
    retry_after_secs: Option<u64>,
    until: Option<&str>,
    poll_ms_override: Option<u64>,
) -> Duration {
    if let Some(ms) = poll_ms_override {
        return Duration::from_millis(ms.clamp(10, MAX_MAINTENANCE_POLL_SECS * 1000));
    }
    let secs = retry_after_secs
        .filter(|&s| s > 0)
        .or_else(|| {
            until.and_then(parse_iso_timestamp_utc).map(|dt| {
                let diff = (dt - chrono::Utc::now()).num_seconds();
                if diff > 0 {
                    diff as u64
                } else {
                    MIN_MAINTENANCE_POLL_SECS
                }
            })
        })
        .unwrap_or(MIN_MAINTENANCE_POLL_SECS)
        .clamp(MIN_MAINTENANCE_POLL_SECS, MAX_MAINTENANCE_POLL_SECS);
    Duration::from_secs(secs)
}

pub fn format_maintenance_timeout_message(
    fail_fast: bool,
    maintenance_timeout_secs: Option<u64>,
    kind: &str,
    retryable: bool,
) -> String {
    let prefix = if fail_fast {
        "Stopped immediately (--fail-fast) because the interpreter is in maintenance.".to_string()
    } else if let Some(sec) = maintenance_timeout_secs {
        format!(
            "Stopped waiting at --maintenance-timeout {sec} s because the interpreter is in maintenance."
        )
    } else {
        "Stopped waiting because the interpreter stayed in maintenance.".to_string()
    };
    let tail = if kind == "try" {
        "No new Try was sent."
    } else if retryable {
        "No checks ran for this attempt. Retry this batch later."
    } else {
        "No checks ran. Run the same pdd command again later."
    };
    format!("{prefix} {tail}")
}

#[derive(Debug, Clone)]
pub struct MaintenancePolicyState {
    pub fail_fast: bool,
    pub maintenance_timeout_secs: Option<u64>,
    pub deadline: Option<Instant>,
    pub poll_ms_override: Option<u64>,
    noticed_key: Option<String>,
}

impl MaintenancePolicyState {
    pub fn new(
        fail_fast: bool,
        maintenance_timeout_secs: Option<u64>,
        poll_ms_override: Option<u64>,
    ) -> Self {
        let deadline = maintenance_timeout_secs.map(|s| Instant::now() + Duration::from_secs(s));
        Self {
            fail_fast,
            maintenance_timeout_secs,
            deadline,
            poll_ms_override,
            noticed_key: None,
        }
    }

    pub fn from_env(
        cli_fail_fast: bool,
        cli_timeout_secs: Option<u64>,
        poll_ms_override: Option<u64>,
        env: &BTreeMap<String, String>,
    ) -> Result<Self, (i32, String)> {
        let (fail_fast, timeout_secs) =
            resolve_maintenance_policy(cli_fail_fast, cli_timeout_secs, env)?;
        let env_poll_override = poll_ms_override.or_else(|| {
            env.get("PDD_MAINTENANCE_POLL_MS")
                .and_then(|v| v.trim().parse::<u64>().ok())
                .filter(|&ms| ms > 0)
        });
        Ok(Self::new(fail_fast, timeout_secs, env_poll_override))
    }

    fn notice_stderr(&mut self, details: &MaintenanceDetails) {
        let reason = details
            .reason
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .unwrap_or("maintenance");
        let until_raw = details.until.as_deref().unwrap_or("");
        let key = format!("{until_raw}\0{reason}");
        if self.noticed_key.as_deref() == Some(key.as_str()) {
            return;
        }
        self.noticed_key = Some(key);
        let until_part = if until_raw.is_empty() {
            String::new()
        } else {
            format!(" until {until_raw}")
        };
        let action = if self.fail_fast {
            "Failing fast (--fail-fast).".to_string()
        } else if let Some(sec) = self.maintenance_timeout_secs {
            format!(
                "pdd waits up to {sec} s (--maintenance-timeout), then stops if maintenance continues."
            )
        } else {
            "pdd waits, then continues.".to_string()
        };
        write_stderr_safe(&format!(
            "The interpreter is in maintenance{until_part} ({reason}). {action}\n"
        ));
    }

    /// Decide whether to sleep before retrying or abort immediately with a structured
    /// `maintenance-timeout` error. Returns `Ok(sleep_duration)` so callers can sleep
    /// without holding any shared mutex.
    pub fn plan_wait_or_abort(
        &mut self,
        details: &MaintenanceDetails,
        kind: &str,
        retryable: bool,
        overall_deadline: Option<Instant>,
    ) -> Result<Duration, CapacityCheckError> {
        self.notice_stderr(details);
        if self.fail_fast {
            return Err(CapacityCheckError {
                exit_code: 5,
                code: "maintenance-timeout".to_string(),
                message: format_maintenance_timeout_message(true, Some(0), kind, retryable),
                maintenance: Some(details.clone()),
            });
        }
        let now = Instant::now();
        let effective_end = match (self.deadline, overall_deadline) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        if let Some(end) = effective_end {
            if now >= end {
                return Err(CapacityCheckError {
                    exit_code: 5,
                    code: "maintenance-timeout".to_string(),
                    message: format_maintenance_timeout_message(
                        false,
                        self.maintenance_timeout_secs,
                        kind,
                        retryable,
                    ),
                    maintenance: Some(details.clone()),
                });
            }
            let delay = compute_maintenance_poll_delay(
                details.retry_after_secs,
                details.until.as_deref(),
                self.poll_ms_override,
            );
            return Ok(end.saturating_duration_since(now).min(delay));
        }
        Ok(compute_maintenance_poll_delay(
            details.retry_after_secs,
            details.until.as_deref(),
            self.poll_ms_override,
        ))
    }

    pub fn wait_or_abort(
        &mut self,
        details: &MaintenanceDetails,
        kind: &str,
        retryable: bool,
        overall_deadline: Option<Instant>,
    ) -> Result<(), CapacityCheckError> {
        let sleep_dur = self.plan_wait_or_abort(details, kind, retryable, overall_deadline)?;
        if !sleep_dur.is_zero() {
            std::thread::sleep(sleep_dur);
        }
        Ok(())
    }
}

pub fn check_capacity_with_maintenance(
    client: &RuntimeClient,
    maint: &mut MaintenancePolicyState,
    kind: &str,
    overall_deadline: Option<Instant>,
) -> Result<(Option<CapacityInfo>, bool), CapacityCheckError> {
    loop {
        match client.check_capacity() {
            Ok(Some(cap)) if cap.maintenance || !cap.ok => {
                let details = cap.maintenance_details();
                maint.wait_or_abort(&details, kind, false, overall_deadline)?;
            }
            Ok(Some(cap)) => return Ok((Some(cap), true)),
            Ok(None) => return Ok((None, false)),
            Err(e) => {
                return Err(CapacityCheckError {
                    exit_code: e.exit_code(),
                    code: e.code().to_string(),
                    message: e.message().to_string(),
                    maintenance: None,
                });
            }
        }
    }
}

/// Extended options for `0.1.54` `pdd test` ergonomics & owner-local execution (`#3720`, `#3687`).
/// Keeps `CheckOptions` backwards-compatible for existing callers.
#[derive(Debug, Clone, Default)]
pub struct CheckOptionsExt {
    pub base: CheckOptions,
    pub retry_unresolved: Option<String>,
    pub live_local: LiveLocalOptions,
    pub skip_auto_reconcile: bool,
    pub suppress_stdout: bool,
}

pub fn run_check(
    cwd: &Path,
    words: &[String],
    opts: &CheckOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let ext = CheckOptionsExt {
        base: opts.clone(),
        retry_unresolved: None,
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: false,
        suppress_stdout: false,
    };
    run_check_ext(cwd, words, &ext, env)
}

pub fn run_check_ext(
    cwd: &Path,
    words: &[String],
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
) -> i32 {
    let opts = &ext.base;
    if opts.emit_v1 && opts.bind_criteria {
        write_stderr_safe("Use either --emit-v1 or --bind-criteria, not both.\n");
        return 2;
    }
    if opts.write && !opts.emit_v1 {
        write_stderr_safe("--write is only accepted with pdd lint --emit-v1.\n");
        return 2;
    }
    if opts.emit_v1 {
        return run_emit_v1(cwd, words, opts.write, opts.json);
    }
    if opts.bind_criteria {
        return run_bind_criteria(cwd, words, opts.json);
    }

    let has_live_forbidden = opts.read.is_some()
        || opts.retry.is_some()
        || ext.retry_unresolved.is_some()
        || opts.reconcile.is_some()
        || opts.reconcile_stale
        || opts.files
        || opts.explain_bindings
        || opts.lint_only
        || opts.local_only;
    let live_local_enabled =
        match validate_live_local_cli_options(&ext.live_local, "check", has_live_forbidden) {
            Ok(v) => v,
            Err((code, msg)) => {
                write_stderr_safe(&format!("{msg}\n"));
                return code;
            }
        };

    if let Some(code) = validate_check_mode_mix(opts, words) {
        return code;
    }

    if opts.affected
        && opts.files
        && (opts.last_failed
            || !words.is_empty()
            || opts.fresh
            || opts.retry.is_some()
            || opts.read.is_some()
            || opts.reconcile.is_some()
            || opts.reconcile_stale
            || ext.retry_unresolved.is_some())
    {
        write_stderr_safe("This mix of options does not work together. Run pdd test --help.\n");
        return 2;
    }

    let Some(root) = git_root(cwd) else {
        write_stderr_safe("No Git project root is available.\n");
        return 2;
    };
    let real_root = fs::canonicalize(&root).unwrap_or(root);

    // Handle `--retry-unresolved <BATCH>` (#3720).
    if let Some(ref raw_batch) = ext.retry_unresolved {
        if !words.is_empty()
            || opts.read.is_some()
            || opts.retry.is_some()
            || opts.reconcile.is_some()
            || opts.reconcile_stale
            || opts.files
            || opts.explain_bindings
            || opts.lint_only
            || opts.local_only
            || opts.affected
        {
            write_stderr_safe(
                "Use pdd test --retry-unresolved BATCH [--json] [--details] [--timeout MIN] [--batch-timeout MIN] [--max-calls N] [--max-total-calls N] [--no-restart-replacement] [--fresh] [--cache-clear] without Story operands or conflicting modes.\n",
            );
            return 2;
        }
        return run_retry_unresolved_mode(&real_root, raw_batch.trim(), ext, env);
    }

    if let Some(ref target) = opts.reconcile {
        if !words.is_empty() {
            write_stderr_safe(
                "Use pdd test --reconcile REQUEST_ID|BATCH [--json] without other options or Stories.\n",
            );
            return 2;
        }
        return run_reconcile_mode(&real_root, target, opts.json, env);
    }
    if opts.reconcile_stale {
        if !words.is_empty() {
            write_stderr_safe(
                "Use pdd test --reconcile-stale [--json] without other options or Stories.\n",
            );
            return 2;
        }
        return run_reconcile_stale_mode(&real_root, opts.json, env);
    }
    if opts.cache_clear {
        if let Err(err) = clear_test_cache(&real_root) {
            write_stderr_safe(&format!("Failed to clear test cache: {err}\n"));
            return 1;
        }
        if words.is_empty() && !opts.affected && !opts.last_failed && opts.journeys.is_none() {
            let _ = write_stdout_epipe_safe("Cleared local prompt test cache.\n");
            return 0;
        }
    }
    if opts.explain_bindings {
        let found = match discover_project(&real_root, words.is_empty()) {
            Ok(f) => f,
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.message()));
                return e.exit_code();
            }
        };
        let norm_words = normalize_selection_words(words, cwd, &real_root, &found);
        let sel = select_tests(&found, &norm_words);
        if !sel.unknown().is_empty() || !sel.untested().is_empty() {
            let mut bad = sel.unknown().to_vec();
            bad.extend_from_slice(sel.untested());
            write_stderr_safe(&format!("No selected Story tests: {}\n", bad.join(", ")));
            return 2;
        }
        if sel.selected().is_empty() {
            write_stderr_safe(&format!("{NO_TESTS}\n"));
            return 2;
        }
        for test in sel.selected() {
            if let Some(err) = test.error() {
                write_stderr_safe(&format!("{}: {err}\n", test.path()));
                return 4;
            }
            if let Some(refusal) = test.short_refusal() {
                write_stderr_safe(&format!(
                    "{}: {}: {}\n",
                    test.path(),
                    refusal.section(),
                    refusal.message()
                ));
                return 4;
            }
        }
        let (report, code) = build_explain_bindings_plans(&real_root, &found, sel.selected());
        if opts.json {
            let _ = write_stdout_epipe_safe(&format!(
                "{}\n",
                serde_json::to_string(&report).unwrap_or_default()
            ));
        } else {
            let lines: Vec<String> = report.plans.iter().flat_map(binding_plan_lines).collect();
            let _ = write_stdout_epipe_safe(&format!("{}\n", lines.join("\n")));
        }
        return code;
    }
    if let Some(ref read_opt) = opts.read {
        let target = read_opt
            .as_deref()
            .or_else(|| words.first().map(String::as_str));
        return run_read_mode(&real_root, target, opts, env);
    }
    if opts.lint_only && opts.local_only {
        return run_local_scenario_lint(&real_root, cwd, words, opts.json);
    }

    let found = match discover_project(&real_root, words.is_empty()) {
        Ok(f) => f,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };

    let state_dir = match resolve_runtime_state_dir(env, Some(&real_root), true, false) {
        Ok(d) => d,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };

    // Offline `--affected --files [--app-map PATH] [--json]` (#3720).
    if opts.affected && opts.files {
        if !words.is_empty() {
            write_stderr_safe(
                "Use pdd test --affected --files [--app-map PATH] [--json] without Story operands or other options.\n",
            );
            return 2;
        }
        if found.tests().is_empty() {
            write_stderr_safe(&format!("{NO_TESTS}\n"));
            return 2;
        }
        let affected = select_affected_stories(&real_root, &found);
        let affected_test_paths: Vec<String> =
            affected.iter().map(|t| t.path().to_string()).collect();
        // Preserve exact selection order (matching `runtime-check-plan.mjs:138-143`, P0-09).
        let mut affected_stories: Vec<String> = Vec::new();
        let mut affected_story_set: HashSet<String> = HashSet::new();
        for t in &affected {
            if let Some(sp) = t.story_path() {
                if affected_story_set.insert(sp.to_string()) {
                    affected_stories.push(sp.to_string());
                }
            }
        }
        let mut omitted_stories: Vec<String> = Vec::new();
        let mut omitted_story_set: HashSet<String> = HashSet::new();
        for t in found.tests() {
            if let Some(sp) = t.story_path() {
                if !affected_story_set.contains(sp) && omitted_story_set.insert(sp.to_string()) {
                    omitted_stories.push(sp.to_string());
                }
            }
        }
        return run_files_preview(
            &real_root,
            &found,
            &affected,
            opts.app_map.as_deref(),
            true,
            Some((&affected_test_paths, &affected_stories, &omitted_stories)),
            opts.json,
        );
    }

    let norm_words = normalize_selection_words(words, cwd, &real_root, &found);
    let explicit_scenario_paths: Vec<String> = norm_words
        .iter()
        .map(|w| w.trim_start_matches("./").to_string())
        .filter(|w| w.ends_with(".json") && found.tests().iter().any(|t| t.path() == w))
        .collect();

    let selected_tests: Vec<MatchedTest> = if let Some(ref retry_batch) = opts.retry {
        let prev = match load_batch(&state_dir, retry_batch) {
            Ok(b) => b,
            Err(msg) => {
                write_stderr_safe(&format!("{msg}\n"));
                return 2;
            }
        };
        if !prev.root.is_empty() {
            let rec_root = std::fs::canonicalize(Path::new(&prev.root))
                .unwrap_or_else(|_| Path::new(&prev.root).to_path_buf());
            if rec_root != real_root {
                write_stderr_safe(&format!(
                    "Batch {retry_batch} belongs to a different repository ({}).\n",
                    prev.root
                ));
                return 2;
            }
        }
        if let Some(code) = verify_batch_owner(prev.login.as_deref(), env) {
            return code;
        }
        let all_prev_paths: HashSet<String> = prev.rows.iter().map(|r| r.test.clone()).collect();
        let prev_tests: Vec<MatchedTest> = found
            .tests()
            .iter()
            .filter(|t| all_prev_paths.contains(t.path()))
            .cloned()
            .collect();
        let mut preflight_errs = Vec::new();
        for t in &prev_tests {
            let (refs, _) =
                pdd_core::discovery::preflight_test_problems_with_options(&found, t, true, false);
            for r in refs {
                preflight_errs.push(r.message().to_string());
            }
        }
        if !preflight_errs.is_empty() {
            if opts.json {
                let payload = serde_json::json!({
                    "schema_version": "pdd.check.v1",
                    "batch": retry_batch,
                    "exit_code": 4,
                    "rows": [],
                    "problems": preflight_errs,
                });
                let _ = write_stdout_epipe_safe(&format!(
                    "{}\n",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                ));
            } else {
                for msg in &preflight_errs {
                    write_stderr_safe(&format!("{msg}\n"));
                }
            }
            return 4;
        }
        let failed_paths: HashSet<String> = prev
            .rows
            .iter()
            .filter(|r| r.state != "passed")
            .map(|r| r.test.clone())
            .collect();
        if failed_paths.is_empty() {
            if opts.json {
                let raw = if let Some(saved) = load_batch_summary(&state_dir, retry_batch) {
                    serde_json::to_string(&saved).unwrap_or_else(|_| {
                        let first_url = prev.rows.iter().find_map(|r| r.report_url.as_deref());
                        render_json(&prev.rows, Some(retry_batch), first_url, &[])
                    })
                } else {
                    let first_url = prev.rows.iter().find_map(|r| r.report_url.as_deref());
                    render_json(&prev.rows, Some(retry_batch), first_url, &[])
                };
                let with_u = uncited::attach_uncited_to_json(&raw, 0, &state_dir, &real_root);
                let _ = write_stdout_epipe_safe(&format!("{with_u}\n"));
            } else {
                let first_url = prev.rows.iter().find_map(|r| r.report_url.as_deref());
                let base_text =
                    render_text(&prev.rows, Some(retry_batch), first_url, opts.details, &[]);
                let out_text = uncited::append_uncited_to_text(
                    &base_text,
                    0,
                    &state_dir,
                    retry_batch,
                    &real_root,
                    opts.details,
                );
                let _ = write_stdout_epipe_safe(&out_text);
            }
            return 0;
        }
        found
            .tests()
            .iter()
            .filter(|t| failed_paths.contains(t.path()))
            .cloned()
            .collect()
    } else if opts.last_failed {
        let lf = read_last_failed(&real_root);
        if lf.is_empty() {
            let _ = write_stdout_epipe_safe("No previously failed Story tests recorded.\n");
            return 0;
        }
        let lf_set: HashSet<String> = lf.into_iter().collect();
        found
            .tests()
            .iter()
            .filter(|t| lf_set.contains(t.path()))
            .cloned()
            .collect()
    } else if let Some(ref j_sel) = opts.journeys {
        if words.len() > 1
            || opts.read.is_some()
            || opts.retry.is_some()
            || opts.reconcile.is_some()
            || opts.reconcile_stale
        {
            write_stderr_safe("Use pdd test --journeys [JOURNEY] with normal test options.\n");
            return 2;
        }
        let journey_arg = j_sel
            .as_deref()
            .or_else(|| words.first().map(String::as_str));
        match select_journeys_checked(found.tests(), journey_arg) {
            Ok(chosen) if !chosen.is_empty() => chosen,
            Ok(_) => {
                write_stderr_safe("No root product journeys found.\n");
                return 2;
            }
            Err(msg) => {
                write_stderr_safe(&format!("{msg}\n"));
                return 2;
            }
        }
    } else if opts.affected {
        let affected = select_affected_stories(&real_root, &found);
        if affected.is_empty() && !opts.files {
            // Matches JS conservative selection: when no changed prompt/story/test paths are
            // detected in `--affected` check mode, select all repo Story tests conservatively.
            select_tests(&found, &[]).selected().to_vec()
        } else {
            affected
        }
    } else {
        let prompt_args = opts.lint_only
            && !norm_words.is_empty()
            && norm_words
                .iter()
                .all(|w| w.ends_with(".prompt.md") && found.visible_set().contains(w));
        if prompt_args {
            let mut findings: Vec<Value> = Vec::new();
            for p_path in &norm_words {
                if let Ok(pr) = pdd_core::discovery::read_prompt(
                    &real_root,
                    found.visible_set(),
                    p_path,
                    found.workspace(),
                ) {
                    if pr.error() == Some("interface-missing") {
                        continue;
                    }
                    if let Some(refusal) = pdd_core::discovery::prompt_refusal(&pr, "interface") {
                        findings.push(serde_json::json!({
                            "code": refusal.code(),
                            "path": p_path,
                            "message": refusal.message(),
                        }));
                    } else if let Some(iface) = pr.interface_obj() {
                        for prob in pdd_core::discovery::interface_schema_problems(
                            iface,
                            pr.raw_interface_json(),
                        ) {
                            findings.push(serde_json::json!({
                                "code": prob.code,
                                "path": p_path,
                                "pointer": prob.pointer,
                                "message": prob.rule,
                            }));
                        }
                    }
                }
            }
            if !findings.is_empty() {
                let summary = "Lint refused Runtime interfaces. 0 AI calls. No files were sent.";
                if opts.json {
                    let payload = serde_json::json!({
                        "repo": real_root.to_string_lossy(),
                        "exit_code": 4,
                        "lint_state": "refused",
                        "problems": findings,
                        "rows": [],
                        "warnings": [],
                        "summary_line": summary,
                    });
                    let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
                } else {
                    for f in &findings {
                        let code = f.get("code").and_then(Value::as_str).unwrap_or("error");
                        let msg = f.get("message").and_then(Value::as_str).unwrap_or("");
                        let _ = write_stdout_epipe_safe(&format!("{code}: {msg}\n"));
                    }
                    let _ = write_stdout_epipe_safe(&format!("{summary}\n"));
                }
                return 4;
            }
            let summary = format!(
                "Lint: checked {} prompt {}. 0 AI calls. No checks were sent.",
                norm_words.len(),
                if norm_words.len() == 1 {
                    "file"
                } else {
                    "files"
                }
            );
            if opts.json {
                let payload = serde_json::json!({
                    "repo": real_root.to_string_lossy(),
                    "exit_code": 0,
                    "lint_state": "passed",
                    "problems": [],
                    "rows": [],
                    "warnings": [],
                    "summary_line": summary,
                });
                let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
            } else {
                let _ = write_stdout_epipe_safe(&format!("{summary}\n"));
            }
            return 0;
        }
        let sel = select_tests(&found, &norm_words);
        if !sel.unknown().is_empty() || !sel.untested().is_empty() {
            let mut bad = sel.unknown().to_vec();
            bad.extend_from_slice(sel.untested());
            write_stderr_safe(&format!("No selected Story tests: {}\n", bad.join(", ")));
            return 2;
        }
        if sel.selected().is_empty() {
            write_stderr_safe(&format!("{NO_TESTS}\n"));
            return 2;
        }
        sel.selected().to_vec()
    };

    if opts.files {
        if selected_tests.is_empty() {
            write_stderr_safe(&format!("{NO_TESTS}\n"));
            return 2;
        }
        return run_files_preview(
            &real_root,
            &found,
            &selected_tests,
            opts.app_map.as_deref(),
            words.is_empty(),
            None,
            opts.json,
        );
    }

    if selected_tests.is_empty() {
        if opts.affected {
            let msg = "No Story tests are affected by current changes.\n";
            if opts.json {
                let _ = write_stdout_epipe_safe(&render_json(&[], None, None, &[]));
            } else {
                let _ = write_stdout_epipe_safe(msg);
            }
            return 0;
        }
        write_stderr_safe(&format!("{NO_TESTS}\n"));
        return 2;
    }

    if let Some(inv) = find_inverted_native_only_story(&real_root, &found, &selected_tests) {
        write_stderr_safe(&format!(
            "Advisory [inverted-native-only-dependency]: Story test {} enters checkable prompt {}, which links kind: native-only prompt {} under ## Dependencies. Invert the dependency so {} depends on {} and inject a <port>.<op> port.\n",
            inv.test, inv.entry_path, inv.native_only_path, inv.native_only_path, inv.entry_path
        ));
    }

    // Refuse invalid tests locally before sending anything to the interpreter.
    for test in &selected_tests {
        if let Some(err) = test.error() {
            write_stderr_safe(&format!("{}: {err}\n", test.path()));
            return 4;
        }
        if let Some(refusal) = test.short_refusal() {
            write_stderr_safe(&format!(
                "{}: {}: {}\n",
                test.path(),
                refusal.section(),
                refusal.message()
            ));
            return 4;
        }
    }

    let eligible_targeted_slices = if !opts.lint_only && !opts.affected && opts.journeys.is_none() {
        compute_eligible_targeted_slices(&found, &explicit_scenario_paths, &selected_tests)
    } else {
        HashMap::new()
    };

    let test_paths: Vec<String> = selected_tests
        .iter()
        .map(|t| t.path().to_string())
        .collect();
    let captured = match capture_source(
        &real_root,
        &CaptureSourceOptions {
            tests: Some(&test_paths),
            extra_paths: &[],
            extra_files: &[],
            app_map: opts.app_map.as_deref(),
            exclude_fixture_projects: words.is_empty(),
        },
    ) {
        Ok(c) => c,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };

    // Prepare & validate owner-local manifest if `--live-local` is active.
    let compiled_live_manifest: Option<Value> = if live_local_enabled {
        let mpath_raw = ext.live_local.command_manifest.as_deref().unwrap_or("");
        let mpath = if Path::new(mpath_raw).is_absolute() {
            std::path::PathBuf::from(mpath_raw)
        } else {
            cwd.join(mpath_raw)
        };
        let uploaded_paths: Vec<String> = captured
            .sources()
            .iter()
            .map(|f| f.path().to_string())
            .collect();
        if manifest_is_in_source(&mpath, &real_root, &uploaded_paths) {
            write_stderr_safe("live-local-manifest-in-source\n");
            return 2;
        }
        let raw_text = match fs::read_to_string(&mpath) {
            Ok(t) => t,
            Err(_) => {
                write_stderr_safe("live-local-manifest-invalid\n");
                return 2;
            }
        };
        let raw_val = match parse_local_json(&raw_text, "live-local-manifest-invalid") {
            Ok(v) => v,
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.code()));
                return 2;
            }
        };
        let sim_resources = collect_captured_simulated_resources(&captured);
        match compile_local_manifest(&raw_val, &sim_resources) {
            Ok(compiled) => Some(compiled),
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.code()));
                return 2;
            }
        }
    } else {
        None
    };

    if !opts.lint_only && !selected_tests.is_empty() {
        let plan_sources: Vec<(String, String)> = captured
            .sources()
            .iter()
            .map(|s| {
                (
                    s.path().to_string(),
                    String::from_utf8_lossy(s.bytes()).into_owned(),
                )
            })
            .collect();
        for plan_line in format_check_plan_lines(
            &selected_tests,
            &plan_sources,
            opts.max_calls,
            opts.max_total_calls,
            !words.is_empty(),
        ) {
            write_stderr_safe(&format!("{plan_line}\n"));
        }
    }

    let client = match RuntimeClient::from_env(env) {
        Ok(c) => c,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            if opts.json && !opts.lint_only && e.code() == "auth-required" {
                let payload = serde_json::json!({
                    "batch": Value::Null,
                    "exit_code": 5,
                    "lint_state": "not run",
                    "overall": "not_run",
                    "message": e.message(),
                    "rows": [],
                    "problems": [],
                    "warnings": captured.warnings(),
                });
                let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
                return 5;
            }
            return e.exit_code();
        }
    };

    let mut maint_state = match MaintenancePolicyState::from_env(
        opts.fail_fast,
        opts.maintenance_timeout_secs,
        opts.poll_ms,
        env,
    ) {
        Ok(v) => v,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };

    // Capacity / maintenance & feature negotiation check.
    let (capacity_info, capacity_definitive): (Option<CapacityInfo>, bool) =
        match check_capacity_with_maintenance(
            &client,
            &mut maint_state,
            if opts.lint_only { "lint" } else { "check" },
            None,
        ) {
            Ok(pair) => pair,
            Err(err) => {
                if err.maintenance.is_some() || err.code == "maintenance-timeout" {
                    return emit_maintenance_runtime_outcome(
                        &selected_tests,
                        opts.max_calls,
                        opts.lint_only,
                        opts.json,
                        &err.code,
                        &err.message,
                        err.maintenance.as_ref(),
                        captured.warnings(),
                    );
                }
                if opts.json && err.exit_code == 5 && err.message.contains("Could not reach") {
                    return emit_unreachable_runtime_outcome(
                        &selected_tests,
                        opts.max_calls,
                        opts.json,
                        "transport-error",
                        &err.message,
                        captured.warnings(),
                    );
                }
                write_stderr_safe(&format!("{}\n", err.message));
                return err.exit_code;
            }
        };

    let live_wait_ms = if live_local_enabled {
        match LocalCommandBridge::check_capacity_support(capacity_info.as_ref(), "check") {
            Ok(w) => w,
            Err((code, msg)) => {
                write_stderr_safe(&format!("{msg}\n"));
                return code;
            }
        }
    } else {
        0
    };

    // Automatic stale reservation reconciliation before dispatching new checks (#3720).
    if !opts.lint_only && !ext.skip_auto_reconcile && !live_local_enabled {
        let _ = auto_reconcile_stale_if_needed(&client, &state_dir, &real_root, None, env);
    }

    let supports_lint_tests = capacity_has_feature(capacity_info.as_ref(), "lint-tests");
    let supports_lint_preflight =
        capacity_has_feature(capacity_info.as_ref(), "lint-call-preflight");
    let supports_blob_sync = capacity_has_feature(capacity_info.as_ref(), "blob-sync-v1");
    let supports_source_upload = capacity_has_feature(capacity_info.as_ref(), "source-upload-v1");
    let supports_clause_citations =
        capacity_has_feature(capacity_info.as_ref(), "clause-citations-v1");
    let supports_wait_prefer =
        !capacity_definitive || capacity_has_feature(capacity_info.as_ref(), "wait-prefer-v1");
    let supports_sse_events = capacity_has_feature(capacity_info.as_ref(), "sse-stream-v1");

    let host_key = host_key_for_origin(client.origin());
    let batch_id = generate_batch_id();
    let mut slot = acquire_slot(
        &state_dir,
        &host_key,
        if opts.lint_only { "lint" } else { "check" },
        Some(&batch_id),
    );

    // Preliminary remote lint (cached for 10 min on `pdd test`, always fresh on `pdd lint --remote`).
    let lint_cache_key = format!(
        "{}\0{}\0{}\0{}",
        client.origin(),
        captured.sha256(),
        CLIENT_VERSION,
        test_paths.join(",")
    );
    let need_lint =
        opts.lint_only || opts.fresh || read_cached_lint(&state_dir, &lint_cache_key).is_none();
    let mut lint_job_doc: Option<Value> = None;

    if need_lint {
        if opts.lint_only && opts.max_calls.is_some() && !supports_lint_preflight {
            write_stderr_safe(
                "The PDD interpreter does not support selected-cap call preflight. No lint or checks were sent.\n",
            );
            return 4;
        }
        // Exact closed-schema `/v1/lint` payload (NO `client_version`!).
        let mut req_obj = Map::new();
        req_obj.insert(
            "source_sha256".to_string(),
            Value::String(captured.sha256().to_string()),
        );
        req_obj.insert("complete".to_string(), Value::Bool(true));
        if supports_lint_tests {
            let mut sorted_tests = test_paths.clone();
            sorted_tests.sort();
            req_obj.insert(
                "tests".to_string(),
                Value::Array(sorted_tests.into_iter().map(Value::String).collect()),
            );
            let mut maps = BTreeSet::new();
            if let Some(ref am) = opts.app_map {
                maps.insert(am.clone());
            }
            for src in captured.sources() {
                if test_paths.iter().any(|tp| tp == src.path()) {
                    if let Ok(doc) = serde_json::from_slice::<Value>(src.bytes()) {
                        for m in doc
                            .get("app_maps")
                            .and_then(Value::as_array)
                            .into_iter()
                            .flatten()
                        {
                            if let Some(mp) = m.as_str() {
                                maps.insert(mp.to_string());
                            }
                        }
                    }
                }
            }
            req_obj.insert(
                "app_maps".to_string(),
                Value::Array(maps.into_iter().map(Value::String).collect()),
            );
        }
        append_source_provenance(&mut req_obj, capacity_info.as_ref(), &captured);
        if opts.lint_only {
            if let Some(mc) = opts.max_calls {
                req_obj.insert("max_calls".to_string(), Value::Number(mc.into()));
            }
        }
        req_obj.insert("lazy_interfaces".to_string(), Value::Bool(true));

        let timeout = Duration::from_secs(opts.timeout_secs.unwrap_or(DEFAULT_CHECK_TIMEOUT_SECS));
        let deadline = Instant::now() + timeout;
        let (req_id, reply) = loop {
            let attempt_id = Uuid::new_v4().to_string();
            if let Some(ref mut sg) = slot {
                sg.record_request_id(&attempt_id);
            }
            req_obj.insert("requestId".to_string(), Value::String(attempt_id.clone()));
            let req_body = Value::Object(req_obj.clone());
            let r = match client.post_job_synced(
                &MultipartJobRequest {
                    command: "lint",
                    request_id: &attempt_id,
                    request_json: &req_body,
                    tar_bytes: captured.tar_bytes(),
                    prefer_wait_secs: supports_wait_prefer.then_some(25),
                    accept_sse: true,
                },
                supports_blob_sync.then_some(captured.sources()),
                supports_source_upload,
                !supports_blob_sync,
                |_| {},
            ) {
                Ok(r) => r,
                Err(e) => {
                    if e.code() == "transport-error" {
                        return emit_unreachable_runtime_outcome(
                            &selected_tests,
                            opts.max_calls,
                            opts.json,
                            e.code(),
                            e.message(),
                            captured.warnings(),
                        );
                    }
                    write_stderr_safe(&format!("{}\n", normalize_runtime_hints(e.message(), true)));
                    return e.exit_code();
                }
            };
            if let Some(maint) = extract_post_maintenance(&r) {
                if let Err(err) = maint_state.wait_or_abort(&maint, "lint", false, Some(deadline)) {
                    return emit_maintenance_runtime_outcome(
                        &selected_tests,
                        opts.max_calls,
                        opts.lint_only,
                        opts.json,
                        &err.code,
                        &err.message,
                        err.maintenance.as_ref(),
                        captured.warnings(),
                    );
                }
                continue;
            }
            break (attempt_id, r);
        };
        let job = match client.wait_for_run_reply(
            &req_id,
            "lint",
            &reply,
            WaitRunOptions {
                deadline: Some(deadline),
                poll_ms: opts.poll_ms,
                use_wait_prefer: supports_wait_prefer,
                use_sse_events: supports_sse_events,
            },
            |_, _| {},
        ) {
            Ok(doc) => doc,
            Err(e) => {
                if let Some(ref mut sg) = slot {
                    sg.keep_uncertain();
                }
                write_stderr_safe(&format!("{}\n", normalize_runtime_hints(e.message(), true)));
                return e.exit_code();
            }
        };
        let _ = save_run_receipt(&state_dir, &batch_id, &req_id, &job);

        let fail_closed = lint_fail_closed(&job, &[], None);
        let state = job
            .get("state")
            .and_then(Value::as_str)
            .unwrap_or("unknown");
        if state == "passed" && fail_closed.is_none() {
            write_cached_lint(
                &state_dir,
                &CachedLintReceipt {
                    key: lint_cache_key,
                    source_sha256: captured.sha256().to_string(),
                    engine_sha: job
                        .get("engine_sha")
                        .and_then(Value::as_str)
                        .map(String::from),
                    report_url: job
                        .get("report_url")
                        .and_then(Value::as_str)
                        .map(String::from),
                    cached_at_secs: now_epoch_secs(),
                },
            );
        }
        if opts.lint_only || state != "passed" || fail_closed.is_some() {
            return render_remote_lint_outcome_with_cap(
                &real_root,
                &found,
                &selected_tests,
                &captured,
                &batch_id,
                &job,
                opts.max_calls,
                opts.json,
            );
        }
        lint_job_doc = Some(job);
    }

    let use_pass_cache = !opts.fresh && !ci_disables_cache(env) && !live_local_enabled;
    let single_attempt = opts.no_restart_replacement || live_local_enabled;
    let batch_deadline = Instant::now()
        + Duration::from_secs(
            opts.batch_timeout_secs
                .unwrap_or(DEFAULT_BATCH_TIMEOUT_SECS),
        );
    let per_test_timeout =
        Duration::from_secs(opts.timeout_secs.unwrap_or(DEFAULT_CHECK_TIMEOUT_SECS));

    let clause_index = index_clause_table(captured.clauses());
    let clause_table_json: Option<Value> =
        if supports_clause_citations && !captured.clauses().is_empty() {
            serde_json::to_value(captured.clauses()).ok()
        } else {
            None
        };
    let saved_clauses: Option<Vec<Value>> = (!captured.clauses().is_empty())
        .then(|| {
            captured
                .clauses()
                .iter()
                .filter_map(|c| serde_json::to_value(c).ok())
                .collect::<Vec<_>>()
        })
        .filter(|v| !v.is_empty());

    let current_engine_sha = capacity_info.as_ref().and_then(|c| c.engine_sha.as_deref());
    let slot_mutex = std::sync::Mutex::new(slot);

    // Precompute per-Story source footprints, caps, and local pass-cache hits before dispatch.
    // `#3746`: omit client-side default `max_calls` when `--max-calls` is unspecified so
    // prompt-runtime owns the cap.
    let mut story_footprints: Vec<String> = Vec::with_capacity(selected_tests.len());
    let mut story_caps: Vec<Option<u64>> = Vec::with_capacity(selected_tests.len());
    let mut story_cacheable: Vec<bool> = Vec::with_capacity(selected_tests.len());
    let mut story_targeted: Vec<bool> = Vec::with_capacity(selected_tests.len());
    let mut rows_slots: Vec<Option<BatchRow>> = vec![None; selected_tests.len()];
    let mut uncached_indices: Vec<usize> = Vec::new();

    for (idx, test) in selected_tests.iter().enumerate() {
        let cap = opts.max_calls;
        // `#3703`: Only treat as a partial targeted slice when sibling scenario files exist for the
        // same Story (NEVER disable caching when targeting a Story's sole test file!).
        let is_targeted_slice = eligible_targeted_slices.contains_key(test.path());
        let decl_cacheable = declaration_cache_eligibility(test.doc()).is_ok();
        let story_sha = compute_story_source_footprint(
            &real_root,
            test.path(),
            opts.app_map.as_deref(),
            words.is_empty(),
        )
        .unwrap_or_else(|| captured.sha256().to_string());

        story_footprints.push(story_sha.clone());
        story_caps.push(cap);
        story_cacheable.push(decl_cacheable);
        story_targeted.push(is_targeted_slice);

        if use_pass_cache && !is_targeted_slice && decl_cacheable {
            if let Some(cached) = read_cached_pass_opt_checked(
                &real_root,
                &state_dir,
                test.path(),
                &story_sha,
                client.origin(),
                cap,
                CLIENT_VERSION,
                current_engine_sha,
            ) {
                let mut row = cached.row;
                row.cached_at = Some(cached.passed_at_secs);
                rows_slots[idx] = Some(row);
                continue;
            }
        }
        uncached_indices.push(idx);
    }

    let job_docs: std::sync::Mutex<HashMap<String, Value>> = std::sync::Mutex::new(HashMap::new());
    let shared_maint = std::sync::Mutex::new(maint_state);
    let aborted_maint: std::sync::Mutex<Option<(String, String, MaintenanceDetails)>> =
        std::sync::Mutex::new(None);
    let run_one_test = |idx: usize,
                        effective_cap: Option<u64>,
                        worker_client: &RuntimeClient|
     -> (BatchRow, bool) {
        let test = &selected_tests[idx];
        let cap = effective_cap;
        let is_targeted_slice = story_targeted[idx];
        let decl_cacheable = story_cacheable[idx];
        let story_sha = &story_footprints[idx];

        if Instant::now() >= batch_deadline {
            let mut row = empty_batch_row(test, "unknown", cap);
            row.reason_code = Some("batch-timeout".to_string());
            row.reason = Some("Batch timeout reached before starting this Story.".to_string());
            row.calls = Some(Value::Number(0.into()));
            row.accounting_complete = Some(true);
            row.seconds = Some(0.0);
            return (row, false);
        }

        let started = Instant::now();
        let mut restarted_once = false;
        let mut omit_clause_table = false;
        let mut contended = false;
        let mut all_req_ids = Vec::new();

        let final_row = loop {
            let mut req_id = Uuid::new_v4().to_string();
            all_req_ids.push(req_id.clone());
            if let Ok(mut g) = slot_mutex.lock() {
                if let Some(ref mut sg) = *g {
                    sg.record_request_id(&req_id);
                }
            }

            let register_bridge =
                |req_ids: &[String]| -> Result<Option<LocalCommandBridge>, Box<BatchRow>> {
                    let Some(ref manifest) = compiled_live_manifest else {
                        return Ok(None);
                    };
                    let is_tty = std::io::IsTerminal::is_terminal(&std::io::stdin())
                        && std::io::IsTerminal::is_terminal(&std::io::stderr());
                    match LocalCommandBridge::register(
                        worker_client,
                        &LiveLocalBridgeConfig {
                            kind: "check",
                            manifest,
                            root: &real_root,
                            state_dir: &state_dir,
                            source_sha256: Some(captured.sha256()),
                            allow_writes: ext.live_local.allow_live_writes,
                            terminal: is_tty,
                            wait_ms: live_wait_ms,
                            env,
                        },
                    ) {
                        Ok(b) => Ok(Some(b)),
                        Err(e) => {
                            let mut row = empty_batch_row(test, "not_run", cap);
                            row.reason_code = Some(e.code().to_string());
                            row.reason = Some(e.message().to_string());
                            row.request_ids = req_ids.to_vec();
                            row.calls = Some(Value::Number(0.into()));
                            row.accounting_complete = Some(true);
                            row.seconds = Some(started.elapsed().as_secs_f64());
                            Err(Box::new(row))
                        }
                    }
                };

            let mut bridge = match register_bridge(&all_req_ids) {
                Ok(b) => b,
                Err(row) => break *row,
            };

            // Exact closed-schema `/v1/check` payload: `"scenario"` (NOT `"test"`), NO `"client_version"`!
            let mut req_obj = Map::new();
            req_obj.insert("requestId".to_string(), Value::String(req_id.clone()));
            req_obj.insert(
                "source_sha256".to_string(),
                Value::String(captured.sha256().to_string()),
            );
            req_obj.insert(
                "scenario".to_string(),
                Value::String(test.path().to_string()),
            );
            if let Some(mc) = cap {
                req_obj.insert("max_calls".to_string(), Value::Number(mc.into()));
            }
            if opts.fresh {
                req_obj.insert("fresh".to_string(), Value::Bool(true));
            }
            req_obj.insert("lazy_interfaces".to_string(), Value::Bool(true));
            let sent_clause_table = if !omit_clause_table {
                if let Some(ref ct) = clause_table_json {
                    req_obj.insert("clause_table".to_string(), ct.clone());
                    true
                } else {
                    false
                }
            } else {
                false
            };
            append_source_provenance(&mut req_obj, capacity_info.as_ref(), &captured);
            if let Some(ref b) = bridge {
                req_obj.insert(
                    "resource_mode".to_string(),
                    Value::String("live".to_string()),
                );
                b.attach_resource_setup(&mut req_obj);
            }

            let req_body = Value::Object(req_obj.clone());
            let step_deadline = (Instant::now() + per_test_timeout).min(batch_deadline);
            let first_reply = match worker_client.post_job_synced(
                &MultipartJobRequest {
                    command: "check",
                    request_id: &req_id,
                    request_json: &req_body,
                    tar_bytes: captured.tar_bytes(),
                    prefer_wait_secs: supports_wait_prefer.then_some(25),
                    accept_sse: true,
                },
                supports_blob_sync.then_some(captured.sources()),
                supports_source_upload,
                !supports_blob_sync && selected_tests.len() <= 1,
                |_| {},
            ) {
                Ok(r) => r,
                Err(e) => {
                    if e.is_retryable() {
                        contended = true;
                    }
                    if let Some(ref b) = bridge {
                        b.close(worker_client, None);
                    }
                    if let Ok(mut g) = slot_mutex.lock() {
                        if let Some(ref mut sg) = *g {
                            sg.keep_uncertain();
                        }
                    }
                    break post_error_batch_row(
                        test,
                        cap,
                        &e,
                        &all_req_ids,
                        started.elapsed().as_secs_f64(),
                        restarted_once,
                    );
                }
            };
            if first_reply.status() == 429 || first_reply.status() == 503 {
                contended = true;
            }
            if let Some(maint) = extract_post_maintenance(&first_reply) {
                if let Some(ref b) = bridge {
                    b.close(worker_client, None);
                }
                let plan = shared_maint
                    .lock()
                    .map(|mut m| m.plan_wait_or_abort(&maint, "check", true, Some(batch_deadline)));
                match plan {
                    Ok(Ok(sleep_dur)) => {
                        if !sleep_dur.is_zero() {
                            std::thread::sleep(sleep_dur);
                        }
                        continue;
                    }
                    Ok(Err(err)) => {
                        write_stderr_safe(&format!("{}\n", err.message));
                        if let Ok(mut guard) = aborted_maint.lock() {
                            *guard = Some((
                                err.code.clone(),
                                err.message.clone(),
                                err.maintenance.clone().unwrap_or(maint),
                            ));
                        }
                        let mut row = empty_batch_row(test, "not_run", cap);
                        row.reason_code = Some(err.code.clone());
                        row.reason = Some(err.message.clone());
                        row.note =
                            Some(serde_json::json!({ "code": err.code, "message": err.message }));
                        row.request_ids = all_req_ids.clone();
                        row.calls = Some(Value::Number(0.into()));
                        row.accounting_complete = Some(true);
                        row.seconds = Some(started.elapsed().as_secs_f64());
                        row.restarted_once = restarted_once.then_some(true);
                        break row;
                    }
                    Err(_) => {}
                }
            }

            let reply = if sent_clause_table && is_clause_table_invalid_request(&first_reply) {
                omit_clause_table = true;
                write_stderr_safe(
                    "Note: runtime rejected clause_table (invalid-request); retrying without clause citations.\n",
                );
                req_id = Uuid::new_v4().to_string();
                all_req_ids.push(req_id.clone());
                if let Ok(mut g) = slot_mutex.lock() {
                    if let Some(ref mut sg) = *g {
                        sg.record_request_id(&req_id);
                    }
                }
                // Re-register any active live_bridge so the retried check has a fresh registration!
                if let Some(old_b) = bridge.take() {
                    old_b.close(worker_client, None);
                    match register_bridge(&all_req_ids) {
                        Ok(Some(fresh_b)) => {
                            fresh_b.attach_resource_setup(&mut req_obj);
                            bridge = Some(fresh_b);
                        }
                        Ok(None) => {}
                        Err(row) => break *row,
                    }
                }
                req_obj.remove("clause_table");
                req_obj.insert("requestId".to_string(), Value::String(req_id.clone()));
                let retry_body = Value::Object(req_obj);
                match worker_client.post_job_synced(
                    &MultipartJobRequest {
                        command: "check",
                        request_id: &req_id,
                        request_json: &retry_body,
                        tar_bytes: captured.tar_bytes(),
                        prefer_wait_secs: supports_wait_prefer.then_some(25),
                        accept_sse: true,
                    },
                    supports_blob_sync.then_some(captured.sources()),
                    supports_source_upload,
                    !supports_blob_sync && selected_tests.len() <= 1,
                    |_| {},
                ) {
                    Ok(r) => r,
                    Err(e) => {
                        if let Some(ref b) = bridge {
                            b.close(worker_client, None);
                        }
                        if let Ok(mut g) = slot_mutex.lock() {
                            if let Some(ref mut sg) = *g {
                                sg.keep_uncertain();
                            }
                        }
                        break post_error_batch_row(
                            test,
                            cap,
                            &e,
                            &all_req_ids,
                            started.elapsed().as_secs_f64(),
                            restarted_once,
                        );
                    }
                }
            } else {
                first_reply
            };

            let job_res = if let Some(ref b) = bridge {
                let init_state = reply
                    .json()
                    .and_then(|v| v.get("state"))
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let r = if matches!(reply.status(), 200 | 202)
                    && matches!(init_state, "queued" | "running")
                {
                    b.service_until_job_ends(
                        worker_client,
                        &req_id,
                        prompt_terminal_write_confirmation,
                    )
                    .map_err(|e| crate::client::RuntimeHttpError::new(3, e.code(), e.message()))
                } else {
                    worker_client.wait_for_run_reply(
                        &req_id,
                        "check",
                        &reply,
                        WaitRunOptions {
                            deadline: Some(step_deadline),
                            poll_ms: opts.poll_ms,
                            use_wait_prefer: supports_wait_prefer,
                            use_sse_events: supports_sse_events,
                        },
                        |_, _| {},
                    )
                };
                b.close(worker_client, None);
                r
            } else {
                let mut last_stage_key = String::new();
                let test_name = test.path();
                worker_client.wait_for_run_reply(
                    &req_id,
                    "check",
                    &reply,
                    WaitRunOptions {
                        deadline: Some(step_deadline),
                        poll_ms: opts.poll_ms,
                        use_wait_prefer: supports_wait_prefer,
                        use_sse_events: supports_sse_events,
                    },
                    |ev_name, doc_opt| {
                        if ev_name == "progress" {
                            if let Some(doc) = doc_opt {
                                if let Some((key, line)) = format_sse_stage_progress(test_name, doc)
                                {
                                    if key != last_stage_key {
                                        last_stage_key = key;
                                        write_stderr_safe(&format!("Progress: {line}\n"));
                                    }
                                }
                            }
                        }
                    },
                )
            };

            let job = match job_res {
                Ok(doc) => doc,
                Err(e) => {
                    if e.is_retryable() {
                        contended = true;
                    }
                    if let Ok(mut g) = slot_mutex.lock() {
                        if let Some(ref mut sg) = *g {
                            sg.keep_uncertain();
                        }
                    }
                    let mut row = empty_batch_row(test, "unknown", cap);
                    row.reason_code = Some(e.code().to_string());
                    row.reason = Some(e.message().to_string());
                    row.request_ids = all_req_ids.clone();
                    row.calls = Some(Value::String("unknown".to_string()));
                    row.accounting_complete = Some(false);
                    row.seconds = Some(started.elapsed().as_secs_f64());
                    row.restarted_once = restarted_once.then_some(true);
                    break row;
                }
            };
            let _ = save_run_receipt(&state_dir, &batch_id, &req_id, &job);

            if is_service_restarted(&job) && !restarted_once && !single_attempt {
                restarted_once = true;
                continue;
            }

            if let Ok(mut docs_map) = job_docs.lock() {
                docs_map.insert(test.path().to_string(), job.clone());
            }
            let mut row = parse_job_into_row(
                test,
                &found,
                &req_id,
                &job,
                started.elapsed().as_secs_f64(),
                restarted_once,
                cap,
                &clause_index,
            );
            row.request_ids = all_req_ids.clone();
            if maybe_promote_targeted_slice(&mut row, &job, &eligible_targeted_slices) {
                write_stderr_safe(&format!(
                    "Targeted scenario slice passed ({}); remaining Story criteria are covered by sibling scenario files (full-Story pass cache not updated).\n",
                    row.test
                ));
            }
            break row;
        };

        // Single-scenario targeted slices & non-deterministic stories NEVER pollute the pass cache!
        if final_row.state == "passed"
            && !is_targeted_slice
            && decl_cacheable
            && !live_local_enabled
            && final_row.targeted_scenario != Some(true)
        {
            let eng = final_row.engine_sha.clone().unwrap_or_default();
            let mdl = final_row.requested_model.clone().unwrap_or_default();
            if pass_identity_is_valid(&eng, &mdl, None) {
                let mut cache_entry = CachedPassEntry {
                    test: final_row.test.clone(),
                    story: final_row.story.clone(),
                    source_sha256: story_sha.clone(),
                    origin: worker_client.origin().to_string(),
                    max_calls: cap,
                    client_version: CLIENT_VERSION.to_string(),
                    engine_sha: eng,
                    requested_model: mdl,
                    passed_at_secs: now_epoch_secs(),
                    anchor_token: String::new(),
                    row: final_row.clone(),
                };
                let _ = write_cached_pass(&real_root, &state_dir, &mut cache_entry);
            }
        }
        (final_row, contended)
    };

    // Bounded AIMD concurrent multi-story execution (`adaptive-concurrency.mjs`, default window 4)
    // when multiple uncached tests run without `--live-local` or tight `--max-total-calls`.
    let can_parallel =
        uncached_indices.len() > 1 && !live_local_enabled && opts.max_total_calls.is_none();
    if can_parallel {
        // Pre-sync tree or source TAR once so all workers share blob-sync-v1 / source-upload-v1 dedup.
        if supports_blob_sync {
            let _ = client.sync_tree(captured.sha256(), captured.sources());
        } else if supports_source_upload {
            let _ = client.upload_source(captured.sha256(), captured.tar_bytes());
        }
        let mut aimd = AdaptiveConcurrency::new(DEFAULT_CHECK_CONCURRENCY);
        let mut next_pos = 0usize;
        let (done_tx, done_rx) = std::sync::mpsc::channel::<(usize, BatchRow, bool)>();
        let run_one_ref = &run_one_test;
        let client_ref = &client;
        let story_caps_ref = &story_caps;

        std::thread::scope(|scope| {
            while next_pos < uncached_indices.len() || aimd.active() > 0 {
                while next_pos < uncached_indices.len() && aimd.can_start() {
                    let idx = uncached_indices[next_pos];
                    next_pos += 1;
                    aimd.on_start();
                    let tx = done_tx.clone();
                    let cap = story_caps_ref[idx];
                    scope.spawn(move || {
                        let (row, contended) = run_one_ref(idx, cap, client_ref);
                        let _ = tx.send((idx, row, contended));
                    });
                }
                if aimd.active() > 0 {
                    if let Ok((idx, row, contended)) = done_rx.recv() {
                        rows_slots[idx] = Some(row);
                        aimd.on_finish(contended);
                    } else {
                        break;
                    }
                }
            }
        });
    } else {
        let mut cumulative_calls = 0u64;
        for idx in uncached_indices {
            let mut effective_cap = story_caps[idx];
            if let Some(total_cap) = opts.max_total_calls {
                if cumulative_calls >= total_cap {
                    let test = &selected_tests[idx];
                    let mut row = empty_batch_row(test, "not_run", effective_cap);
                    row.reason_code = Some("max-total-calls-reached".to_string());
                    row.reason = Some(format!(
                        "Stopped because --max-total-calls ({total_cap}) was reached."
                    ));
                    row.calls = Some(Value::Number(0.into()));
                    row.accounting_complete = Some(true);
                    row.seconds = Some(0.0);
                    rows_slots[idx] = Some(row);
                    continue;
                }
                let remaining = total_cap.saturating_sub(cumulative_calls);
                if effective_cap.is_none_or(|c| remaining < c) {
                    effective_cap = Some(remaining);
                    write_stderr_safe(&format!(
                        "Capping {} to {remaining} AI call{} (remaining from --max-total-calls {total_cap}).\n",
                        selected_tests[idx].path(),
                        if remaining == 1 { "" } else { "s" }
                    ));
                }
            }
            let (row, _) = run_one_test(idx, effective_cap, &client);
            if let Some(n) = row.calls.as_ref().and_then(Value::as_u64) {
                cumulative_calls = cumulative_calls.saturating_add(n);
            }
            rows_slots[idx] = Some(row);
        }
    }

    let rows: Vec<BatchRow> = rows_slots.into_iter().flatten().collect();
    // Prefer failing/refused/unknown row's `report_url` over first passing row's `report_url` (P2-2).
    let first_report_url: Option<String> = rows
        .iter()
        .find(|r| r.state != "passed" && r.report_url.is_some())
        .or_else(|| rows.iter().find(|r| r.report_url.is_some()))
        .and_then(|r| r.report_url.clone());

    // Save batch, summary.json, repo state, and last-failed.json.
    let batch_record = BatchRecord {
        version: 1,
        batch: batch_id.clone(),
        intent: "check".to_string(),
        root: real_root.to_string_lossy().into_owned(),
        origin: Some(client.origin().to_string()),
        login: Some(client.login().to_string()),
        source_sha256: Some(captured.sha256().to_string()),
        created_at: Some(now_epoch_secs()),
        max_calls: opts.max_calls,
        max_total_calls: opts.max_total_calls,
        no_restart_replacement: single_attempt,
        report_url: first_report_url.clone(),
        rows: rows.clone(),
        check_plan: None,
        clauses: saved_clauses,
    };
    let _ = save_batch(&state_dir, &batch_record);
    prune_expired_batches(&state_dir, env, Some(&batch_id));
    let mut repo_state = load_repo_state(&state_dir, &real_root);
    repo_state.last_batch = Some(batch_id.clone());
    let _ = save_repo_state(&state_dir, &real_root, &repo_state);

    let failed_tests: Vec<String> = rows
        .iter()
        .filter(|r| r.state != "passed")
        .map(|r| r.test.clone())
        .collect();
    let _ = write_last_failed(&real_root, &failed_tests);

    let narrowed_selection = selected_tests.len() < found.tests().len();
    let mut base_warnings: Vec<String> = if narrowed_selection {
        captured
            .warnings()
            .iter()
            .filter(|w| !w.contains(" has no test: expected "))
            .cloned()
            .collect()
    } else {
        captured.warnings().to_vec()
    };
    for row in &rows {
        if let Some(ref sha) = row.engine_sha {
            if let Some(w) = engine_mismatch_warning(sha) {
                if !base_warnings.contains(&w) {
                    base_warnings.push(w);
                }
            }
        }
    }
    let mut json_warnings: Vec<String> = base_warnings.clone();
    for row in &rows {
        if let Some(ref cwarns) = row.clause_warnings {
            for cw in cwarns {
                let entry = format!("{}: {cw}", row.test);
                if !json_warnings.contains(&entry) {
                    json_warnings.push(entry);
                }
            }
        }
    }

    let exit_code = outcome_exit_code(&rows);
    let captured_paths: Vec<String> = captured
        .sources()
        .iter()
        .map(|s| s.path().to_string())
        .collect();
    let docs_snapshot = job_docs.into_inner().unwrap_or_default();
    let mut row_meta_map: HashMap<String, CheckRowMeta> = HashMap::new();
    for test in &selected_tests {
        let bp = build_binding_plan(&real_root, &found, test);
        let (compat, advice) = match lint_job_doc.as_ref() {
            Some(lj) => {
                let c = selected_compatibility_for_test(lj, test.path());
                let a = client_advice_for_test(lj, test.path());
                ((!c.is_null()).then_some(c), (!a.is_null()).then_some(a))
            }
            None => (None, None),
        };
        let mut closure = captured_paths.clone();
        closure.sort();
        row_meta_map.insert(
            test.path().to_string(),
            CheckRowMeta {
                binding_plan: serde_json::to_value(&bp).ok().filter(|v| v.is_object()),
                compatibility: compat,
                client_advice: advice,
                job_doc: docs_snapshot.get(test.path()).cloned(),
                dependency_closure: closure,
            },
        );
    }
    let check_meta = CheckJsonMeta {
        repo: &real_root,
        source_sha256: Some(captured.sha256()),
        coverage: build_binding_coverage(&real_root, &found, &selected_tests),
        max_calls_override: opts.max_calls,
        max_total_calls: opts.max_total_calls,
        full: words.is_empty() && !opts.affected && !opts.last_failed && opts.journeys.is_none(),
        explicit_selection: !words.is_empty(),
        row_meta: &row_meta_map,
    };
    let mut base_json = render_json_with_meta(&rows, Some(&batch_id), &json_warnings, &check_meta);
    let maint_abort_info = aborted_maint.into_inner().ok().flatten();
    if opts.affected || maint_abort_info.is_some() {
        if let Ok(mut parsed) = serde_json::from_str::<Value>(&base_json) {
            if let Some(obj) = parsed.as_object_mut() {
                if opts.affected {
                    obj.entry("check_selection".to_string()).or_insert_with(|| {
                        serde_json::json!({
                            "mode": "affected",
                            "selected": selected_tests.iter().map(|t| t.path()).collect::<Vec<_>>(),
                        })
                    });
                    obj.entry("baseline_report".to_string())
                        .or_insert(Value::Null);
                }
                if let Some((code, msg, details)) = maint_abort_info {
                    obj.insert("code".to_string(), Value::String(code.clone()));
                    obj.insert("message".to_string(), Value::String(msg.clone()));
                    obj.insert(
                        "reason".to_string(),
                        serde_json::json!({ "code": code, "message": msg }),
                    );
                    obj.insert("maintenance".to_string(), details.to_json_value());
                    obj.insert(
                        "retry_after".to_string(),
                        Value::Number(details.effective_retry_after_secs().into()),
                    );
                }
            }
            if let Ok(encoded) = serde_json::to_string(&parsed) {
                base_json = encoded;
            }
        }
    }
    let json_rendered =
        uncited::attach_uncited_to_json(&base_json, exit_code, &state_dir, &real_root);
    if let Ok(sum_val) = serde_json::from_str::<Value>(&json_rendered) {
        let _ = save_batch_summary(&state_dir, &batch_id, &sum_val);
    }

    let output = if opts.json {
        json_rendered
    } else {
        let base_text = render_text(
            &rows,
            Some(&batch_id),
            first_report_url.as_deref(),
            opts.details,
            &base_warnings,
        );
        uncited::append_uncited_to_text(
            &base_text,
            exit_code,
            &state_dir,
            &batch_id,
            &real_root,
            opts.details,
        )
    };
    let live_bridge_fatal = live_local_enabled
        && exit_code == 5
        && !rows.is_empty()
        && rows.iter().all(|r| {
            r.reason_code
                .as_deref()
                .is_some_and(|c| c.starts_with("live-local-"))
        });
    if live_bridge_fatal {
        if let Some(msg) = rows.first().and_then(|r| r.reason.as_deref()) {
            write_stderr_safe(&format!("{msg}\n"));
        }
        return 5;
    }
    if !ext.suppress_stdout {
        let _ = write_stdout_epipe_safe(&output);
    }
    exit_code
}

fn run_retry_unresolved_mode(
    real_root: &Path,
    batch_id: &str,
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
) -> i32 {
    let state_dir = match resolve_runtime_state_dir(env, Some(real_root), true, false) {
        Ok(d) => d,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };
    let mut saved = match load_repo_check_batch(&state_dir, real_root, batch_id) {
        Ok(b) => b,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };

    // Reconcile the target batch first (fail-open).
    let reconciled_batch: Value = match RuntimeClient::from_env(env) {
        Ok(client) => match reconcile_check_batch(&client, &state_dir, batch_id) {
            Ok(rep) => {
                let cleared = rep
                    .get("cleared_count")
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                let rem = rep
                    .get("remaining_unresolved_count")
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                if cleared > 0 {
                    write_stderr_safe(&format!(
                        "Reconciled batch {batch_id}: {cleared} reservation{} cleared ({rem} remaining).\n",
                        if cleared == 1 { "" } else { "s" }
                    ));
                }
                if let Ok(refreshed) = load_batch(&state_dir, batch_id) {
                    saved = refreshed;
                }
                rep
            }
            Err(e) => {
                write_stderr_safe(&format!(
                    "Warning: reconciliation for batch {batch_id} skipped ({}); continuing retry.\n",
                    e.message()
                ));
                serde_json::json!({ "batch": batch_id, "skipped": true, "error": e.message() })
            }
        },
        Err(e) => {
            write_stderr_safe(&format!(
                "Warning: reconciliation for batch {batch_id} skipped ({}); continuing retry.\n",
                e.message()
            ));
            serde_json::json!({ "batch": batch_id, "skipped": true, "error": e.message() })
        }
    };

    let selection = select_unresolved_batch_tests(&state_dir, &saved);
    if !selection.invalid_paths.is_empty() {
        write_stderr_safe(&format!(
            "Saved batch {batch_id} contains unsafe scenario path(s): {}.\n",
            selection.invalid_paths.join(", ")
        ));
        return 2;
    }

    if selection.all_passed {
        let msg =
            format!("Batch {batch_id} has no unresolved or failed scenarios to retry. 0 AI calls.");
        if ext.base.json {
            let payload = serde_json::json!({
                "batch": Value::Null,
                "retried_from": batch_id,
                "repo": real_root.to_string_lossy(),
                "exit_code": 0,
                "ai_calls": 0,
                "retry_tests": [],
                "passed_tests": selection.passed_tests,
                "skipped_passed_tests": selection.passed_tests,
                "reconciled_batch": reconciled_batch,
                "summary_line": msg,
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else {
            let _ = write_stdout_epipe_safe(&format!("{msg}\n"));
        }
        return 0;
    }

    // Also auto-reconcile any other stale repo batches before dispatching retry batch.
    if let Ok(client) = RuntimeClient::from_env(env) {
        let _ = auto_reconcile_stale_if_needed(&client, &state_dir, real_root, Some(batch_id), env);
    }

    write_stderr_safe(&format!(
        "Retrying {} non-passed scenario{} from batch {batch_id} (skipping {} passed): {}\n",
        selection.retry_tests.len(),
        if selection.retry_tests.len() == 1 {
            ""
        } else {
            "s"
        },
        selection.skipped_count,
        selection.retry_tests.join(", ")
    ));

    let forwarded = CheckOptionsExt {
        base: CheckOptions {
            retry: None,
            ..ext.base.clone()
        },
        retry_unresolved: None,
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: true,
        suppress_stdout: false,
    };
    run_check_ext(real_root, &selection.retry_tests, &forwarded, env)
}
