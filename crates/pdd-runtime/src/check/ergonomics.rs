// Prompt: prompts/cli/runtime-seam.prompt.md

//! `0.1.54` test ergonomics (`#3720`):
//! - `--retry-unresolved <BATCH>` selection from batch + local receipts + summary
//! - Automatic stale reservation reconciliation planning & fail-open execution
//! - Single-scenario targeting (`pdd test tests/<file>.json`) sibling-criteria classification
//! - Offline `--affected --files [--app-map PATH] [--json]` selection.
//!
//! Exact pure-Rust port of `/ref/pdd-0.1.54/src/core/test-ergonomics.mjs` + `runtime-seam.mjs`.

use crate::check::reconcile::{is_valid_batch_id, is_valid_uuid, reconcile_check_batch};
use crate::client::archive::{compute_criterion_plan, is_exact_check_obj};
use crate::client::state::{
    list_repo_batches, load_batch, load_batch_summary, load_run_receipt, BatchRecord, BatchRow,
};
use crate::client::RuntimeClient;
use pdd_core::discovery::preflight::partial_test_refusal;
use pdd_core::discovery::{DiscoveredProject, MatchedTest};
use pdd_core::scenario::extract_story_criteria;
use pdd_infra::subprocess::write_stderr_safe;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::time::{Duration, Instant};

pub const AUTO_RECONCILE_DEFAULT_TIMEOUT_MS: u64 = 10_000;
pub const AUTO_RECONCILE_MIN_TIMEOUT_MS: u64 = 100;
pub const AUTO_RECONCILE_MAX_TIMEOUT_MS: u64 = 60_000;
const DEFAULT_PRIOR_RESERVATION_TTL_HOURS: f64 = 24.0;

/// Prior unresolved reservation TTL in seconds (`PDD_PRIOR_RESERVATION_TTL_HOURS`, default 24h).
pub fn prior_reservation_ttl_secs(env: &BTreeMap<String, String>) -> u64 {
    let hours = env
        .get("PDD_PRIOR_RESERVATION_TTL_HOURS")
        .and_then(|s| s.trim().parse::<f64>().ok())
        .filter(|h| h.is_finite() && *h > 0.0)
        .unwrap_or(DEFAULT_PRIOR_RESERVATION_TTL_HOURS);
    (hours * 3600.0).round().max(1.0) as u64
}

#[derive(Debug, Clone, Serialize)]
pub struct UnresolvedBatchSelection {
    pub batch_id: String,
    pub retry_tests: Vec<String>,
    pub passed_tests: Vec<String>,
    pub skipped_count: usize,
    pub all_passed: bool,
    pub invalid_paths: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct AutoReconcilePlan {
    pub should_reconcile: bool,
    pub reason: String,
    pub stale_batches: Vec<String>,
    pub expired_count: usize,
    pub within_ttl_count: usize,
    pub timeout_ms: u64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TargetedScenarioClassification {
    pub is_targeted_slice: bool,
    pub own_checked_count: usize,
    pub sibling_covered_ids: Vec<String>,
    pub uncovered_ids: Vec<String>,
    pub can_pass_as_targeted_slice: bool,
}

/// Reject absolute paths, Windows drives, backslashes, control chars, `.`, `..`, and `.git`.
pub fn is_safe_scenario_path(value: &str) -> bool {
    if value.is_empty() || value.len() > 1000 {
        return false;
    }
    if value.starts_with('/') || value.contains('\\') {
        return false;
    }
    let bytes = value.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    if value.chars().any(|c| (c as u32) <= 0x1f || c == '\x7f') {
        return false;
    }
    value.split('/').all(|seg| {
        !seg.is_empty() && seg != "." && seg != ".." && !seg.eq_ignore_ascii_case(".git")
    })
}

fn is_stale_open_state(state: &str) -> bool {
    matches!(
        state,
        "sending" | "queued" | "running" | "waiting" | "unknown" | "partial"
    )
}

fn is_terminal_receipt_state(state: &str) -> bool {
    matches!(state, "passed" | "failed" | "refused")
}

/// Inspect a saved batch (plus local `<request_id>.json` receipts and `summary.json`)
/// to determine which scenarios are non-passed and must be retried vs skipped.
pub fn select_unresolved_batch_tests(
    state_dir: &Path,
    record: &BatchRecord,
) -> UnresolvedBatchSelection {
    let mut receipts_by_id: HashMap<String, String> = HashMap::new();
    for row in &record.rows {
        if let Some(last_id) = row.request_ids.iter().rev().find(|id| is_valid_uuid(id)) {
            if let Some(receipt) = load_run_receipt(state_dir, &record.batch, last_id) {
                let matched_id = receipt.get("requestId").and_then(Value::as_str)
                    == Some(last_id.as_str())
                    || receipt.get("id").and_then(Value::as_str) == Some(last_id.as_str())
                    || receipt.get("request_id").and_then(Value::as_str) == Some(last_id.as_str());
                let cmd_ok = receipt
                    .get("command")
                    .and_then(Value::as_str)
                    .is_none_or(|c| c == "check");
                if matched_id && cmd_ok {
                    if let Some(st) = receipt.get("state").and_then(Value::as_str) {
                        receipts_by_id.insert(last_id.clone(), st.to_string());
                    }
                }
            }
        }
    }

    let mut summary_by_test: HashMap<String, Value> = HashMap::new();
    if let Some(summary) = load_batch_summary(state_dir, &record.batch) {
        if let Some(srows) = summary.get("rows").and_then(Value::as_array) {
            for srow in srows {
                if let Some(tp) = srow.get("test").and_then(Value::as_str) {
                    summary_by_test.insert(tp.to_string(), srow.clone());
                }
            }
        }
    }

    let mut order: Vec<String> = Vec::new();
    let mut status_by_test: HashMap<String, bool> = HashMap::new();
    let mut invalid_paths: Vec<String> = Vec::new();
    let mut seen_invalid: HashSet<String> = HashSet::new();

    for row in &record.rows {
        if !is_safe_scenario_path(&row.test) {
            if seen_invalid.insert(row.test.clone()) {
                invalid_paths.push(row.test.clone());
            }
            continue;
        }
        let srow = summary_by_test.get(&row.test);
        let last_id = row.request_ids.iter().rev().find(|id| !id.is_empty());
        let receipt_state = last_id
            .and_then(|id| receipts_by_id.get(id))
            .map(String::as_str);

        let note_code = row
            .note
            .as_ref()
            .and_then(|n| n.get("code"))
            .and_then(Value::as_str)
            .or(row.reason_code.as_deref())
            .or_else(|| {
                srow.and_then(|s| s.get("reason"))
                    .and_then(|r| r.get("code"))
                    .and_then(Value::as_str)
            });

        let failed_count = row.failed_checks.as_ref().map(Vec::len).unwrap_or(0).max(
            srow.and_then(|s| s.get("failed_checks"))
                .and_then(Value::as_array)
                .map(Vec::len)
                .unwrap_or(0),
        );
        let refusal_count = row.refusals.as_ref().map(Vec::len).unwrap_or(0).max(
            srow.and_then(|s| s.get("refusals"))
                .and_then(Value::as_array)
                .map(Vec::len)
                .unwrap_or(0),
        );

        let raw_state = row
            .recovery_state
            .as_deref()
            .filter(|s| !s.is_empty())
            .unwrap_or(row.state.as_str());
        let effective_state = if let Some(rs) = receipt_state {
            if is_terminal_receipt_state(rs)
                && (is_stale_open_state(raw_state) || raw_state.is_empty())
            {
                rs
            } else {
                raw_state
            }
        } else {
            raw_state
        };

        let is_passed = effective_state == "passed"
            && note_code != Some("criteria-not-checked")
            && failed_count == 0
            && refusal_count == 0;

        if !status_by_test.contains_key(&row.test) {
            order.push(row.test.clone());
            status_by_test.insert(row.test.clone(), is_passed);
        } else if !is_passed {
            status_by_test.insert(row.test.clone(), false);
        }
    }

    let mut retry_tests = Vec::new();
    let mut passed_tests = Vec::new();
    for tp in order {
        if status_by_test.get(&tp) == Some(&true) {
            passed_tests.push(tp);
        } else {
            retry_tests.push(tp);
        }
    }
    let skipped_count = passed_tests.len();
    let all_passed = retry_tests.is_empty() && invalid_paths.is_empty();

    UnresolvedBatchSelection {
        batch_id: record.batch.clone(),
        retry_tests,
        passed_tests,
        skipped_count,
        all_passed,
        invalid_paths,
    }
}

pub fn clamp_auto_reconcile_timeout_ms(env: &BTreeMap<String, String>) -> u64 {
    let raw = env
        .get("PDD_AUTO_RECONCILE_TIMEOUT_MS")
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(AUTO_RECONCILE_DEFAULT_TIMEOUT_MS);
    raw.clamp(AUTO_RECONCILE_MIN_TIMEOUT_MS, AUTO_RECONCILE_MAX_TIMEOUT_MS)
}

fn row_has_unresolved_reservation(state_dir: &Path, batch_id: &str, row: &BatchRow) -> bool {
    if row
        .reservation_reconciled
        .as_ref()
        .and_then(|v| v.get("cleared"))
        .and_then(Value::as_bool)
        == Some(true)
    {
        return false;
    }
    let unresolved_state =
        is_stale_open_state(&row.state) || row.accounting_complete == Some(false);
    if !unresolved_state {
        return false;
    }
    // If local receipt already shows a terminal settled state, don't treat it as unresolved.
    if let Some(last_id) = row.request_ids.iter().rev().find(|id| is_valid_uuid(id)) {
        if let Some(receipt) = load_run_receipt(state_dir, batch_id, last_id) {
            if let Some(st) = receipt.get("state").and_then(Value::as_str) {
                if is_terminal_receipt_state(st) {
                    return false;
                }
            }
        }
    }
    !row.request_ids.is_empty()
}

pub fn plan_auto_reconcile(
    state_dir: &Path,
    real_root: &Path,
    is_dispatch_mode: bool,
    exclude_batch: Option<&str>,
    env: &BTreeMap<String, String>,
) -> AutoReconcilePlan {
    if !is_dispatch_mode {
        return AutoReconcilePlan {
            should_reconcile: false,
            reason: "non-dispatch-mode".to_string(),
            stale_batches: Vec::new(),
            expired_count: 0,
            within_ttl_count: 0,
            timeout_ms: 0,
        };
    }
    let batches = list_repo_batches(state_dir, real_root);
    let mut stale_batches: BTreeSet<String> = BTreeSet::new();
    let mut unresolved_count = 0usize;
    for b in batches {
        if !is_valid_batch_id(&b.batch) {
            continue;
        }
        if exclude_batch == Some(b.batch.as_str()) {
            continue;
        }
        let count = b
            .rows
            .iter()
            .filter(|r| row_has_unresolved_reservation(state_dir, &b.batch, r))
            .count();
        if count > 0 {
            stale_batches.insert(b.batch);
            unresolved_count += count;
        }
    }
    if stale_batches.is_empty() {
        return AutoReconcilePlan {
            should_reconcile: false,
            reason: "no-stale-reservations".to_string(),
            stale_batches: Vec::new(),
            expired_count: 0,
            within_ttl_count: 0,
            timeout_ms: 0,
        };
    }
    AutoReconcilePlan {
        should_reconcile: true,
        reason: "stale-reservations-present".to_string(),
        stale_batches: stale_batches.into_iter().collect(),
        expired_count: 0,
        within_ttl_count: unresolved_count,
        timeout_ms: clamp_auto_reconcile_timeout_ms(env),
    }
}

/// Fail-open bounded reconciliation of any unresolved prior repo batches before dispatching new checks.
pub fn auto_reconcile_stale_if_needed(
    client: &RuntimeClient,
    state_dir: &Path,
    real_root: &Path,
    exclude_batch: Option<&str>,
    env: &BTreeMap<String, String>,
) -> usize {
    let plan = plan_auto_reconcile(state_dir, real_root, true, exclude_batch, env);
    if !plan.should_reconcile {
        return 0;
    }
    let deadline = Instant::now() + Duration::from_millis(plan.timeout_ms);
    let mut total_cleared = 0usize;
    for batch_id in &plan.stale_batches {
        if Instant::now() >= deadline {
            write_stderr_safe(
                "Warning: automatic stale reservation reconciliation timed out; continuing.\n",
            );
            break;
        }
        match reconcile_check_batch(client, state_dir, batch_id) {
            Ok(rep) => {
                let cleared = rep
                    .get("cleared_count")
                    .and_then(Value::as_u64)
                    .unwrap_or(0) as usize;
                let rem = rep
                    .get("remaining_unresolved_count")
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                if cleared > 0 {
                    total_cleared += cleared;
                    write_stderr_safe(&format!(
                        "Auto-reconciled batch {batch_id}: {cleared} reservation{} cleared ({rem} remaining).\n",
                        if cleared == 1 { "" } else { "s" }
                    ));
                }
            }
            Err(err) => {
                write_stderr_safe(&format!(
                    "Warning: automatic reconciliation for batch {batch_id} skipped ({}); continuing.\n",
                    err.message()
                ));
            }
        }
    }
    total_cleared
}

/// Classify whether a single targeted scenario file (`pdd test tests/<file>.json`) covers a valid
/// slice of its Story's criteria when sibling scenario files cover the rest.
pub fn classify_targeted_scenario_criteria(
    explicit_scenario_paths: &[String],
    target_test_path: &str,
    story_criteria_ids: &[String],
    own_checked_ids: &[String],
    sibling_checked_ids: &[String],
) -> TargetedScenarioClassification {
    let explicit_set: HashSet<&str> = explicit_scenario_paths
        .iter()
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .collect();
    let is_targeted_slice = !target_test_path.is_empty() && explicit_set.contains(target_test_path);

    let mut unique_story_ids: Vec<String> = Vec::new();
    let mut story_id_set: HashSet<String> = HashSet::new();
    for id in story_criteria_ids {
        if !id.is_empty() && story_id_set.insert(id.clone()) {
            unique_story_ids.push(id.clone());
        }
    }
    let own_set: HashSet<String> = own_checked_ids
        .iter()
        .filter(|id| story_id_set.contains(*id))
        .cloned()
        .collect();
    let sibling_set: HashSet<String> = sibling_checked_ids
        .iter()
        .filter(|id| story_id_set.contains(*id))
        .cloned()
        .collect();

    let mut sibling_covered_ids = Vec::new();
    let mut uncovered_ids = Vec::new();
    for id in &unique_story_ids {
        if own_set.contains(id) {
            continue;
        }
        if sibling_set.contains(id) {
            sibling_covered_ids.push(id.clone());
        } else {
            uncovered_ids.push(id.clone());
        }
    }

    let can_pass_as_targeted_slice = is_targeted_slice
        && !unique_story_ids.is_empty()
        && !own_set.is_empty()
        && uncovered_ids.is_empty();

    TargetedScenarioClassification {
        is_targeted_slice,
        own_checked_count: own_set.len(),
        sibling_covered_ids,
        uncovered_ids,
        can_pass_as_targeted_slice,
    }
}

/// Extract criterion IDs covered by exact checks from a compiled scenario document.
pub fn scenario_checked_criterion_ids(doc: &Value) -> HashSet<String> {
    doc.get("steps")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|s| s.get("checks").and_then(Value::as_array))
        .flatten()
        .filter_map(|c| {
            let obj = c.as_object()?;
            if !is_exact_check_obj(obj) {
                return None;
            }
            obj.get("criterion_id")
                .and_then(Value::as_str)
                .map(String::from)
        })
        .collect()
}

/// Compute eligible targeted single-scenario slices for explicit `.json` scenario operands.
/// Only marks a scenario as a targeted slice when the Story's selected scenarios in this batch
/// do NOT already cover the full Story on their own, while unselected siblings on disk cover
/// the remaining Story criteria with exact checks.
pub fn compute_eligible_targeted_slices(
    found: &DiscoveredProject,
    explicit_scenario_paths: &[String],
    selected: &[MatchedTest],
) -> HashMap<String, TargetedScenarioClassification> {
    let mut eligible = HashMap::new();
    if explicit_scenario_paths.is_empty() {
        return eligible;
    }
    let explicit_set: HashSet<&str> = explicit_scenario_paths.iter().map(String::as_str).collect();
    let selected_set: HashSet<&str> = selected.iter().map(MatchedTest::path).collect();
    let mut by_story: HashMap<&str, Vec<&MatchedTest>> = HashMap::new();
    for t in found.tests() {
        if let Some(sp) = t.story_path() {
            by_story.entry(sp).or_default().push(t);
        }
    }

    for test in selected {
        if !explicit_set.contains(test.path())
            || test.error().is_some()
            || test.short_refusal().is_some()
        {
            continue;
        }
        let Some(sp) = test.story_path() else {
            continue;
        };
        let Some(all_for_story) = by_story.get(sp) else {
            continue;
        };
        if all_for_story.len() < 2 {
            continue;
        }
        let Some(doc) = test.doc() else {
            continue;
        };
        if doc
            .as_object()
            .and_then(|o| partial_test_refusal(o, test.path()))
            .is_some()
        {
            continue;
        }

        let story_items = test
            .story_source()
            .map(|src| extract_story_criteria(Some(src)))
            .unwrap_or_default();
        let own_plan = doc
            .as_object()
            .filter(|_| !story_items.is_empty())
            .and_then(|o| compute_criterion_plan(o, &story_items));

        let mut story_ids = Vec::new();
        let mut story_criteria_pairs: Vec<(String, String)> = Vec::new();
        let own_checked_set: HashSet<String>;
        if let Some(ref plan) = own_plan {
            let not_checked_ids: HashSet<&str> = plan
                .not_checked
                .iter()
                .map(|nc| nc.criterion_id.as_str())
                .collect();
            for (id, text) in &plan.criteria {
                story_ids.push(id.clone());
                story_criteria_pairs.push((id.clone(), text.clone()));
            }
            own_checked_set = plan
                .criteria
                .iter()
                .filter(|(id, _)| !not_checked_ids.contains(id.as_str()))
                .map(|(id, _)| id.clone())
                .collect();
        } else {
            let Some(crits) = doc.get("criteria").and_then(Value::as_array) else {
                continue;
            };
            for c in crits {
                if let Some(id) = c.get("id").and_then(Value::as_str) {
                    story_ids.push(id.to_string());
                    let text = c
                        .get("text")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string();
                    story_criteria_pairs.push((id.to_string(), text));
                }
            }
            own_checked_set = scenario_checked_criterion_ids(doc);
        }
        if story_ids.is_empty() {
            continue;
        }
        // Story-scoped criterion identity: match exact criterion IDs first, and fall back
        // to criterion text ONLY when that text occurs uniquely in the Story (never
        // collapsing distinct criteria that share identical text).
        let story_id_set: HashSet<&str> = story_ids.iter().map(String::as_str).collect();
        let mut text_counts: HashMap<&str, usize> = HashMap::new();
        for (_, text) in &story_criteria_pairs {
            if !text.is_empty() {
                *text_counts.entry(text.as_str()).or_insert(0) += 1;
            }
        }
        let mut unique_id_by_text: HashMap<&str, &str> = HashMap::new();
        for (id, text) in &story_criteria_pairs {
            if !text.is_empty() && text_counts.get(text.as_str()).copied().unwrap_or(0) == 1 {
                unique_id_by_text.insert(text.as_str(), id.as_str());
            }
        }
        let own_checked_ids: Vec<String> = story_ids
            .iter()
            .filter(|id| own_checked_set.contains(*id))
            .cloned()
            .collect();

        let mut sibling_checked_set: HashSet<String> = HashSet::new();
        let mut selected_sibling_checked_set: HashSet<String> = HashSet::new();
        for sib in all_for_story {
            if sib.path() == test.path() || sib.error().is_some() || sib.short_refusal().is_some() {
                continue;
            }
            let Some(sdoc) = sib.doc() else {
                continue;
            };
            if sdoc
                .as_object()
                .and_then(|o| partial_test_refusal(o, sib.path()))
                .is_some()
            {
                continue;
            }
            let sib_checked = scenario_checked_criterion_ids(sdoc);
            let is_selected_sib = selected_set.contains(sib.path());
            for sc in sdoc
                .get("criteria")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
            {
                let Some(sid) = sc.get("id").and_then(Value::as_str) else {
                    continue;
                };
                if !sib_checked.contains(sid) {
                    continue;
                }
                let mapped = if story_id_set.contains(sid) {
                    Some(sid.to_string())
                } else if let Some(stext) = sc.get("text").and_then(Value::as_str) {
                    unique_id_by_text.get(stext).map(|id| (*id).to_string())
                } else {
                    None
                };
                if let Some(mid) = mapped {
                    sibling_checked_set.insert(mid.clone());
                    if is_selected_sib {
                        selected_sibling_checked_set.insert(mid);
                    }
                }
            }
        }

        // If the selected scenarios for this Story already cover 100% of its criteria on their own,
        // this is a complete Story run rather than a partial targeted slice.
        let selected_covers_full_story = story_ids
            .iter()
            .all(|id| own_checked_set.contains(id) || selected_sibling_checked_set.contains(id));
        if selected_covers_full_story {
            continue;
        }

        let sibling_checked_ids: Vec<String> = sibling_checked_set.into_iter().collect();
        let cls = classify_targeted_scenario_criteria(
            explicit_scenario_paths,
            test.path(),
            &story_ids,
            &own_checked_ids,
            &sibling_checked_ids,
        );
        if cls.can_pass_as_targeted_slice && !cls.sibling_covered_ids.is_empty() {
            eligible.insert(test.path().to_string(), cls);
        }
    }
    eligible
}

/// Load a saved batch and validate that it belongs to `real_root` and has `check` intent.
pub fn load_repo_check_batch(
    state_dir: &Path,
    real_root: &Path,
    batch_id: &str,
) -> Result<BatchRecord, (i32, String)> {
    if !is_valid_batch_id(batch_id) {
        return Err((
            2,
            "Invalid batch ID for --retry-unresolved. Pass a local batch ID like 20261125-100000-ab12."
                .to_string(),
        ));
    }
    let record =
        load_batch(state_dir, batch_id).map_err(|_| (2, format!("No saved batch {batch_id}.")))?;
    let canon_root = std::fs::canonicalize(real_root).unwrap_or_else(|_| real_root.to_path_buf());
    let rec_root = std::fs::canonicalize(&record.root)
        .unwrap_or_else(|_| std::path::PathBuf::from(&record.root));
    if rec_root != canon_root {
        return Err((
            2,
            "This saved batch belongs to a different repository.".to_string(),
        ));
    }
    if record.intent != "check" && !record.intent.is_empty() {
        return Err((
            2,
            "The saved batch has no Check intent. Start a fresh selected pdd test.".to_string(),
        ));
    }
    Ok(record)
}
