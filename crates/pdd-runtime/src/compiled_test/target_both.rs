// Prompt: prompts/cli/target-both.prompt.md

//! Pure-Rust port of `src/core/target-both.mjs` (`#3650`, `#3651`, `#3777`):
//! Runs declared code targets (`--target code`), then runs the interpreter (`pdd test`),
//! and compares every step and criterion with exact arbitrary-precision `BigInt` equality.

use super::exact_json::{
    exact_deep_eq, parse_exact_json, stringify_exact_json, stringify_exact_json_pretty, BigInt,
    ExactValue,
};
use super::{checked_scenarios, execute_code_test, write_local_report, CodeTestOptions};
use crate::bridge::verification::passed_tests;
use crate::bridge::{run_check_for_comparison, CheckOptions, CheckOptionsExt};
use crate::client::auth::{repo_state_key, resolve_runtime_state_dir};
use pdd_core::verification_records::VerificationScope;
use pdd_infra::git::git_root;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, Default)]
pub struct TargetBothOptions {
    pub json: bool,
    pub verbose: bool,
    pub ports: Option<String>,
    pub fresh: bool,
    pub max_calls: Option<u64>,
    pub timeout_secs: Option<u64>,
    pub exclude_fixture_projects: Option<bool>,
    pub stale_summary: Option<serde_json::Value>,
}

fn check_key(step_id: &str, check: &ExactValue) -> String {
    let cid = check
        .get("criterion_id")
        .and_then(ExactValue::as_str)
        .unwrap_or("");
    let target = check
        .get("target")
        .and_then(ExactValue::as_str)
        .unwrap_or("result");
    let path = check.get("path").and_then(ExactValue::as_str).unwrap_or("");
    let mut parts = vec![
        ExactValue::String(step_id.to_string()),
        ExactValue::String(cid.to_string()),
        ExactValue::String(target.to_string()),
        ExactValue::String(path.to_string()),
    ];
    if let Some(jp) = check.get("json_path").and_then(ExactValue::as_str) {
        parts.push(ExactValue::String(jp.to_string()));
    }
    stringify_exact_json(&ExactValue::Array(parts))
}

fn interpreter_jit_refusal(row: &ExactValue) -> Option<String> {
    if row.get("jit_local").and_then(ExactValue::as_bool) == Some(true) {
        return Some(
            "The interpreter row used local JIT compilation (jit_local: true) instead of the interpreter."
                .to_string(),
        );
    }
    if let Some(ek) = row.get("execution_kind") {
        if ek.as_str() != Some("interpreter") {
            let label = ek
                .as_str()
                .map(String::from)
                .unwrap_or_else(|| stringify_exact_json(ek));
            return Some(format!(
                "The interpreter row reported execution_kind \"{label}\" instead of \"interpreter\"."
            ));
        }
    }
    None
}

/// The service's mark for the number of list items or object keys it left out.
const CUT: &str = "[TRUNCATED]";

struct InterpTest {
    state: String,
    jit_refusal: Option<String>,
    failed: HashMap<String, Vec<ExactValue>>,
    /// Passed checks in report order. A check without `actual` passed without a measured actual.
    passed: HashMap<String, Vec<ExactValue>>,
    /// Every check the interpreter reported (passed or failed), with a count and one sample.
    reported: BTreeMap<String, (usize, ExactValue)>,
    reason: Option<String>,
    checks_passed: Option<usize>,
    complete: bool,
    names_every: bool,
}

fn parse_interpreter_tests(report: Option<&ExactValue>) -> BTreeMap<String, InterpTest> {
    let mut tests = BTreeMap::new();
    let Some(rows) = report
        .and_then(|r| r.get("rows"))
        .and_then(ExactValue::as_array)
    else {
        return tests;
    };

    for row in rows {
        let Some(test_path) = row.get("test").and_then(ExactValue::as_str) else {
            continue;
        };
        let jit_refusal = interpreter_jit_refusal(row);
        let mut failed: HashMap<String, Vec<ExactValue>> = HashMap::new();
        let summary_failures = row
            .get("failed_checks")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[]);
        // Summary failures name only the path. Prefer the measured ones, which also carry `op` and
        // `expected`, so a failure is matched to its own check.
        let measured_failures: Vec<ExactValue> = row
            .get("all_checks")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
            .iter()
            .filter(|c| c.get("passed").and_then(ExactValue::as_bool) == Some(false))
            .cloned()
            .collect();
        let failed_list = if measured_failures.len() >= summary_failures.len() {
            &measured_failures[..]
        } else {
            summary_failures
        };
        for chk in failed_list {
            let Some(sid) = chk.get("step_id").and_then(ExactValue::as_str) else {
                continue;
            };
            let key = check_key(sid, chk);
            failed.entry(key).or_default().push(chk.clone());
        }

        let mut reported: BTreeMap<String, (usize, ExactValue)> = BTreeMap::new();
        for chk in failed_list {
            if let Some(sid) = chk.get("step_id").and_then(ExactValue::as_str) {
                let entry = reported
                    .entry(check_key(sid, chk))
                    .or_insert_with(|| (0, chk.clone()));
                entry.0 += 1;
            }
        }
        let mut passed: HashMap<String, Vec<ExactValue>> = HashMap::new();
        let mut record_measured = |step_id: &str, chk: &ExactValue| {
            let key = check_key(step_id, chk);
            let entry = reported
                .entry(key.clone())
                .or_insert_with(|| (0, chk.clone()));
            entry.0 += 1;
            passed.entry(key).or_default().push(chk.clone());
        };
        // The three shapes below are alternatives for the same checks. Read only the
        // first one present, so one check is never counted twice.
        let passed_list = row.get("passed_checks").and_then(ExactValue::as_array);
        let all_list = row
            .get("all_checks")
            .or_else(|| row.get("checks"))
            .and_then(ExactValue::as_array);
        if let Some(pc) = passed_list {
            for chk in pc {
                if let Some(sid) = chk.get("step_id").and_then(ExactValue::as_str) {
                    record_measured(sid, chk);
                }
            }
        } else if let Some(all_chks) = all_list {
            for chk in all_chks {
                let passed = chk.get("passed").and_then(ExactValue::as_bool) == Some(true)
                    || chk.get("status").and_then(ExactValue::as_str) == Some("passed");
                if passed {
                    if let Some(sid) = chk.get("step_id").and_then(ExactValue::as_str) {
                        record_measured(sid, chk);
                    }
                }
            }
        } else if let Some(steps) = row.get("steps").and_then(ExactValue::as_array) {
            for step in steps {
                if let Some(sid) = step.get("step_id").and_then(ExactValue::as_str) {
                    if let Some(chks) = step.get("checks").and_then(ExactValue::as_array) {
                        for chk in chks {
                            let passed = chk.get("passed").and_then(ExactValue::as_bool)
                                == Some(true)
                                || chk.get("status").and_then(ExactValue::as_str) == Some("passed");
                            if passed {
                                record_measured(sid, chk);
                            }
                        }
                    }
                }
            }
        }

        let reason = row
            .get("why")
            .and_then(ExactValue::as_str)
            .or_else(|| row.get("reason").and_then(ExactValue::as_str))
            .or_else(|| {
                row.get("reason")
                    .and_then(|r| r.get("message"))
                    .and_then(ExactValue::as_str)
            })
            .or_else(|| {
                row.get("note")
                    .and_then(|n| n.get("message"))
                    .and_then(ExactValue::as_str)
            })
            .filter(|s| !s.is_empty())
            .map(String::from);

        let listed = failed_list.len();
        let named: usize = failed.values().map(Vec::len).sum();
        let (checks_passed, counts_match) = match row.get("checks") {
            Some(ExactValue::Object(_)) => {
                let p = row
                    .get("checks")
                    .and_then(|c| c.get("passed"))
                    .and_then(ExactValue::as_exact_bigint)
                    .and_then(|b| b.to_decimal_string().parse::<usize>().ok());
                let t = row
                    .get("checks")
                    .and_then(|c| c.get("total"))
                    .and_then(ExactValue::as_exact_bigint)
                    .and_then(|b| b.to_decimal_string().parse::<usize>().ok());
                match (p, t) {
                    (Some(pv), Some(tv)) if tv >= pv => (Some(pv), tv - pv == named),
                    _ => (None, false),
                }
            }
            Some(ExactValue::Array(arr)) => {
                let pv = arr
                    .iter()
                    .filter(|c| {
                        c.get("passed").and_then(ExactValue::as_bool) == Some(true)
                            || c.get("status").and_then(ExactValue::as_str) == Some("passed")
                    })
                    .count();
                let tv = arr.len();
                (Some(pv), tv.saturating_sub(pv) == named)
            }
            _ => (None, true),
        };

        let state = if jit_refusal.is_some() {
            "refused".to_string()
        } else {
            row.get("state")
                .and_then(ExactValue::as_str)
                .unwrap_or("unknown")
                .to_string()
        };

        tests.insert(
            test_path.to_string(),
            InterpTest {
                state,
                jit_refusal,
                failed,
                passed,
                reported,
                reason,
                checks_passed,
                complete: named > 0 && named == listed && counts_match,
                names_every: true,
            },
        );
    }
    tests
}

fn mark_unnamed_failures(tests: &mut BTreeMap<String, InterpTest>, code_report: &ExactValue) {
    struct StepInfo {
        ran: bool,
        keys: HashMap<String, usize>,
        check_count: usize,
    }
    let mut code_steps: HashMap<String, HashMap<String, StepInfo>> = HashMap::new();
    if let Some(stories) = code_report.get("stories").and_then(ExactValue::as_array) {
        for story in stories {
            for step in story
                .get("steps")
                .and_then(ExactValue::as_array)
                .unwrap_or(&[])
            {
                let Some(scenario) = step.get("scenario").and_then(ExactValue::as_str) else {
                    continue;
                };
                let step_id = step
                    .get("step_id")
                    .and_then(ExactValue::as_str)
                    .unwrap_or("");
                let mut keys: HashMap<String, usize> = HashMap::new();
                let mut ran_check_count = 0usize;
                for chk in step
                    .get("checks")
                    .and_then(ExactValue::as_array)
                    .unwrap_or(&[])
                {
                    let k = check_key(step_id, chk);
                    *keys.entry(k).or_insert(0) += 1;
                    if chk.get("status").and_then(ExactValue::as_str) != Some("not run") {
                        ran_check_count += 1;
                    }
                }
                let step_ran = !matches!(
                    step.get("status").and_then(ExactValue::as_str),
                    Some("not run" | "skipped_prompt_only")
                ) || ran_check_count > 0;
                code_steps.entry(scenario.to_string()).or_default().insert(
                    step_id.to_string(),
                    StepInfo {
                        ran: step_ran,
                        keys,
                        check_count: if step_ran { ran_check_count } else { 0 },
                    },
                );
            }
        }
    }

    for (scenario, test) in tests.iter_mut() {
        if test.state != "failed" {
            continue;
        }
        let steps = code_steps.get(scenario);
        let mut failed_on_ran = 0usize;
        let mut matched = true;
        for (key, list) in &test.failed {
            let sid = list
                .first()
                .and_then(|c| c.get("step_id"))
                .and_then(ExactValue::as_str)
                .unwrap_or("");
            let Some(step) = steps.and_then(|m| m.get(sid)) else {
                matched = false;
                break;
            };
            if !step.ran {
                continue;
            }
            if step.keys.get(key).copied().unwrap_or(0) < list.len() {
                matched = false;
                break;
            }
            failed_on_ran += list.len();
        }
        let ran_checks: usize = steps
            .map(|m| m.values().filter(|s| s.ran).map(|s| s.check_count).sum())
            .unwrap_or(0);
        let covers_ran = test
            .checks_passed
            .is_none_or(|p| p >= ran_checks.saturating_sub(failed_on_ran));
        test.names_every = test.complete && matched && covers_ran;
    }
}

struct SideView {
    status: String,
    actual: Option<ExactValue>,
    reason: Option<String>,
}

impl SideView {
    fn to_exact(&self) -> ExactValue {
        let mut entries = vec![(
            "status".to_string(),
            ExactValue::String(self.status.clone()),
        )];
        if let Some(ref actual) = self.actual {
            entries.push(("actual".to_string(), actual.clone()));
        }
        if let Some(ref reason) = self.reason {
            entries.push(("reason".to_string(), ExactValue::String(reason.clone())));
        }
        ExactValue::Object(entries)
    }
}

/// Which interpreter results one scenario's code checks have already matched, per check key.
#[derive(Default)]
struct Matched {
    failed: BTreeSet<usize>,
    passed: BTreeSet<usize>,
}

impl Matched {
    fn count(&self) -> usize {
        self.failed.len() + self.passed.len()
    }
}

fn is_length_check(check: &ExactValue) -> bool {
    check.get("measure").and_then(ExactValue::as_str) == Some("length")
}

/// What the interpreter measured. It returns the whole value of a length check, so take the
/// length here. The length of a shortened or hidden value is not known, so a passing check with
/// one agrees with any length the code measured.
fn interpreter_actual(check: &ExactValue, reported: &ExactValue) -> Option<ExactValue> {
    let actual = reported.get("actual")?;
    if !is_length_check(check) {
        return Some(actual.clone());
    }
    let cut = actual.get(CUT).is_some()
        || actual
            .as_array()
            .and_then(<[_]>::last)
            .is_some_and(|last| last.get(CUT).is_some())
        || actual.as_str().is_some_and(|text| {
            text == "[REDACTED]" || (text.ends_with('…') && text.chars().count() == 257)
        });
    if cut {
        return check.get("actual").cloned();
    }
    Some(actual.length().unwrap_or_else(|| actual.clone()))
}

/// Whether `reported` is what the service returns for this value. It shortens a string to 256
/// characters and `…`, a list or object to 32 entries and a `[TRUNCATED]` count, and a value more
/// than 8 levels deep to `[DEPTH LIMIT]`. It hides private-looking fields and server paths, and
/// drops control characters. Everything it does show has to match.
fn same_as_reported(own: &ExactValue, reported: &ExactValue) -> bool {
    let left_out = |value: &ExactValue| {
        value
            .get(CUT)
            .and_then(ExactValue::as_exact_bigint)
            .and_then(|n| n.to_decimal_string().parse::<usize>().ok())
    };
    match (own, reported) {
        (_, ExactValue::String(text)) if text == "[REDACTED]" || text == "[DEPTH LIMIT]" => true,
        (ExactValue::String(own), ExactValue::String(text)) => {
            own == text || same_text_as_reported(own, text)
        }
        (ExactValue::Array(own), ExactValue::Array(items)) => {
            let cut = items.last().and_then(left_out);
            let shown = items.len() - usize::from(cut.is_some());
            own.len() == shown + cut.unwrap_or(0)
                && own
                    .iter()
                    .zip(&items[..shown])
                    .all(|(a, b)| same_as_reported(a, b))
        }
        (ExactValue::Object(fields), ExactValue::Object(items)) => {
            let cut = left_out(reported);
            let shown = items.len() - usize::from(cut.is_some());
            fields.len() == shown + cut.unwrap_or(0)
                && items
                    .iter()
                    .filter(|(name, _)| cut.is_none() || name != CUT)
                    .all(|(name, b)| own.get(name).is_some_and(|a| same_as_reported(a, b)))
        }
        _ => exact_deep_eq(own, reported),
    }
}

/// The text half of `same_as_reported`: the hidden parts can be anything, the rest must appear in
/// order.
fn same_text_as_reported(own: &str, reported: &str) -> bool {
    let shown = reported
        .strip_suffix('…')
        .filter(|text| text.chars().count() <= 256 && own.chars().count() > 256);
    let own: String = own
        .chars()
        .filter(|c| !c.is_ascii_control() || matches!(c, '\n' | '\r' | '\t'))
        .collect();
    let mut parts = shown.unwrap_or(reported).split("[server-path]").peekable();
    let Some(mut rest) = parts.next().and_then(|first| own.strip_prefix(first)) else {
        return false;
    };
    while let Some(part) = parts.next() {
        if part.is_empty() && parts.peek().is_none() {
            return true;
        }
        let Some(at) = rest.find(part) else {
            return false;
        };
        rest = &rest[at + part.len()..];
    }
    shown.is_some() || rest.is_empty()
}

/// Whether an interpreter result can be the result of this code check. The check key
/// already agrees on step, criterion, target, path and `json_path`. The `op` and
/// `expected` must also agree when the interpreter reports them, so a `contains` result
/// can never stand in for an `equals` check on the same path. `Some(0)` means both were
/// reported and agree; `Some(1)` means one was left out (summary lists name only the path).
fn match_rank(code: &ExactValue, reported: &ExactValue) -> Option<u8> {
    let mut rank = 0;
    match reported.get("op").and_then(ExactValue::as_str) {
        Some(op) => {
            let code_op = code
                .get("op")
                .and_then(ExactValue::as_str)
                .unwrap_or("equals");
            if op != code_op {
                return None;
            }
        }
        None => rank = 1,
    }
    match reported.get("expected") {
        Some(expected) => {
            let own = code.get("expected")?;
            // A length check against another field reports that field's length as `expected`.
            let own_length = is_length_check(code).then(|| own.length()).flatten();
            if !same_as_reported(own, expected)
                && !own_length.is_some_and(|n| exact_deep_eq(&n, expected))
            {
                return None;
            }
        }
        None => rank = 1,
    }
    Some(rank)
}

/// Takes the first unmatched result that fits this check, preferring a full match.
/// Each interpreter result is matched at most once.
fn take_match(
    list: &[ExactValue],
    used: &mut BTreeSet<usize>,
    check: &ExactValue,
) -> Option<usize> {
    let best = list
        .iter()
        .enumerate()
        .filter(|(i, _)| !used.contains(i))
        .filter_map(|(i, r)| match_rank(check, r).map(|rank| (rank, i)))
        .min()?
        .1;
    used.insert(best);
    Some(best)
}

fn interpreter_check_view(
    test: Option<&InterpTest>,
    step_id: &str,
    check: &ExactValue,
    seen: &mut HashMap<String, Matched>,
) -> SideView {
    let Some(test) = test else {
        return SideView {
            status: "not run".to_string(),
            actual: None,
            reason: Some("The interpreter did not report this scenario.".to_string()),
        };
    };
    if let Some(ref jr) = test.jit_refusal {
        return SideView {
            status: "not run".to_string(),
            actual: None,
            reason: Some(jr.clone()),
        };
    }
    if !matches!(test.state.as_str(), "passed" | "failed") {
        let suffix = test
            .reason
            .as_deref()
            .map(|r| format!(": {}", r.trim_end_matches('.')))
            .unwrap_or_default();
        return SideView {
            status: "not run".to_string(),
            actual: None,
            reason: Some(format!(
                "The interpreter reported {}{}.",
                test.state, suffix
            )),
        };
    }
    let key = check_key(step_id, check);
    let matched = seen.entry(key.clone()).or_default();

    if test.state == "failed" {
        if let Some(list) = test.failed.get(&key) {
            if let Some(i) = take_match(list, &mut matched.failed, check) {
                let fc = &list[i];
                return SideView {
                    status: "failed".to_string(),
                    actual: interpreter_actual(check, fc),
                    reason: None,
                };
            }
        }
        if !test.names_every {
            let suffix = test
                .reason
                .as_deref()
                .map(|r| format!(": {}", r.trim_end_matches('.')))
                .unwrap_or_default();
            return SideView {
                status: "not run".to_string(),
                actual: None,
                reason: Some(format!(
                    "The interpreter reported failed but did not name every failed check{suffix}."
                )),
            };
        }
    }
    let Some(i) = test
        .passed
        .get(&key)
        .and_then(|list| take_match(list, &mut matched.passed, check))
    else {
        // Results on this path that fit other checks never stand in for this one.
        let reason = if test.reported.contains_key(&key) {
            "The interpreter did not report this check. Its results on this path belong to other checks."
        } else {
            "The interpreter passed this check but did not report what it measured."
        };
        return SideView {
            status: "passed".to_string(),
            actual: None,
            reason: Some(reason.to_string()),
        };
    };
    // A passed check must carry what it measured. Never borrow `expected` as the actual.
    let actual = interpreter_actual(check, &test.passed[&key][i]);
    let reason = actual.is_none().then(|| {
        "The interpreter passed this check but did not report what it measured.".to_string()
    });
    SideView {
        status: "passed".to_string(),
        actual,
        reason,
    }
}

/// The side that blocks a comparison, and why.
struct Unjudged {
    side: &'static str,
    /// `not run`, or `unmeasured` when the side ran but reported no measured actual.
    kind: &'static str,
    reason: String,
}

fn missing_actual_reason(side: &str, view: &SideView) -> String {
    if view.status == "failed" {
        let detail = view
            .reason
            .as_deref()
            .map(|r| format!(" ({})", r.trim_end_matches('.')))
            .unwrap_or_default();
        format!(
            "The {side} failed this check without a measured result{detail}, so it cannot match the other side."
        )
    } else {
        view.reason.clone().unwrap_or_else(|| {
            format!("The {side} passed this check but did not report what it measured.")
        })
    }
}

/// Groups one check. Agreement needs the same status and the same measured actual on
/// both sides: two passes are not equal unless their actuals are, and a check with no
/// measured actual (including a run or harness failure) is never judged.
fn group_of(code: &SideView, interp: &SideView) -> (&'static str, Option<Unjudged>) {
    if code.status == "not run" {
        let reason = code.reason.clone().unwrap_or_default();
        return (
            "not compared",
            Some(Unjudged {
                side: "code",
                kind: "not run",
                reason,
            }),
        );
    }
    if interp.status == "not run" {
        let reason = interp.reason.clone().unwrap_or_default();
        return (
            "not compared",
            Some(Unjudged {
                side: "interpreter",
                kind: "not run",
                reason,
            }),
        );
    }
    if code.status != interp.status {
        return ("disagree", None);
    }
    match (&code.actual, &interp.actual) {
        (None, _) => (
            "not compared",
            Some(Unjudged {
                side: "code",
                kind: "unmeasured",
                reason: missing_actual_reason("code", code),
            }),
        ),
        (_, None) => (
            "not compared",
            Some(Unjudged {
                side: "interpreter",
                kind: "unmeasured",
                reason: missing_actual_reason("interpreter", interp),
            }),
        ),
        (Some(a), Some(b)) if same_as_reported(a, b) => ("agree", None),
        _ => ("disagree", None),
    }
}

pub struct CompareTargetsResult {
    pub stories: Vec<ExactValue>,
    pub compared: usize,
    pub agree: usize,
    pub disagree: usize,
    pub not_compared: usize,
    pub all_passed: bool,
}

pub fn compare_targets(
    code_report: &ExactValue,
    interpreter_report: Option<&ExactValue>,
) -> CompareTargetsResult {
    let mut tests = parse_interpreter_tests(interpreter_report);
    mark_unnamed_failures(&mut tests, code_report);
    let mut used = HashSet::new();
    // Which interpreter results each scenario's checks matched, per check key.
    let mut consumed: HashMap<String, HashMap<String, Matched>> = HashMap::new();
    let mut story_rows = Vec::new();
    let mut total_agree = 0usize;
    let mut total_disagree = 0usize;
    let mut total_not_compared = 0usize;
    let mut all_sides_passed = true;

    for story in code_report
        .get("stories")
        .and_then(ExactValue::as_array)
        .unwrap_or(&[])
    {
        let mut checks_out = Vec::new();
        let mut not_compared = Vec::new();
        let mut states: BTreeMap<String, String> = BTreeMap::new();
        let mut diff_steps: BTreeSet<String> = BTreeSet::new();
        let mut diff_criteria: BTreeSet<String> = BTreeSet::new();
        let mut story_disagree = 0usize;

        for step in story
            .get("steps")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
        {
            let scenario = step.get("scenario").and_then(ExactValue::as_str);
            let test = scenario.and_then(|s| tests.get(s));
            if let Some(sc) = scenario {
                used.insert(sc.to_string());
                states.insert(
                    sc.to_string(),
                    test.map(|t| t.state.clone())
                        .unwrap_or_else(|| "not reported".to_string()),
                );
            }
            let step_id = step
                .get("step_id")
                .and_then(ExactValue::as_str)
                .unwrap_or("");
            let step_checks = step
                .get("checks")
                .and_then(ExactValue::as_array)
                .unwrap_or(&[]);
            if step.get("status").and_then(ExactValue::as_str) == Some("not run")
                && step_checks.is_empty()
            {
                let mut nc = vec![
                    (
                        "scenario".to_string(),
                        scenario
                            .map(|s| ExactValue::String(s.to_string()))
                            .unwrap_or(ExactValue::Null),
                    ),
                    (
                        "step_id".to_string(),
                        ExactValue::String(step_id.to_string()),
                    ),
                    ("side".to_string(), ExactValue::String("code".to_string())),
                    (
                        "kind".to_string(),
                        ExactValue::String("not run".to_string()),
                    ),
                    (
                        "reason".to_string(),
                        ExactValue::String(
                            step.get("reason")
                                .and_then(ExactValue::as_str)
                                .unwrap_or("not run")
                                .to_string(),
                        ),
                    ),
                ];
                not_compared.push(ExactValue::Object(std::mem::take(&mut nc)));
                continue;
            }
            let mut no_scenario = HashMap::new();
            let seen = match scenario {
                Some(sc) => consumed.entry(sc.to_string()).or_default(),
                None => &mut no_scenario,
            };
            for chk in step_checks {
                let target = chk
                    .get("target")
                    .and_then(ExactValue::as_str)
                    .unwrap_or("result");
                let op = chk
                    .get("op")
                    .and_then(ExactValue::as_str)
                    .unwrap_or("equals");
                let cid = chk
                    .get("criterion_id")
                    .and_then(ExactValue::as_str)
                    .unwrap_or("");
                let path = chk.get("path").and_then(ExactValue::as_str).unwrap_or("");
                let code_status = chk
                    .get("status")
                    .and_then(ExactValue::as_str)
                    .unwrap_or("not run");
                let code_view = if code_status == "not run" {
                    SideView {
                        status: "not run".to_string(),
                        actual: None,
                        reason: Some(
                            chk.get("reason")
                                .or_else(|| step.get("reason"))
                                .and_then(ExactValue::as_str)
                                .unwrap_or("not run")
                                .to_string(),
                        ),
                    }
                } else {
                    SideView {
                        status: code_status.to_string(),
                        actual: chk.get("actual").cloned(),
                        reason: None,
                    }
                };
                let interp_view = interpreter_check_view(test, step_id, chk, seen);
                let (group, unjudged) = group_of(&code_view, &interp_view);
                match group {
                    "agree" => total_agree += 1,
                    "disagree" => {
                        total_disagree += 1;
                        story_disagree += 1;
                        diff_steps.insert(format!("{} · {step_id}", scenario.unwrap_or("")));
                        diff_criteria.insert(cid.to_string());
                    }
                    _ => {}
                }
                let mut row_entries = vec![
                    (
                        "scenario".to_string(),
                        scenario
                            .map(|s| ExactValue::String(s.to_string()))
                            .unwrap_or(ExactValue::Null),
                    ),
                    (
                        "step_id".to_string(),
                        ExactValue::String(step_id.to_string()),
                    ),
                    (
                        "criterion_id".to_string(),
                        ExactValue::String(cid.to_string()),
                    ),
                    ("target".to_string(), ExactValue::String(target.to_string())),
                    ("path".to_string(), ExactValue::String(path.to_string())),
                ];
                if let Some(jp) = chk.get("json_path").and_then(ExactValue::as_str) {
                    row_entries.push(("json_path".to_string(), ExactValue::String(jp.to_string())));
                }
                if op != "equals" {
                    row_entries.push(("op".to_string(), ExactValue::String(op.to_string())));
                }
                row_entries.push((
                    "expected".to_string(),
                    chk.get("expected").cloned().unwrap_or(ExactValue::Null),
                ));
                row_entries.push(("group".to_string(), ExactValue::String(group.to_string())));
                row_entries.push(("code".to_string(), code_view.to_exact()));
                row_entries.push(("interpreter".to_string(), interp_view.to_exact()));
                checks_out.push(ExactValue::Object(row_entries));

                if let Some(unjudged) = unjudged {
                    let mut nc = vec![
                        (
                            "scenario".to_string(),
                            scenario
                                .map(|s| ExactValue::String(s.to_string()))
                                .unwrap_or(ExactValue::Null),
                        ),
                        (
                            "step_id".to_string(),
                            ExactValue::String(step_id.to_string()),
                        ),
                        (
                            "criterion_id".to_string(),
                            ExactValue::String(cid.to_string()),
                        ),
                    ];
                    if target != "result" {
                        nc.push(("target".to_string(), ExactValue::String(target.to_string())));
                    }
                    nc.push(("path".to_string(), ExactValue::String(path.to_string())));
                    nc.push((
                        "side".to_string(),
                        ExactValue::String(unjudged.side.to_string()),
                    ));
                    nc.push((
                        "kind".to_string(),
                        ExactValue::String(unjudged.kind.to_string()),
                    ));
                    nc.push(("reason".to_string(), ExactValue::String(unjudged.reason)));
                    not_compared.push(ExactValue::Object(nc));
                }
            }
        }

        total_not_compared += not_compared.len();
        let status = if story_disagree > 0 {
            "disagree"
        } else if !not_compared.is_empty() || checks_out.is_empty() {
            "not compared"
        } else {
            "agree"
        };
        let code_status = story
            .get("status")
            .and_then(ExactValue::as_str)
            .unwrap_or("not run");
        let uniq_states: Vec<String> = states
            .values()
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let interp_status = if uniq_states.is_empty() {
            "not reported".to_string()
        } else {
            uniq_states.join(", ")
        };
        if code_status != "passed" || interp_status != "passed" {
            all_sides_passed = false;
        }
        story_rows.push(ExactValue::Object(vec![
            (
                "story".to_string(),
                story.get("story").cloned().unwrap_or(ExactValue::Null),
            ),
            ("status".to_string(), ExactValue::String(status.to_string())),
            (
                "code_status".to_string(),
                ExactValue::String(code_status.to_string()),
            ),
            (
                "interpreter_status".to_string(),
                ExactValue::String(interp_status),
            ),
            (
                "differing_steps".to_string(),
                ExactValue::Array(diff_steps.into_iter().map(ExactValue::String).collect()),
            ),
            (
                "differing_criteria".to_string(),
                ExactValue::Array(diff_criteria.into_iter().map(ExactValue::String).collect()),
            ),
            ("checks".to_string(), ExactValue::Array(checks_out)),
            ("not_compared".to_string(), ExactValue::Array(not_compared)),
        ]));
    }

    // The code never runs a prompt-only step, so the interpreter's results for it have no pair.
    let prompt_only: HashSet<(&str, &str)> = code_report
        .get("stories")
        .and_then(ExactValue::as_array)
        .unwrap_or(&[])
        .iter()
        .flat_map(|story| {
            story
                .get("steps")
                .and_then(ExactValue::as_array)
                .unwrap_or(&[])
        })
        .filter(|step| {
            step.get("status").and_then(ExactValue::as_str) == Some("skipped_prompt_only")
        })
        .filter_map(|step| {
            step.get("scenario")?
                .as_str()
                .zip(step.get("step_id")?.as_str())
        })
        .collect();
    let mut surplus = Vec::new();
    for (scenario, test) in &tests {
        if !used.contains(scenario)
            || test.jit_refusal.is_some()
            || !matches!(test.state.as_str(), "passed" | "failed")
        {
            continue;
        }
        let used_counts = consumed.get(scenario);
        for (key, (count, sample)) in &test.reported {
            let took = used_counts
                .and_then(|m| m.get(key))
                .map_or(0, Matched::count);
            let step_id = sample
                .get("step_id")
                .and_then(ExactValue::as_str)
                .unwrap_or("");
            if *count <= took || prompt_only.contains(&(scenario.as_str(), step_id)) {
                continue;
            }
            let more = count - took;
            let field = |name: &str| sample.get(name).cloned().unwrap_or(ExactValue::Null);
            surplus.push(ExactValue::Object(vec![
                ("scenario".to_string(), ExactValue::String(scenario.clone())),
                ("step_id".to_string(), field("step_id")),
                ("criterion_id".to_string(), field("criterion_id")),
                (
                    "target".to_string(),
                    sample
                        .get("target")
                        .cloned()
                        .unwrap_or_else(|| ExactValue::String("result".to_string())),
                ),
                ("path".to_string(), field("path")),
                (
                    "side".to_string(),
                    ExactValue::String("interpreter".to_string()),
                ),
                ("kind".to_string(), ExactValue::String("extra".to_string())),
                (
                    "reason".to_string(),
                    ExactValue::String(format!(
                        "The interpreter reported {more} result{} that the code has no matching check for.",
                        if more == 1 { "" } else { "s" }
                    )),
                ),
            ]));
        }
    }
    if !surplus.is_empty() {
        all_sides_passed = false;
        total_not_compared += surplus.len();
        story_rows.push(ExactValue::Object(vec![
            ("story".to_string(), ExactValue::Null),
            (
                "status".to_string(),
                ExactValue::String("not compared".to_string()),
            ),
            (
                "code_status".to_string(),
                ExactValue::String("not run".to_string()),
            ),
            (
                "interpreter_status".to_string(),
                ExactValue::String("reported".to_string()),
            ),
            ("differing_steps".to_string(), ExactValue::Array(Vec::new())),
            (
                "differing_criteria".to_string(),
                ExactValue::Array(Vec::new()),
            ),
            ("checks".to_string(), ExactValue::Array(Vec::new())),
            ("not_compared".to_string(), ExactValue::Array(surplus)),
        ]));
    }

    let extra: Vec<String> = tests
        .keys()
        .filter(|k| !used.contains(*k))
        .cloned()
        .collect();
    if !extra.is_empty() {
        all_sides_passed = false;
        total_not_compared += extra.len();
        let nc = extra
            .into_iter()
            .map(|sc| {
                ExactValue::Object(vec![
                    ("scenario".to_string(), ExactValue::String(sc)),
                    ("step_id".to_string(), ExactValue::Null),
                    ("side".to_string(), ExactValue::String("code".to_string())),
                    (
                        "kind".to_string(),
                        ExactValue::String("not run".to_string()),
                    ),
                    (
                        "reason".to_string(),
                        ExactValue::String("Code did not select this scenario.".to_string()),
                    ),
                ])
            })
            .collect();
        story_rows.push(ExactValue::Object(vec![
            ("story".to_string(), ExactValue::Null),
            (
                "status".to_string(),
                ExactValue::String("not compared".to_string()),
            ),
            (
                "code_status".to_string(),
                ExactValue::String("not run".to_string()),
            ),
            (
                "interpreter_status".to_string(),
                ExactValue::String("reported".to_string()),
            ),
            ("differing_steps".to_string(), ExactValue::Array(Vec::new())),
            (
                "differing_criteria".to_string(),
                ExactValue::Array(Vec::new()),
            ),
            ("checks".to_string(), ExactValue::Array(Vec::new())),
            ("not_compared".to_string(), ExactValue::Array(nc)),
        ]));
    }

    CompareTargetsResult {
        stories: story_rows,
        compared: total_agree + total_disagree,
        agree: total_agree,
        disagree: total_disagree,
        not_compared: total_not_compared,
        all_passed: all_sides_passed,
    }
}

fn show_exact(v: Option<&ExactValue>) -> String {
    let Some(val) = v else {
        return "missing".to_string();
    };
    let text = stringify_exact_json(val);
    match text.char_indices().nth(200) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text,
    }
}

fn render_text_report(report: &ExactValue) -> String {
    let summary = report.get("summary");
    let compared = summary
        .and_then(|s| s.get("compared"))
        .and_then(ExactValue::as_exact_bigint)
        .map(|b| b.to_decimal_string())
        .unwrap_or_else(|| "0".to_string());
    let disagree = summary
        .and_then(|s| s.get("disagree"))
        .and_then(ExactValue::as_exact_bigint)
        .map(|b| b.to_decimal_string())
        .unwrap_or_else(|| "0".to_string());
    let agree = summary
        .and_then(|s| s.get("agree"))
        .and_then(ExactValue::as_exact_bigint)
        .map(|b| b.to_decimal_string())
        .unwrap_or_else(|| "0".to_string());
    let not_compared = summary
        .and_then(|s| s.get("not_compared"))
        .and_then(ExactValue::as_exact_bigint)
        .map(|b| b.to_decimal_string())
        .unwrap_or_else(|| "0".to_string());
    let calls_str = match report.get("interpreter").and_then(|i| i.get("calls")) {
        Some(ExactValue::Int(b)) => {
            let ds = b.to_decimal_string();
            format!("{ds} interpreter call{}", if ds == "1" { "" } else { "s" })
        }
        _ => "interpreter calls unknown".to_string(),
    };
    let checks_lbl = if compared == "1" { "check" } else { "checks" };
    let mut lines = vec![format!(
        "Target both: {compared} {checks_lbl} compared · {disagree} disagree · {agree} agree · {not_compared} not compared · {calls_str}"
    )];
    for story in report
        .get("stories")
        .and_then(ExactValue::as_array)
        .unwrap_or(&[])
    {
        let status = story
            .get("status")
            .and_then(ExactValue::as_str)
            .unwrap_or("not compared")
            .to_ascii_uppercase();
        let name = story
            .get("story")
            .and_then(ExactValue::as_str)
            .unwrap_or("(interpreter only)");
        let ist = story
            .get("interpreter_status")
            .and_then(ExactValue::as_str)
            .unwrap_or("not reported");
        let cst = story
            .get("code_status")
            .and_then(ExactValue::as_str)
            .unwrap_or("not run");
        lines.push(format!(
            "{status:<12}  {name}  (interpreter {ist}, code {cst})"
        ));
        for chk in story
            .get("checks")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
            .iter()
            .filter(|c| c.get("group").and_then(ExactValue::as_str) == Some("disagree"))
        {
            let op = chk
                .get("op")
                .and_then(ExactValue::as_str)
                .unwrap_or("equals");
            let target = chk
                .get("target")
                .and_then(ExactValue::as_str)
                .unwrap_or("result");
            let tpref = if target != "result" {
                format!("{target}:")
            } else {
                String::new()
            };
            let fmt_side = |side: Option<&ExactValue>| -> String {
                let st = side
                    .and_then(|s| s.get("status"))
                    .and_then(ExactValue::as_str)
                    .unwrap_or("");
                if st != "passed" {
                    return show_exact(side.and_then(|s| s.get("actual")));
                }
                if let Some(a) = side.and_then(|s| s.get("actual")) {
                    format!("passed ({})", show_exact(Some(a)))
                } else {
                    "passed".to_string()
                }
            };
            let exp_label = if op == "equals" {
                format!("expected {}", show_exact(chk.get("expected")))
            } else {
                format!("expected ({op}) {}", show_exact(chk.get("expected")))
            };
            lines.push(format!(
                "  {} · step {} · {} {}{}: {}, interpreter {}, code {}",
                chk.get("scenario")
                    .and_then(ExactValue::as_str)
                    .unwrap_or(""),
                chk.get("step_id")
                    .and_then(ExactValue::as_str)
                    .unwrap_or(""),
                chk.get("criterion_id")
                    .and_then(ExactValue::as_str)
                    .unwrap_or(""),
                tpref,
                chk.get("path").and_then(ExactValue::as_str).unwrap_or(""),
                exp_label,
                fmt_side(chk.get("interpreter")),
                fmt_side(chk.get("code"))
            ));
        }
        for item in story
            .get("not_compared")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
        {
            let target = item
                .get("target")
                .and_then(ExactValue::as_str)
                .unwrap_or("result");
            let tpref = if target != "result" {
                format!("{target}:")
            } else {
                String::new()
            };
            let mut where_parts = Vec::new();
            if let Some(sc) = item.get("scenario").and_then(ExactValue::as_str) {
                where_parts.push(sc.to_string());
            }
            if let Some(sid) = item.get("step_id").and_then(ExactValue::as_str) {
                if Some(sid) != item.get("scenario").and_then(ExactValue::as_str) {
                    where_parts.push(format!("step {sid}"));
                }
            }
            if let Some(cid) = item.get("criterion_id").and_then(ExactValue::as_str) {
                where_parts.push(format!(
                    "{cid} {tpref}{}",
                    item.get("path").and_then(ExactValue::as_str).unwrap_or("")
                ));
            }
            lines.push(format!(
                "  {}: not compared: {} {}: {}",
                where_parts.join(" · "),
                item.get("side").and_then(ExactValue::as_str).unwrap_or(""),
                item.get("kind")
                    .and_then(ExactValue::as_str)
                    .unwrap_or("not run"),
                item.get("reason")
                    .and_then(ExactValue::as_str)
                    .unwrap_or("")
            ));
        }
    }
    let interp_exit = report
        .get("interpreter")
        .and_then(|i| i.get("exit_code"))
        .and_then(ExactValue::as_exact_bigint)
        .and_then(|b| b.to_decimal_string().parse::<i32>().ok())
        .unwrap_or(0);
    let interp_rows = report
        .get("interpreter")
        .and_then(|i| i.get("rows"))
        .and_then(ExactValue::as_exact_bigint)
        .and_then(|b| b.to_decimal_string().parse::<usize>().ok())
        .unwrap_or(0);
    if interp_exit != 0 && interp_rows == 0 {
        lines.push(format!(
            "The interpreter run did not report results (exit {interp_exit}); its messages are above."
        ));
    }
    format!("{}\n", lines.join("\n"))
}

/// The `--json` summary rows do not carry what each check measured. The runner sends
/// those checks separately; put them on each row as `all_checks` (replacing any other
/// check list) so the comparator sees one measured list per scenario.
fn with_measured_checks(report: ExactValue, measured: Option<&ExactValue>) -> ExactValue {
    let Some(measured_rows) = measured.and_then(ExactValue::as_array) else {
        return report;
    };
    let ExactValue::Object(mut entries) = report else {
        return report;
    };
    for (key, value) in entries.iter_mut() {
        if key != "rows" {
            continue;
        }
        let ExactValue::Array(rows) = value else {
            continue;
        };
        for row in rows.iter_mut() {
            let Some(test) = row.get("test").and_then(ExactValue::as_str) else {
                continue;
            };
            let Some(checks) = measured_rows
                .iter()
                .find(|m| m.get("test").and_then(ExactValue::as_str) == Some(test))
                .and_then(|m| m.get("all_checks"))
                .cloned()
            else {
                continue;
            };
            if let ExactValue::Object(fields) = row {
                fields.retain(|(name, value)| match name.as_str() {
                    "all_checks" | "passed_checks" | "steps" => false,
                    "checks" => !matches!(value, ExactValue::Array(_)),
                    _ => true,
                });
                fields.push(("all_checks".to_string(), checks));
            }
        }
    }
    ExactValue::Object(entries)
}

pub fn read_last_batch_id(state_dir: &Path, real_root: &Path) -> Option<String> {
    let key = repo_state_key(real_root);
    let path = state_dir.join("repos").join(format!("{key}.json"));
    let raw = fs::read_to_string(&path).ok()?;
    let val: serde_json::Value = serde_json::from_str(&raw).ok()?;
    val.get("last_batch")
        .or_else(|| val.get("lastBatch"))
        .and_then(|v| v.as_str())
        .filter(|s| !s.is_empty())
        .map(String::from)
}

pub fn run_target_both(
    cwd: &Path,
    words: &[String],
    opts: &TargetBothOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let code_res = execute_code_test(
        cwd,
        words,
        &CodeTestOptions {
            ports: opts.ports.clone(),
            exclude_fixture_projects: opts.exclude_fixture_projects,
            ..CodeTestOptions::default()
        },
        env,
        true,
    );
    if let Some(err) = code_res.error {
        write_stderr_safe(&format!("{err}\n"));
        return 2;
    }
    let Some(code_report) = code_res.report else {
        write_stderr_safe("The code run did not produce a report.\n");
        return 3;
    };
    let Some(repo_root) = code_res.root.as_deref() else {
        write_stderr_safe("No Git project root is available.\n");
        return 2;
    };
    let pretty_code = format!("{}\n", stringify_exact_json_pretty(&code_report, 2));
    if !write_local_report(repo_root, &["code-test", "latest.json"], &pretty_code) {
        return 1;
    }

    // Run interpreter side with --no-jit enforced and read exact-BigInt summary JSON from saved batch.
    let state_dir = resolve_runtime_state_dir(env, Some(cwd), false, true).ok();
    let real_root = git_root(cwd)
        .and_then(|r| fs::canonicalize(&r).ok().or(Some(r)))
        .unwrap_or_else(|| repo_root.to_path_buf());
    let prev_batch = state_dir
        .as_deref()
        .and_then(|sd| read_last_batch_id(sd, &real_root));

    // P1-7: When running inside Code Space JIT verification (`PDD_JIT_VERIFY=1`) with a staged
    // fingerprinted Interpreter measurement snapshot (and not `--fresh`), reuse the exact
    // complete measured Interpreter report with ZERO additional Interpreter service calls!
    let jit_cache_spec = (env.get("PDD_JIT_VERIFY").map(String::as_str) == Some("1")
        && !opts.fresh)
        .then(|| {
            let path = env.get("PDD_JIT_INTERP_CACHE_FILE")?.as_str();
            let fp = env.get("PDD_JIT_INTERP_CACHE_FP")?.as_str();
            (!path.is_empty() && !fp.is_empty()).then_some((path, fp))
        })
        .flatten();

    let cached_interp: Option<(i32, ExactValue)> = jit_cache_spec.and_then(|(path, fp)| {
        let raw = fs::read_to_string(path).ok()?;
        let val = parse_exact_json(&raw).ok()?;
        if val.get("fingerprint").and_then(ExactValue::as_str) != Some(fp) {
            return None;
        }
        if val.get("exit_code").and_then(ExactValue::as_exact_bigint) != Some(BigInt::zero()) {
            return None;
        }
        let report = val.get("report")?.clone();
        let rows = report.get("rows").and_then(ExactValue::as_array)?;
        if rows.is_empty() || rows.iter().any(|r| interpreter_jit_refusal(r).is_some()) {
            return None;
        }
        Some((0, report))
    });

    let mut reused_batch = false;
    let (interp_exit, summary, interp_report): (i32, Option<String>, Option<ExactValue>) =
        if let Some((exit, report)) = cached_interp {
            let raw_summary = stringify_exact_json(&report);
            (exit, Some(raw_summary), Some(report))
        } else {
            let check_opts = CheckOptions {
                json: true,
                fresh: opts.fresh,
                max_calls: opts.max_calls,
                timeout_secs: opts.timeout_secs,
                exclude_fixture_projects: opts.exclude_fixture_projects,
                ..CheckOptions::default()
            };
            let check_ext = CheckOptionsExt {
                base: check_opts,
                suppress_stdout: true,
                ..CheckOptionsExt::default()
            };
            let run = run_check_for_comparison(cwd, words, &check_ext, env);
            let (exit, summary) = (run.exit, run.summary);
            let measured = run
                .measured
                .as_deref()
                .and_then(|raw| parse_exact_json(raw).ok());

            let report: Option<ExactValue> = summary
                .as_deref()
                .and_then(|raw| parse_exact_json(raw).ok())
                .or_else(|| {
                    let sd = state_dir.as_deref()?;
                    let cur_batch = read_last_batch_id(sd, &real_root)?;
                    reused_batch = Some(&cur_batch) == prev_batch.as_ref();
                    if reused_batch && exit != 0 {
                        return None;
                    }
                    let summary_path = sd.join("batches").join(&cur_batch).join("summary.json");
                    let raw = fs::read_to_string(&summary_path).ok()?;
                    parse_exact_json(&raw).ok()
                })
                .map(|report| with_measured_checks(report, measured.as_ref()));

            if exit == 0 {
                if let (Some((cache_path, fp)), Some(rep)) = (jit_cache_spec, report.as_ref()) {
                    let rows_ok =
                        rep.get("rows")
                            .and_then(ExactValue::as_array)
                            .is_some_and(|rows| {
                                !rows.is_empty()
                                    && rows.iter().all(|r| interpreter_jit_refusal(r).is_none())
                            });
                    if rows_ok {
                        let envelope = vec![
                            (
                                "fingerprint".to_string(),
                                ExactValue::String(fp.to_string()),
                            ),
                            ("exit_code".to_string(), ExactValue::Int(BigInt::zero())),
                            ("report".to_string(), rep.clone()),
                        ];
                        let serialized = stringify_exact_json(&ExactValue::Object(envelope));
                        if let Some(parent) = Path::new(cache_path).parent() {
                            let _ = fs::create_dir_all(parent);
                        }
                        let tmp_path = format!("{cache_path}.tmp.{}", std::process::id());
                        if fs::write(&tmp_path, serialized).is_ok() {
                            let _ = fs::rename(&tmp_path, cache_path);
                        }
                    }
                }
            }
            (exit, summary, report)
        };

    let rows_opt = interp_report
        .as_ref()
        .and_then(|r| r.get("rows"))
        .and_then(ExactValue::as_array);
    // Saved batches can be reused for comparison. Only this invocation's
    // completed rows identify an engine that actually ran.
    let interpreter_ran = !reused_batch
        && rows_opt.is_some_and(|rows| {
            rows.iter().any(|row| {
                matches!(
                    row.get("state").and_then(ExactValue::as_str),
                    Some("passed" | "failed")
                ) && interpreter_jit_refusal(row).is_none()
            })
        });
    match (code_res.executed, interpreter_ran) {
        (true, true) => write_stderr_safe("local code + Interpreter\n"),
        (true, false) => write_stderr_safe("local code\n"),
        (false, true) => write_stderr_safe("Interpreter\n"),
        (false, false) => {}
    }
    let compared = compare_targets(
        &code_report,
        if rows_opt.is_some() {
            interp_report.as_ref()
        } else {
            None
        },
    );
    let calls_val = match rows_opt {
        Some(rows) => {
            if rows.iter().all(|r| {
                r.get("calls")
                    .and_then(ExactValue::as_exact_bigint)
                    .is_some()
            }) {
                let mut total = BigInt::zero();
                for r in rows {
                    if let Some(c) = r.get("calls").and_then(ExactValue::as_exact_bigint) {
                        total = total.add_exact(&c);
                    }
                }
                ExactValue::Int(total)
            } else {
                ExactValue::Null
            }
        }
        None => ExactValue::Int(BigInt::zero()),
    };

    let report = ExactValue::Object(vec![
        ("target".to_string(), ExactValue::String("both".to_string())),
        (
            "commit".to_string(),
            code_report
                .get("commit")
                .cloned()
                .unwrap_or(ExactValue::Null),
        ),
        (
            "dirty".to_string(),
            code_report
                .get("dirty")
                .cloned()
                .unwrap_or(ExactValue::Null),
        ),
        (
            "summary".to_string(),
            ExactValue::Object(vec![
                (
                    "compared".to_string(),
                    ExactValue::Int(BigInt::from_u64(compared.compared as u64)),
                ),
                (
                    "agree".to_string(),
                    ExactValue::Int(BigInt::from_u64(compared.agree as u64)),
                ),
                (
                    "disagree".to_string(),
                    ExactValue::Int(BigInt::from_u64(compared.disagree as u64)),
                ),
                (
                    "not_compared".to_string(),
                    ExactValue::Int(BigInt::from_u64(compared.not_compared as u64)),
                ),
            ]),
        ),
        (
            "interpreter".to_string(),
            ExactValue::Object(vec![
                (
                    "exit_code".to_string(),
                    ExactValue::Int(BigInt::from_i64(interp_exit as i64)),
                ),
                (
                    "batch".to_string(),
                    interp_report
                        .as_ref()
                        .and_then(|r| r.get("batch"))
                        .cloned()
                        .unwrap_or(ExactValue::Null),
                ),
                ("calls".to_string(), calls_val),
                (
                    "rows".to_string(),
                    rows_opt
                        .map(|r| ExactValue::Int(BigInt::from_u64(r.len() as u64)))
                        .unwrap_or(ExactValue::Null),
                ),
            ]),
        ),
        ("stories".to_string(), ExactValue::Array(compared.stories)),
    ]);

    if opts.json {
        let rendered = if let Some(ref extra) = opts.stale_summary {
            super::merge_json_extra(&stringify_exact_json(&report), extra)
        } else {
            stringify_exact_json(&report)
        };
        let _ = write_stdout_epipe_safe(&format!("{rendered}\n"));
    } else {
        let _ = write_stdout_epipe_safe(&render_text_report(&report));
    }

    if (rows_opt.is_none_or(|r| r.is_empty()) || compared.compared == 0) && interp_exit != 0 {
        if interp_exit == 1 {
            if let Some(verification) = code_res.verification {
                verification.save_failed(VerificationScope::Both, &checked_scenarios(&code_report));
            }
        }
        return interp_exit;
    }
    let has_commit = report
        .get("commit")
        .and_then(ExactValue::as_str)
        .is_some_and(|s| !s.is_empty());
    let passed = interp_exit == 0
        && has_commit
        && compared.disagree == 0
        && compared.not_compared == 0
        && compared.compared > 0
        && compared.all_passed;
    if passed {
        if interp_exit == 0 && code_res.exit == 0 {
            if let (Some(verification), Some(summary)) = (code_res.verification, summary) {
                let code_tests = checked_scenarios(&code_report);
                let hosted_tests = passed_tests(&summary);
                verification.save_passed(
                    VerificationScope::Both,
                    &code_tests.intersection(&hosted_tests).cloned().collect(),
                );
            }
        }
        0
    } else {
        if let Some(verification) = code_res.verification {
            verification.save_failed(VerificationScope::Both, &checked_scenarios(&code_report));
        }
        1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exact(text: &str) -> ExactValue {
        parse_exact_json(text).expect("test JSON parses")
    }

    /// One Story with one scenario. `steps` is a JSON array of code steps.
    fn code_report(steps: &str) -> ExactValue {
        exact(&format!(
            r#"{{"commit":"abc","stories":[{{"story":"Checkout","status":"passed","steps":{steps}}}]}}"#
        ))
    }

    /// One interpreter row for the same scenario.
    fn interp_report(state: &str, all_checks: &str, failed_checks: &str) -> ExactValue {
        exact(&format!(
            r#"{{"rows":[{{"test":"tests/checkout.json","state":"{state}","all_checks":{all_checks},"failed_checks":{failed_checks}}}]}}"#
        ))
    }

    fn checks(result: &CompareTargetsResult) -> Vec<(String, String)> {
        let mut out = Vec::new();
        for story in &result.stories {
            for chk in story
                .get("checks")
                .and_then(ExactValue::as_array)
                .unwrap_or(&[])
            {
                out.push((
                    chk.get("path")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("")
                        .to_string(),
                    chk.get("group")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("")
                        .to_string(),
                ));
            }
        }
        out
    }

    fn not_compared(result: &CompareTargetsResult) -> Vec<(String, String, String)> {
        let mut out = Vec::new();
        for story in &result.stories {
            for item in story
                .get("not_compared")
                .and_then(ExactValue::as_array)
                .unwrap_or(&[])
            {
                out.push((
                    item.get("side")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("")
                        .to_string(),
                    item.get("kind")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("")
                        .to_string(),
                    item.get("reason")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("")
                        .to_string(),
                ));
            }
        }
        out
    }

    const ONE_STEP: &str = r#"[{"scenario":"tests/checkout.json","step_id":"one","status":"passed","checks":[
        {"criterion_id":"AC1","path":"/total","status":"passed","expected":14,"actual":14}
    ]}]"#;

    #[test]
    fn matching_measured_results_still_agree() {
        let code = code_report(ONE_STEP);
        let interp = interp_report(
            "passed",
            r#"[{"step_id":"one","criterion_id":"AC1","target":"result","path":"/total","expected":14,"actual":14,"passed":true}]"#,
            "[]",
        );
        let r = compare_targets(&code, Some(&interp));
        assert_eq!((r.agree, r.disagree, r.not_compared), (1, 0, 0));
        assert!(r.all_passed);
    }

    #[test]
    fn two_passing_checks_with_different_actuals_disagree() {
        // Both totals are positive, so `greater_than 0` passes on both sides, but they differ.
        // The stdout check passes on both sides, but one lost its newline.
        // Integers above 2^53 must stay exact.
        let code = code_report(
            r#"[{"scenario":"tests/checkout.json","step_id":"one","status":"passed","checks":[
                {"criterion_id":"AC1","path":"/total","op":"greater_than","status":"passed","expected":0,"actual":14},
                {"criterion_id":"AC1","path":"/stdout","status":"passed","expected":"ok\n","actual":"ok\n"},
                {"criterion_id":"AC1","path":"/big","status":"passed","expected":9007199254740993,"actual":9007199254740993}
            ]}]"#,
        );
        let interp = interp_report(
            "passed",
            r#"[
                {"step_id":"one","criterion_id":"AC1","target":"result","path":"/total","op":"greater_than","expected":0,"actual":15,"passed":true},
                {"step_id":"one","criterion_id":"AC1","target":"result","path":"/stdout","expected":"ok\n","actual":"ok","passed":true},
                {"step_id":"one","criterion_id":"AC1","target":"result","path":"/big","expected":9007199254740993,"actual":9007199254740992,"passed":true}
            ]"#,
            "[]",
        );
        let r = compare_targets(&code, Some(&interp));
        assert_eq!(
            checks(&r),
            vec![
                ("/total".to_string(), "disagree".to_string()),
                ("/stdout".to_string(), "disagree".to_string()),
                ("/big".to_string(), "disagree".to_string()),
            ]
        );
    }

    #[test]
    fn a_passed_check_without_a_measured_actual_is_not_judged() {
        // Neither side may borrow `expected` as its actual. A missing step on the
        // interpreter side leaves its checks without a measurement.
        let code = code_report(
            r#"[
                {"scenario":"tests/checkout.json","step_id":"one","status":"passed","checks":[
                    {"criterion_id":"AC1","path":"/total","status":"passed","expected":14,"actual":14}
                ]},
                {"scenario":"tests/checkout.json","step_id":"two","status":"passed","checks":[
                    {"criterion_id":"AC2","path":"/note","status":"passed","expected":null,"actual":null}
                ]}
            ]"#,
        );
        let interp = interp_report(
            "passed",
            r#"[{"step_id":"one","criterion_id":"AC1","target":"result","path":"/total","expected":14,"passed":true}]"#,
            "[]",
        );
        let r = compare_targets(&code, Some(&interp));
        assert_eq!((r.agree, r.disagree, r.not_compared), (0, 0, 2));
        let nc = not_compared(&r);
        assert!(
            nc.iter()
                .all(|(side, kind, _)| side == "interpreter" && kind == "unmeasured"),
            "{nc:?}"
        );
        assert!(
            nc[0].2.contains("did not report what it measured"),
            "{nc:?}"
        );
    }

    #[test]
    fn two_harness_failures_without_actuals_are_not_agreement() {
        let code = code_report(
            r#"[{"scenario":"tests/checkout.json","step_id":"one","status":"failed","checks":[
                {"criterion_id":"AC1","path":"/total","status":"failed","expected":14,"reason":"spawn failed"}
            ]}]"#,
        );
        let fail = r#"[{"step_id":"one","criterion_id":"AC1","target":"result","path":"/total","expected":14,"passed":false}]"#;
        let interp = interp_report("failed", fail, fail);
        let r = compare_targets(&code, Some(&interp));
        assert_eq!((r.agree, r.disagree, r.not_compared), (0, 0, 1));
        let nc = not_compared(&r);
        assert_eq!((nc[0].0.as_str(), nc[0].1.as_str()), ("code", "unmeasured"));
        assert!(nc[0].2.contains("without a measured result"), "{nc:?}");
    }

    #[test]
    fn a_duplicated_or_extra_interpreter_result_is_not_ignored() {
        let code = code_report(ONE_STEP);
        let interp = interp_report(
            "passed",
            r#"[
                {"step_id":"one","criterion_id":"AC1","target":"result","path":"/total","expected":14,"actual":14,"passed":true},
                {"step_id":"one","criterion_id":"AC1","target":"result","path":"/total","expected":14,"actual":14,"passed":true},
                {"step_id":"two","criterion_id":"AC1","target":"world","path":"/writes","expected":1,"actual":2,"passed":true}
            ]"#,
            "[]",
        );
        let r = compare_targets(&code, Some(&interp));
        assert_eq!(r.agree, 1);
        assert_eq!(r.not_compared, 2, "{:?}", not_compared(&r));
        let nc = not_compared(&r);
        assert!(
            nc.iter().all(|(side, kind, reason)| side == "interpreter"
                && kind == "extra"
                && reason.contains("code has no matching check")),
            "{nc:?}"
        );
    }

    /// Two checks on one path: `equals` and `contains`.
    const EQUALS_AND_CONTAINS: &str = r#"[{"scenario":"tests/checkout.json","step_id":"one","status":"passed","checks":[
        {"criterion_id":"AC1","path":"/stdout","status":"passed","expected":"hello\n","actual":"hello\n"},
        {"criterion_id":"AC1","path":"/stdout","op":"contains","status":"passed","expected":"hell","actual":"hello\n"}
    ]}]"#;

    #[test]
    fn a_duplicate_result_cannot_stand_in_for_a_different_check_on_the_same_path() {
        let code = code_report(EQUALS_AND_CONTAINS);
        let contains = r#"{"step_id":"one","criterion_id":"AC1","target":"result","path":"/stdout","op":"contains","expected":"hell","actual":"hello\n","passed":true}"#;
        let interp = interp_report("passed", &format!("[{contains},{contains}]"), "[]");
        let r = compare_targets(&code, Some(&interp));
        assert_eq!(r.agree, 1, "{:?}", not_compared(&r));
        assert!(!r.all_passed);
        let nc = not_compared(&r);
        assert_eq!(r.not_compared, 2, "{nc:?}");
        assert!(
            nc.iter()
                .any(|(side, kind, _)| side == "interpreter" && kind == "extra"),
            "{nc:?}"
        );
        assert!(
            nc.iter()
                .any(|(_, _, reason)| reason.contains("did not report this check")),
            "{nc:?}"
        );
    }

    #[test]
    fn two_different_checks_on_the_same_path_each_match_their_own_result() {
        let code = code_report(EQUALS_AND_CONTAINS);
        // Reported in the other order, to show matching does not rely on order.
        let interp = interp_report(
            "passed",
            r#"[
                {"step_id":"one","criterion_id":"AC1","target":"result","path":"/stdout","op":"contains","expected":"hell","actual":"hello\n","passed":true},
                {"step_id":"one","criterion_id":"AC1","target":"result","path":"/stdout","op":"equals","expected":"hello\n","actual":"hello\n","passed":true}
            ]"#,
            "[]",
        );
        let r = compare_targets(&code, Some(&interp));
        assert_eq!((r.agree, r.disagree, r.not_compared), (2, 0, 0));
        assert!(r.all_passed);
    }

    #[test]
    fn a_shortened_or_hidden_value_matches_only_what_it_could_have_been() {
        let long = |tail: &str| format!("{}{tail}", "x".repeat(256));
        let list = |n: usize, third: usize| -> String {
            let items: Vec<_> = (0..n)
                .map(|i| if i == 2 { third } else { i }.to_string())
                .collect();
            items.join(",")
        };
        let cut_list = format!(r#"[{},{{"[TRUNCATED]":8}}]"#, list(32, 2));
        for (own, reported, same) in [
            (
                format!(r#""{}""#, long("y")),
                format!(r#""{}""#, long("…")),
                true,
            ),
            (
                format!(r#""{}""#, long("")),
                format!(r#""{}""#, long("…")),
                false,
            ),
            (
                format!(r#""z{}""#, long("")),
                format!(r#""{}""#, long("…")),
                false,
            ),
            (format!("[{}]", list(40, 2)), cut_list.clone(), true),
            (format!("[{}]", list(40, 9)), cut_list.clone(), false),
            (format!("[{}]", list(41, 2)), cut_list, false),
            (
                r#"{"a":1,"cookie":"c"}"#.into(),
                r#"{"a":1,"cookie":"[REDACTED]"}"#.into(),
                true,
            ),
            (
                r#"{"a":2,"cookie":"c"}"#.into(),
                r#"{"a":1,"cookie":"[REDACTED]"}"#.into(),
                false,
            ),
            (
                r#"{"a":1}"#.into(),
                r#"{"a":1,"cookie":"[REDACTED]"}"#.into(),
                false,
            ),
            (
                r#""wrote /tmp/a.txt ok""#.into(),
                r#""wrote [server-path] ok""#.into(),
                true,
            ),
            (
                r#""wrote /tmp/a.txt no""#.into(),
                r#""wrote [server-path] ok""#.into(),
                false,
            ),
            (r#""\u001b[31mred""#.into(), r#""[31mred""#.into(), true),
            (r#""ok\n""#.into(), r#""ok""#.into(), false),
        ] {
            assert_eq!(
                same_as_reported(&exact(&own), &exact(&reported)),
                same,
                "{own} / {reported}"
            );
        }
    }
}
