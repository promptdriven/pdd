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

struct InterpTest {
    state: String,
    jit_refusal: Option<String>,
    failed: HashMap<String, Vec<ExactValue>>,
    passed_actuals: HashMap<String, Vec<ExactValue>>,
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
        let failed_list = row
            .get("failed_checks")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[]);
        for chk in failed_list {
            let Some(sid) = chk.get("step_id").and_then(ExactValue::as_str) else {
                continue;
            };
            let key = check_key(sid, chk);
            failed.entry(key).or_default().push(chk.clone());
        }

        let mut passed_actuals: HashMap<String, Vec<ExactValue>> = HashMap::new();
        let mut record_measured = |step_id: &str, chk: &ExactValue| {
            if let Some(actual) = chk.get("actual") {
                let key = check_key(step_id, chk);
                passed_actuals.entry(key).or_default().push(actual.clone());
            }
        };
        if let Some(pc) = row.get("passed_checks").and_then(ExactValue::as_array) {
            for chk in pc {
                if let Some(sid) = chk.get("step_id").and_then(ExactValue::as_str) {
                    record_measured(sid, chk);
                }
            }
        }
        if let Some(all_chks) = row
            .get("all_checks")
            .or_else(|| row.get("checks"))
            .and_then(ExactValue::as_array)
        {
            for chk in all_chks {
                let passed = chk.get("passed").and_then(ExactValue::as_bool) == Some(true)
                    || chk.get("status").and_then(ExactValue::as_str) == Some("passed");
                if passed {
                    if let Some(sid) = chk.get("step_id").and_then(ExactValue::as_str) {
                        record_measured(sid, chk);
                    }
                }
            }
        }
        if let Some(steps) = row.get("steps").and_then(ExactValue::as_array) {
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
                passed_actuals,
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

fn interpreter_check_view(
    test: Option<&InterpTest>,
    step_id: &str,
    check: &ExactValue,
    seen: &mut HashMap<String, usize>,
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
    let idx = *seen.get(&key).unwrap_or(&0);
    seen.insert(key.clone(), idx + 1);

    if test.state == "failed" {
        if let Some(list) = test.failed.get(&key) {
            if let Some(fc) = list.get(idx) {
                return SideView {
                    status: "failed".to_string(),
                    actual: fc.get("actual").cloned(),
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
    if let Some(list) = test.passed_actuals.get(&key) {
        if let Some(actual) = list.get(idx) {
            return SideView {
                status: "passed".to_string(),
                actual: Some(actual.clone()),
                reason: None,
            };
        }
    }
    let op = check
        .get("op")
        .and_then(ExactValue::as_str)
        .unwrap_or("equals");
    if op == "equals" {
        SideView {
            status: "passed".to_string(),
            actual: check.get("expected").cloned(),
            reason: None,
        }
    } else {
        SideView {
            status: "passed".to_string(),
            actual: None,
            reason: None,
        }
    }
}

fn group_of(code: &SideView, interp: &SideView) -> &'static str {
    if code.status == "not run" || interp.status == "not run" {
        return "not compared";
    }
    if code.status != interp.status {
        return "disagree";
    }
    if code.status == "failed" {
        let same_actual = match (&code.actual, &interp.actual) {
            (Some(a), Some(b)) => exact_deep_eq(a, b),
            (None, None) => true,
            _ => false,
        };
        if !same_actual {
            return "disagree";
        }
    }
    "agree"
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
            let mut seen = HashMap::new();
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
                let interp_view = interpreter_check_view(test, step_id, chk, &mut seen);
                let group = group_of(&code_view, &interp_view);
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

                if group == "not compared" {
                    let code_unrun = code_view.status == "not run";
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
                        ExactValue::String(
                            if code_unrun { "code" } else { "interpreter" }.to_string(),
                        ),
                    ));
                    nc.push((
                        "reason".to_string(),
                        ExactValue::String(if code_unrun {
                            code_view.reason.unwrap_or_default()
                        } else {
                            interp_view.reason.unwrap_or_default()
                        }),
                    ));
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
    if text.len() > 200 {
        format!("{}…", &text[..200])
    } else {
        text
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
                if op == "equals" {
                    return "as expected".to_string();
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
                "  {}: not compared: {} not run: {}",
                where_parts.join(" · "),
                item.get("side").and_then(ExactValue::as_str).unwrap_or(""),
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

fn read_last_batch_id(state_dir: &Path, real_root: &Path) -> Option<String> {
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

    let check_opts = CheckOptions {
        json: true,
        fresh: opts.fresh,
        max_calls: opts.max_calls,
        timeout_secs: opts.timeout_secs,
        ..CheckOptions::default()
    };
    let check_ext = CheckOptionsExt {
        base: check_opts,
        suppress_stdout: true,
        ..CheckOptionsExt::default()
    };
    let (interp_exit, summary) = run_check_for_comparison(cwd, words, &check_ext, env);

    let mut reused_batch = false;
    let interp_report: Option<ExactValue> = summary
        .as_deref()
        .and_then(|raw| parse_exact_json(raw).ok())
        .or_else(|| {
            let sd = state_dir.as_deref()?;
            let cur_batch = read_last_batch_id(sd, &real_root)?;
            reused_batch = Some(&cur_batch) == prev_batch.as_ref();
            if reused_batch && !matches!(interp_exit, 0 | 1) {
                return None;
            }
            let summary_path = sd.join("batches").join(&cur_batch).join("summary.json");
            let raw = fs::read_to_string(&summary_path).ok()?;
            parse_exact_json(&raw).ok()
        });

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
        let _ = write_stdout_epipe_safe(&format!("{}\n", stringify_exact_json(&report)));
    } else {
        let _ = write_stdout_epipe_safe(&render_text_report(&report));
    }

    if (rows_opt.is_none_or(|r| r.is_empty()) || compared.compared == 0)
        && !matches!(interp_exit, 0 | 1)
    {
        return interp_exit;
    }
    let has_commit = report
        .get("commit")
        .and_then(ExactValue::as_str)
        .is_some_and(|s| !s.is_empty());
    let passed = has_commit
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
        1
    }
}
