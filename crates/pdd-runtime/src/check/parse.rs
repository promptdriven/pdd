//! Job result row construction, report check extraction, and clause citation attachment.

use crate::check::render::rewrite_legacy_criterion_mismatch;
use crate::client::clauses::{validate_step_clauses, PromptClause};
use crate::client::state::BatchRow;
use crate::client::{is_terminal_job_state, valid_browser_link, BrowserLinkKind};
use pdd_core::discovery::{DiscoveredProject, MatchedTest};
use serde_json::Value;
use std::collections::HashMap;

pub(crate) fn empty_batch_row(test: &MatchedTest, state: &str, cap: Option<u64>) -> BatchRow {
    BatchRow {
        test: test.path().to_string(),
        story: test.story().to_string(),
        story_path: test.story_path().map(String::from),
        title: None,
        state: state.to_string(),
        reason_code: None,
        reason: None,
        request_ids: Vec::new(),
        calls: None,
        accounting_complete: None,
        seconds: None,
        report_url: None,
        engine_sha: None,
        requested_model: None,
        failed_checks: None,
        checks: None,
        all_checks: None,
        refusals: None,
        cached_at: None,
        draft: None,
        restarted_once: None,
        cap,
        dropped_clause_citations: None,
        clause_warnings: None,
        targeted_scenario: None,
        sibling_covered_criteria: None,
        reservation_reconciled: None,
        note: None,
        recovery_state: None,
        binding_plan: None,
    }
}

fn collect_report_steps(job: &Value) -> Vec<&Value> {
    let result = job.get("result");
    let report = result.and_then(|r| r.get("report"));
    let mut steps: Vec<&Value> = Vec::new();
    if let Some(samples) = report
        .and_then(|r| r.get("samples"))
        .and_then(Value::as_array)
    {
        for sample in samples {
            if let Some(s_steps) = sample.get("steps").and_then(Value::as_array) {
                steps.extend(s_steps.iter());
            }
        }
    }
    if steps.is_empty() {
        if let Some(flat) = report
            .and_then(|r| r.get("steps"))
            .and_then(Value::as_array)
            .or_else(|| {
                result
                    .and_then(|r| r.get("steps"))
                    .and_then(Value::as_array)
            })
        {
            steps.extend(flat.iter());
        }
    }
    steps
}

fn collect_step_clauses(
    job: &Value,
    clause_index: &HashMap<String, PromptClause>,
) -> (HashMap<String, Vec<Value>>, u64) {
    if clause_index.is_empty() {
        return (HashMap::new(), 0);
    }
    let mut by_step: HashMap<String, Vec<Value>> = HashMap::new();
    let mut dropped: u64 = 0;

    for step in collect_report_steps(job) {
        let Some(step_id) = step.get("step_id").and_then(Value::as_str) else {
            continue;
        };
        let validated = validate_step_clauses(step.get("clauses"), clause_index);
        dropped = dropped.saturating_add(validated.dropped as u64);
        if !validated.valid.is_empty() {
            let entry = by_step.entry(step_id.to_string()).or_default();
            for cl in validated.valid {
                if let Ok(v) = serde_json::to_value(&cl) {
                    if !entry.iter().any(|e| e.get("id") == v.get("id")) {
                        entry.push(v);
                    }
                }
            }
        }
    }
    (by_step, dropped)
}

fn collect_report_checks(job: &Value) -> Vec<Value> {
    let mut collected = Vec::new();
    for step in collect_report_steps(job) {
        let step_id = step.get("step_id").and_then(Value::as_str);
        if let Some(s_checks) = step.get("checks").and_then(Value::as_array) {
            for chk in s_checks {
                let mut item = chk.clone();
                if let (Some(obj), Some(sid)) = (item.as_object_mut(), step_id) {
                    if !obj.contains_key("step_id") {
                        obj.insert("step_id".to_string(), Value::String(sid.to_string()));
                    }
                }
                collected.push(item);
            }
        }
    }
    collected
}

fn is_failed_check(chk: &Value) -> bool {
    chk.get("passed").and_then(Value::as_bool) == Some(false)
        || chk.get("status").and_then(Value::as_str) == Some("failed")
}

fn attach_clauses_to_checks(
    checks: Option<Vec<Value>>,
    step_clauses: &HashMap<String, Vec<Value>>,
    clause_index: &HashMap<String, PromptClause>,
    dropped_total: &mut u64,
) -> Option<Vec<Value>> {
    let mut arr = checks?;
    for chk in &mut arr {
        let Some(obj) = chk.as_object_mut() else {
            continue;
        };
        let mut resolved: Vec<Value> = Vec::new();
        if let Some(raw_clauses) = obj.get("clauses") {
            let is_already_objects = raw_clauses
                .as_array()
                .is_some_and(|a| a.iter().all(Value::is_object));
            if is_already_objects {
                continue;
            }
            let validated = validate_step_clauses(Some(raw_clauses), clause_index);
            *dropped_total = dropped_total.saturating_add(validated.dropped as u64);
            for cl in validated.valid {
                if let Ok(v) = serde_json::to_value(&cl) {
                    resolved.push(v);
                }
            }
        }
        if resolved.is_empty() {
            if let Some(sid) = obj.get("step_id").and_then(Value::as_str) {
                if let Some(s_list) = step_clauses.get(sid) {
                    resolved = s_list.clone();
                }
            }
        }
        if !resolved.is_empty() {
            obj.insert("clauses".to_string(), Value::Array(resolved));
        } else {
            obj.remove("clauses");
        }
    }
    Some(arr)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn parse_job_into_row(
    test: &MatchedTest,
    found: &DiscoveredProject,
    request_id: &str,
    job: &Value,
    elapsed_secs: f64,
    restarted_once: bool,
    cap: Option<u64>,
    clause_index: &HashMap<String, PromptClause>,
    origin: &str,
) -> BatchRow {
    let state = job
        .get("state")
        .and_then(Value::as_str)
        .unwrap_or("unknown")
        .to_string();
    let result = job.get("result").and_then(Value::as_object);
    let usage = job.get("usage").and_then(Value::as_object);

    let calls = usage
        .and_then(|u| u.get("calls").or_else(|| u.get("ai_calls")))
        .or_else(|| result.and_then(|r| r.get("calls")))
        .cloned();
    let accounting_complete = usage
        .and_then(|u| u.get("accounting_complete"))
        .and_then(Value::as_bool)
        .or_else(|| is_terminal_job_state(&state).then_some(true));
    let engine_sha = job
        .get("engine_sha")
        .and_then(Value::as_str)
        .map(String::from);
    let report_url = job
        .get("report_url")
        .or_else(|| result.and_then(|r| r.get("report_url")))
        .and_then(Value::as_str)
        .and_then(|u| valid_browser_link(u, origin, BrowserLinkKind::Report));
    let requested_model = job
        .get("requested_model")
        .or_else(|| usage.and_then(|u| u.get("requested_model").or_else(|| u.get("model"))))
        .or_else(|| result.and_then(|r| r.get("requested_model").or_else(|| r.get("model"))))
        .or_else(|| {
            result
                .and_then(|r| r.get("report"))
                .and_then(|rep| rep.get("requested_model").or_else(|| rep.get("model")))
        })
        .and_then(Value::as_str)
        .map(String::from);

    let (step_clauses, mut dropped_clauses) = collect_step_clauses(job, clause_index);

    let report_checks = collect_report_checks(job);
    let raw_checks = if !report_checks.is_empty() {
        Some(report_checks)
    } else {
        result
            .and_then(|r| {
                r.get("checks")
                    .or_else(|| r.get("report").and_then(|rep| rep.get("checks")))
            })
            .and_then(Value::as_array)
            .cloned()
            .filter(|v| !v.is_empty())
    };
    let explicit_failed = result
        .and_then(|r| r.get("failed_checks"))
        .and_then(Value::as_array)
        .cloned()
        .filter(|v| !v.is_empty());

    let checks = if clause_index.is_empty() {
        raw_checks
    } else {
        attach_clauses_to_checks(
            raw_checks,
            &step_clauses,
            clause_index,
            &mut dropped_clauses,
        )
    };
    let failed_checks = if let Some(raw_failed) = explicit_failed {
        if clause_index.is_empty() {
            Some(raw_failed)
        } else if checks.is_some() {
            let mut ignored_dropped = 0u64;
            attach_clauses_to_checks(
                Some(raw_failed),
                &step_clauses,
                clause_index,
                &mut ignored_dropped,
            )
        } else {
            attach_clauses_to_checks(
                Some(raw_failed),
                &step_clauses,
                clause_index,
                &mut dropped_clauses,
            )
        }
    } else {
        checks
            .as_ref()
            .map(|all| {
                all.iter()
                    .filter(|c| is_failed_check(c))
                    .cloned()
                    .collect::<Vec<_>>()
            })
            .filter(|v| !v.is_empty())
    };

    let clause_warnings = if dropped_clauses > 0 {
        Some(vec![format!(
            "Warning: dropped {dropped_clauses} unknown clause citation{} from the interpreter.",
            if dropped_clauses == 1 { "" } else { "s" }
        )])
    } else {
        None
    };

    let refusals = result
        .and_then(|r| r.get("refusals").or_else(|| r.get("problems")))
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .map(|item| {
                    if let Some(obj) = item.as_object() {
                        let code = obj.get("code").and_then(Value::as_str).unwrap_or("");
                        let msg = obj.get("message").and_then(Value::as_str).unwrap_or("");
                        let rewritten =
                            rewrite_legacy_criterion_mismatch(found, test.path(), code, msg);
                        let mut next = obj.clone();
                        next.insert("message".to_string(), Value::String(rewritten));
                        Value::Object(next)
                    } else {
                        item.clone()
                    }
                })
                .collect::<Vec<_>>()
        })
        .filter(|v| !v.is_empty());

    let reason_code = job
        .get("reason_code")
        .or_else(|| result.and_then(|r| r.get("reason_code")))
        .or_else(|| job.get("error").and_then(|e| e.get("code")))
        .and_then(Value::as_str)
        .map(String::from);
    let raw_reason = job
        .get("reason")
        .or_else(|| result.and_then(|r| r.get("reason")))
        .or_else(|| job.get("error").and_then(|e| e.get("message")))
        .and_then(Value::as_str)
        .map(|m| {
            rewrite_legacy_criterion_mismatch(
                found,
                test.path(),
                reason_code.as_deref().unwrap_or(""),
                m,
            )
        });

    let mut row = empty_batch_row(test, &state, cap);
    row.title = test
        .story_path()
        .and_then(|sp| {
            found
                .stories()
                .iter()
                .find(|s| s.path() == sp)
                .and_then(|s| s.title())
        })
        .map(String::from);
    row.reason_code = reason_code;
    row.reason = raw_reason;
    row.request_ids = vec![request_id.to_string()];
    row.calls = calls;
    row.accounting_complete = accounting_complete;
    row.seconds = Some(elapsed_secs);
    row.report_url = report_url;
    row.engine_sha = engine_sha;
    row.requested_model = requested_model;
    row.failed_checks = failed_checks;
    row.all_checks = checks.clone();
    row.checks = checks;
    row.refusals = refusals;
    row.restarted_once = restarted_once.then_some(true);
    row.dropped_clause_citations = (dropped_clauses > 0).then_some(dropped_clauses);
    row.clause_warnings = clause_warnings;
    row
}

pub(crate) fn is_service_restarted(job: &Value) -> bool {
    let code = job
        .get("reason_code")
        .or_else(|| job.get("error").and_then(|e| e.get("code")))
        .or_else(|| job.get("result").and_then(|r| r.get("reason_code")))
        .and_then(Value::as_str)
        .unwrap_or("");
    code == "service-restarted"
}
