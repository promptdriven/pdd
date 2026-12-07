//! Exit code mapping, plain-text & JSON rendering, relational check failure formatting,
//! legacy `story-criterion-mismatch` rewriting, and runtime hint normalization.

use crate::client::state::BatchRow;
use pdd_core::discovery::DiscoveredProject;
use pdd_core::scenario::criteria::{
    classify_explicit_criteria_binding, CriteriaBindingClassification,
};
use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::HashMap;
use std::sync::OnceLock;

pub const PROMPT_TESTS_LABEL: &str = "Prompt tests";
pub const COMMAND_EXIT_CODE: i32 = 2;

pub fn exit_for(state: &str) -> i32 {
    match state.trim().to_ascii_lowercase().as_str() {
        "passed" => 0,
        "failed" => 1,
        "unknown" | "waiting" | "sent" | "partial" | "queued" | "running" => 3,
        "refused" => 4,
        "not_run" | "not run" => 5,
        _ => 3,
    }
}

pub fn outcome_exit_code(rows: &[BatchRow]) -> i32 {
    if rows.is_empty() {
        return 0;
    }
    let mut has_failed = false;
    let mut has_unknown = false;
    let mut has_refused = false;
    let mut has_not_run = false;
    for r in rows {
        match exit_for(&r.state) {
            0 => {}
            1 => has_failed = true,
            4 => has_refused = true,
            5 => has_not_run = true,
            _ => has_unknown = true,
        }
    }
    if has_failed {
        1
    } else if has_refused {
        4
    } else if has_unknown {
        3
    } else if has_not_run {
        5
    } else {
        0
    }
}

/// Format a single failed check entry, including relational RHS comparison details
/// (`AC1  step s1  result /fee_cents  expected at_most input /cap_cents (500), got 650`).
pub fn format_check_detail(chk: &Value) -> String {
    let Some(obj) = chk.as_object() else {
        return chk.to_string();
    };
    let cid = obj
        .get("criterion_id")
        .and_then(Value::as_str)
        .unwrap_or("AC?");
    let step = obj.get("step_id").and_then(Value::as_str).unwrap_or("step");
    let target = obj
        .get("target")
        .and_then(Value::as_str)
        .unwrap_or("result");
    let path = obj.get("path").and_then(Value::as_str).unwrap_or("");
    let op = obj.get("op").and_then(Value::as_str).unwrap_or("equals");

    let expected_str = if let Some(vt) = obj.get("value_target").and_then(Value::as_str) {
        let vp = obj.get("value_path").and_then(Value::as_str).unwrap_or("");
        let resolved = obj
            .get("expected")
            .or_else(|| obj.get("resolved_value"))
            .map(|v| format!(" ({})", compact_val(v)))
            .unwrap_or_default();
        format!("{op} {vt} {vp}{resolved}")
    } else if let Some(exp) = obj.get("expected").or_else(|| obj.get("value")) {
        format!("{op} {}", compact_val(exp))
    } else {
        op.to_string()
    };

    let got_str = obj
        .get("actual")
        .or_else(|| obj.get("got"))
        .map(compact_val)
        .unwrap_or_else(|| "missing".to_string());

    let msg_suffix = obj
        .get("message")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .map(|m| format!(" ({m})"))
        .unwrap_or_default();

    format!(
        "{cid}  step {step}  {target} {path}  expected {expected_str}, got {got_str}{msg_suffix}"
    )
}

fn compact_val(v: &Value) -> String {
    serde_json::to_string(v).unwrap_or_else(|_| v.to_string())
}

/// Format validated interpreter prompt-line citations for a failed check:
/// `  Prompt (cited by the interpreter): <path>:<line> <text>`.
pub fn format_check_clause_lines(chk: &Value) -> Vec<String> {
    let Some(arr) = chk.get("clauses").and_then(Value::as_array) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for clause in arr {
        let Some(obj) = clause.as_object() else {
            continue;
        };
        let (Some(path), Some(line), Some(text)) = (
            obj.get("path").and_then(Value::as_str),
            obj.get("line").and_then(Value::as_u64),
            obj.get("text").and_then(Value::as_str),
        ) else {
            continue;
        };
        if !path.is_empty() && line >= 1 && !text.is_empty() {
            out.push(format!(
                "  Prompt (cited by the interpreter): {path}:{line} {}",
                redact_secrets(text, &[])
            ));
        }
    }
    out
}

pub fn summary_line(rows: &[BatchRow], story: Option<&str>) -> String {
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut refused = 0usize;
    let mut unknown = 0usize;
    let mut not_run = 0usize;
    for r in rows {
        match exit_for(&r.state) {
            0 => passed += 1,
            1 => failed += 1,
            4 => refused += 1,
            5 => not_run += 1,
            _ => unknown += 1,
        }
    }
    let mut counts = Vec::new();
    if passed > 0 {
        counts.push(format!("{passed} passed"));
    }
    if failed > 0 {
        counts.push(format!("{failed} failed"));
    }
    if refused > 0 {
        counts.push(format!("{refused} refused"));
    }
    if unknown > 0 {
        counts.push(format!("{unknown} unknown"));
    }
    if not_run > 0 {
        counts.push(format!("{not_run} not run"));
    }
    if counts.is_empty() {
        counts.push("0 tests".to_string());
    }
    match story {
        Some(s) if !s.is_empty() => format!("{PROMPT_TESTS_LABEL} ({s}): {}", counts.join(", ")),
        _ => format!("{PROMPT_TESTS_LABEL}: {}", counts.join(", ")),
    }
}

pub fn render_text(
    rows: &[BatchRow],
    batch_id: Option<&str>,
    report_url: Option<&str>,
    details: bool,
    warnings: &[String],
) -> String {
    let mut lines = Vec::new();
    for w in warnings {
        lines.push(redact_secrets(w, &[]));
    }
    let mut total_calls = 0u64;
    let mut any_unknown_calls = false;

    for row in rows {
        let state_label = match row.state.as_str() {
            "passed" => "PASS",
            "failed" => "FAIL",
            "refused" => "REFUSED",
            "not_run" | "not run" => "NOT RUN",
            other => other,
        };
        let calls_label = match &row.calls {
            Some(Value::Number(n)) => {
                if let Some(u) = n.as_u64() {
                    total_calls += u;
                    format!("{u} call{}", if u == 1 { "" } else { "s" })
                } else {
                    any_unknown_calls = true;
                    "unknown calls".to_string()
                }
            }
            Some(Value::String(s)) => {
                any_unknown_calls = true;
                format!("{s} calls")
            }
            _ => {
                if row.cached_at.is_some() {
                    "cached".to_string()
                } else {
                    "0 calls".to_string()
                }
            }
        };
        let cached_tag = if row.cached_at.is_some() {
            " (cached)"
        } else {
            ""
        };
        let sec_part = row
            .seconds
            .map(|s| format!("  {s:.1}s"))
            .unwrap_or_default();
        lines.push(format!(
            "{state_label:<7}  {}  ({calls_label}{cached_tag}{sec_part})",
            row.test
        ));

        if let Some(ref reason) = row.reason {
            if !reason.is_empty() && row.state != "passed" {
                lines.push(format!("  {}", redact_secrets(reason, &[])));
            }
        }
        if let Some(ref refusals) = row.refusals {
            for item in refusals {
                let msg = item
                    .get("message")
                    .and_then(Value::as_str)
                    .unwrap_or_default();
                let code = item.get("code").and_then(Value::as_str).unwrap_or("");
                let section = item
                    .get("section")
                    .or_else(|| item.get("field"))
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty());
                if !msg.is_empty() {
                    if let Some(sec) = section {
                        if !code.is_empty() {
                            lines.push(format!("  {code}  {sec}  {}", redact_secrets(msg, &[])));
                        } else {
                            lines.push(format!("  {sec}  {}", redact_secrets(msg, &[])));
                        }
                    } else {
                        let prefix = if code.is_empty() {
                            String::new()
                        } else {
                            format!("[{code}] ")
                        };
                        lines.push(format!("  {prefix}{}", redact_secrets(msg, &[])));
                    }
                }
                if let Some(engine) = item
                    .get("engine_message")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    lines.push(format!("  engine: {}", redact_secrets(engine, &[])));
                }
            }
        }
        if let Some(ref failed_checks) = row.failed_checks {
            for chk in failed_checks {
                lines.push(format!("  {}", format_check_detail(chk)));
                for cite in format_check_clause_lines(chk) {
                    lines.push(cite);
                }
            }
        }
        if details {
            let detail_checks = row
                .all_checks
                .as_deref()
                .filter(|c| !c.is_empty())
                .or_else(|| row.checks.as_deref().filter(|c| !c.is_empty()))
                .or_else(|| row.failed_checks.as_deref().filter(|c| !c.is_empty()));
            if let Some(checks) = detail_checks {
                let title = row
                    .title
                    .as_deref()
                    .filter(|t| !t.is_empty())
                    .unwrap_or(&row.story);
                lines.push(format!("Checks for {title} ({}):", row.test));
                for chk in checks {
                    let status = match chk.get("passed").and_then(Value::as_bool) {
                        Some(true) => "passed",
                        Some(false) => "failed",
                        None => chk
                            .get("status")
                            .and_then(Value::as_str)
                            .unwrap_or("checked"),
                    };
                    lines.push(format!("  [{status}] {}", format_check_detail(chk)));
                    if status != "passed" {
                        for cite in format_check_clause_lines(chk) {
                            lines.push(cite);
                        }
                    }
                }
            }
        }
        if let Some(ref cwarns) = row.clause_warnings {
            for cw in cwarns {
                lines.push(format!("  {}", redact_secrets(cw, &[])));
            }
        }
    }

    lines.push(summary_line(rows, None));
    if !any_unknown_calls && total_calls > 0 {
        lines.push(format!(
            "AI calls: {total_calls} call{}",
            if total_calls == 1 { "" } else { "s" }
        ));
    }
    if let Some(bid) = batch_id {
        lines.push(format!(
            "Batch: {bid} (read again with `pdd test --read {bid}`)."
        ));
    }
    if let Some(url) = report_url.filter(|u| !u.is_empty()) {
        lines.push(format!("Report: {url}"));
    }
    format!("{}\n", lines.join("\n"))
}

pub fn render_json(
    rows: &[BatchRow],
    batch_id: Option<&str>,
    report_url: Option<&str>,
    warnings: &[String],
) -> String {
    let result = check_result_json(rows, batch_id, report_url, warnings);
    format!("{result}\n")
}

pub(super) fn check_result_json(
    rows: &[BatchRow],
    batch_id: Option<&str>,
    report_url: Option<&str>,
    warnings: &[String],
) -> Value {
    let exit_code = outcome_exit_code(rows);
    let mut payload = Map::new();
    payload.insert(
        "schema_version".to_string(),
        Value::String("pdd-runtime.check-result.v1".to_string()),
    );
    payload.insert("ok".to_string(), Value::Bool(exit_code == 0));
    payload.insert(
        "exit_code".to_string(),
        Value::Number(serde_json::Number::from(exit_code)),
    );
    payload.insert(
        "summary_line".to_string(),
        Value::String(summary_line(rows, None)),
    );
    if let Some(bid) = batch_id {
        payload.insert("batch".to_string(), Value::String(bid.to_string()));
    }
    if let Some(url) = report_url.filter(|u| !u.is_empty()) {
        payload.insert("report_url".to_string(), Value::String(url.to_string()));
    }
    let mut rows_val = serde_json::to_value(rows).unwrap_or(Value::Array(Vec::new()));
    if let Some(arr) = rows_val.as_array_mut() {
        for row_val in arr {
            if let Some(refusals) = row_val.get_mut("refusals").and_then(Value::as_array_mut) {
                for item in refusals {
                    if let Some(obj) = item.as_object_mut() {
                        let missing_field = obj.get("field").is_none_or(|v| {
                            v.is_null() || v.as_str().is_some_and(|s| s.trim().is_empty())
                        });
                        if missing_field {
                            let sec = obj
                                .get("section")
                                .and_then(Value::as_str)
                                .map(str::trim)
                                .filter(|s| !s.is_empty())
                                .map(String::from);
                            let is_invalid =
                                obj.get("code").and_then(Value::as_str) == Some("invalid-request");
                            let has_engine = obj
                                .get("engine_message")
                                .and_then(Value::as_str)
                                .is_some_and(|s| !s.trim().is_empty());
                            if let Some(s) = sec {
                                if is_invalid || has_engine {
                                    obj.insert("field".to_string(), Value::String(s));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    payload.insert("rows".to_string(), rows_val);
    payload.insert(
        "warnings".to_string(),
        Value::Array(warnings.iter().cloned().map(Value::String).collect()),
    );
    Value::Object(payload)
}

/// Build lookup for legacy server `story-criterion-mismatch` rewrites so users receive
/// accurate `pdd lint --bind-criteria` guidance when Story criteria changed.
pub fn rewrite_legacy_criterion_mismatch(
    found: &DiscoveredProject,
    test_path: &str,
    code: &str,
    message: &str,
) -> String {
    if code != "story-criterion-mismatch" {
        return message.to_string();
    }
    let Some(test) = found.tests().iter().find(|t| t.path() == test_path) else {
        return message.to_string();
    };
    let (Some(doc), Some(story_path), Some(story_source)) =
        (test.doc(), test.story_path(), test.story_source())
    else {
        return message.to_string();
    };
    let classification =
        classify_explicit_criteria_binding(doc, Some(story_path), Some(story_source), false);
    match classification {
        CriteriaBindingClassification::StaleContentId { criterion_id, .. } => format!(
            "Story criterion {criterion_id} in {story_path} changed since {test_path} was bound. Review {story_path} and update {test_path}, then run `pdd lint --bind-criteria {test_path}`."
        ),
        CriteriaBindingClassification::TextMismatch { difference, .. } => format!(
            "{difference} Run `pdd lint --bind-criteria {test_path}` after reviewing {story_path}."
        ),
        _ => message.to_string(),
    }
}

/// Rewrite legacy `pdd simulate` / `Simulator` strings in runtime diagnostics without corrupting
/// ordinary user output, JSON payloads, or URLs.
pub fn normalize_runtime_hints(text: &str, is_stderr: bool) -> String {
    static SIM_CMD_RE: OnceLock<Regex> = OnceLock::new();
    static SIM_WORD_RE: OnceLock<Regex> = OnceLock::new();
    static URL_RE: OnceLock<Regex> = OnceLock::new();

    if !is_stderr {
        let is_try_banner = text.contains("Try budget")
            || text.contains("Connecting your agent to the Try page")
            || text.contains("pdd simulate");
        if !is_try_banner {
            return text.to_string();
        }
    }
    if text.trim_start().starts_with('{') || text.trim_start().starts_with('[') {
        return text.to_string();
    }

    // Protect URLs from rewriting.
    let url_re = URL_RE.get_or_init(|| Regex::new(r"https?://\S+").expect("re"));
    let mut placeholders: HashMap<String, String> = HashMap::new();
    let mut idx = 0usize;
    let protected = url_re
        .replace_all(text, |caps: &regex::Captures<'_>| {
            let key = format!("__PDD_URL_{idx}__");
            idx += 1;
            placeholders.insert(key.clone(), caps[0].to_string());
            key
        })
        .into_owned();

    let sim_cmd = SIM_CMD_RE.get_or_init(|| Regex::new(r"\bpdd\s+simulate\b").expect("re"));
    let sim_word = SIM_WORD_RE.get_or_init(|| Regex::new(r"\bSimulator\b").expect("re"));
    let mut out = sim_cmd.replace_all(&protected, "pdd").into_owned();
    out = sim_word
        .replace_all(&out, "Prompt Interpreter")
        .into_owned();

    for (k, v) in placeholders {
        out = out.replace(&k, &v);
    }
    out
}

/// Per-row runtime metadata collected from lint & check receipts for full `0.1.57` JSON parity.
#[derive(Debug, Clone, Default)]
pub struct CheckRowMeta {
    pub binding_plan: Option<Value>,
    pub compatibility: Option<Value>,
    pub client_advice: Option<Value>,
    pub job_doc: Option<Value>,
    pub dependency_closure: Vec<String>,
}

/// Top-level runtime metadata for `pdd test --json` matching `runtime-output.mjs::renderJson`.
pub struct CheckJsonMeta<'a> {
    pub repo: &'a std::path::Path,
    pub source_sha256: Option<&'a str>,
    pub coverage: Value,
    pub max_calls_override: Option<u64>,
    pub max_total_calls: Option<u64>,
    pub full: bool,
    pub explicit_selection: bool,
    pub row_meta: &'a std::collections::HashMap<String, CheckRowMeta>,
}

fn extract_row_tokens(job: Option<&Value>, cached: bool) -> (Value, Value, Value, Value) {
    if cached {
        return (
            Value::Number(0.into()),
            Value::Number(0.into()),
            Value::Number(0.into()),
            Value::Null,
        );
    }
    let Some(doc) = job else {
        return (
            Value::String("unknown".to_string()),
            Value::String("unknown".to_string()),
            Value::String("unknown".to_string()),
            Value::Null,
        );
    };
    let usage = doc.get("usage").and_then(Value::as_object);
    let model_usage = doc
        .get("result")
        .and_then(|r| r.get("report"))
        .and_then(|rep| rep.get("model_usage"))
        .or_else(|| doc.get("result").and_then(|r| r.get("model_usage")))
        .and_then(Value::as_object);
    let totals = model_usage
        .and_then(|m| m.get("totals"))
        .and_then(Value::as_object);

    let pick_u64 = |key: &str| -> Option<u64> {
        totals
            .and_then(|t| t.get(key).and_then(Value::as_u64))
            .or_else(|| model_usage.and_then(|m| m.get(key).and_then(Value::as_u64)))
            .or_else(|| usage.and_then(|u| u.get(key).and_then(Value::as_u64)))
    };

    let inp = pick_u64("input_tokens");
    let cached_inp = pick_u64("cached_input_tokens");
    let out = pick_u64("output_tokens");
    match (inp, cached_inp) {
        (Some(i), Some(c)) if c <= i => {
            let share = if i > 0 {
                serde_json::Number::from_f64(c as f64 / i as f64)
                    .map(Value::Number)
                    .unwrap_or(Value::Null)
            } else {
                Value::Null
            };
            (
                Value::Number(i.into()),
                Value::Number(c.into()),
                out.map(|o| Value::Number(o.into()))
                    .unwrap_or_else(|| Value::String("unknown".to_string())),
                share,
            )
        }
        _ => (
            inp.map(|v| Value::Number(v.into()))
                .unwrap_or_else(|| Value::String("unknown".to_string())),
            cached_inp
                .map(|v| Value::Number(v.into()))
                .unwrap_or_else(|| Value::String("unknown".to_string())),
            out.map(|v| Value::Number(v.into()))
                .unwrap_or_else(|| Value::String("unknown".to_string())),
            Value::Null,
        ),
    }
}

fn summarize_checks_and_criteria(row: &BatchRow, job: Option<&Value>) -> (Value, Value, Value) {
    let report = job
        .and_then(|j| j.get("result"))
        .and_then(|r| r.get("report"))
        .and_then(Value::as_object);

    let checks_obj = if let Some(all) = row.all_checks.as_ref().or(row.checks.as_ref()) {
        let total = all.len() as u64;
        let passed = all
            .iter()
            .filter(|c| c.get("passed").and_then(Value::as_bool) == Some(true))
            .count() as u64;
        serde_json::json!({ "passed": passed, "total": total })
    } else {
        Value::Null
    };

    let criteria_obj = if let Some(crit_arr) = report
        .and_then(|r| r.get("criteria"))
        .and_then(Value::as_array)
    {
        let total = crit_arr.len() as u64;
        let passed = crit_arr
            .iter()
            .filter(|c| {
                c.get("passed").and_then(Value::as_bool) == Some(true)
                    || c.get("state").and_then(Value::as_str) == Some("passed")
            })
            .count() as u64;
        serde_json::json!({ "passed": passed, "total": total })
    } else if let Some(all) = row.all_checks.as_ref().or(row.checks.as_ref()) {
        let mut by_cid: std::collections::BTreeMap<String, bool> =
            std::collections::BTreeMap::new();
        for c in all {
            if let Some(cid) = c.get("criterion_id").and_then(Value::as_str) {
                let ok = c.get("passed").and_then(Value::as_bool) == Some(true);
                let entry = by_cid.entry(cid.to_string()).or_insert(true);
                if !ok {
                    *entry = false;
                }
            }
        }
        if by_cid.is_empty() {
            Value::Null
        } else {
            let total = by_cid.len() as u64;
            let passed = by_cid.values().filter(|&&ok| ok).count() as u64;
            serde_json::json!({ "passed": passed, "total": total })
        }
    } else {
        Value::Null
    };

    let crit_cov = if let Some(all) = row.all_checks.as_ref().or(row.checks.as_ref()) {
        let mut order: Vec<String> = Vec::new();
        let mut counts: std::collections::HashMap<String, Vec<&Value>> =
            std::collections::HashMap::new();
        if let Some(crit_arr) = report
            .and_then(|r| r.get("criteria"))
            .and_then(Value::as_array)
        {
            for c in crit_arr {
                if let Some(cid) = c
                    .get("criterion_id")
                    .or_else(|| c.get("id"))
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    if !counts.contains_key(cid) {
                        order.push(cid.to_string());
                        counts.insert(cid.to_string(), Vec::new());
                    }
                }
            }
        }
        let mut valid = true;
        for c in all {
            let Some(cid) = c
                .get("criterion_id")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
            else {
                valid = false;
                break;
            };
            if !counts.contains_key(cid) {
                order.push(cid.to_string());
                counts.insert(cid.to_string(), Vec::new());
            }
            if let Some(list) = counts.get_mut(cid) {
                list.push(c);
            }
        }
        if valid {
            let items: Vec<Value> = order
                .into_iter()
                .map(|cid| {
                    let list = counts.get(&cid).map(Vec::as_slice).unwrap_or(&[]);
                    let exit_code_only = !list.is_empty()
                        && list.iter().all(|chk| {
                            chk.get("target").and_then(Value::as_str) == Some("result")
                                && matches!(
                                    chk.get("path").and_then(Value::as_str),
                                    Some("/exit_code" | "/exitCode")
                                )
                        });
                    serde_json::json!({
                        "criterion_id": cid,
                        "check_count": list.len(),
                        "exit_code_only": exit_code_only,
                    })
                })
                .collect();
            Value::Array(items)
        } else {
            Value::Null
        }
    } else {
        Value::Null
    };

    (checks_obj, criteria_obj, crit_cov)
}

fn normalize_refusal_item(item: &Value) -> Value {
    let Some(obj) = item.as_object() else {
        return item.clone();
    };
    let code = obj.get("code").cloned().unwrap_or(Value::Null);
    let mut field = obj.get("field").cloned().unwrap_or(Value::Null);
    let section = obj.get("section").cloned().unwrap_or(Value::Null);
    let engine_message = obj.get("engine_message").cloned().unwrap_or(Value::Null);
    if field.is_null() || field.as_str().is_some_and(|s| s.trim().is_empty()) {
        if let Some(sec) = section.as_str().map(str::trim).filter(|s| !s.is_empty()) {
            if code.as_str() == Some("invalid-request")
                || engine_message
                    .as_str()
                    .is_some_and(|s| !s.trim().is_empty())
            {
                field = Value::String(sec.to_string());
            }
        }
    }
    let mut out = Map::new();
    out.insert("code".to_string(), code);
    if let Some(path) = obj.get("path").filter(|v| !v.is_null()) {
        out.insert("path".to_string(), path.clone());
    }
    out.insert("field".to_string(), field);
    out.insert("section".to_string(), section);
    out.insert(
        "message".to_string(),
        obj.get("message").cloned().unwrap_or(Value::Null),
    );
    out.insert("engine_message".to_string(), engine_message);
    out.insert(
        "hint".to_string(),
        obj.get("hint").cloned().unwrap_or(Value::Null),
    );
    out.insert(
        "reason".to_string(),
        obj.get("reason").cloned().unwrap_or(Value::Null),
    );
    out.insert(
        "fix".to_string(),
        obj.get("fix").cloned().unwrap_or(Value::Null),
    );
    out.insert(
        "where".to_string(),
        obj.get("where").cloned().unwrap_or(Value::Null),
    );
    out.insert(
        "cause".to_string(),
        obj.get("cause").cloned().unwrap_or(Value::Null),
    );
    if let Some(deps) = obj
        .get("dependency_errors")
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
    {
        out.insert("dependency_errors".to_string(), Value::Array(deps.clone()));
    }
    Value::Object(out)
}

/// Render `pdd test --json` matching `runtime-output.mjs::renderJson` + `check_plan` + `check_scope`.
pub fn render_json_with_meta(
    rows: &[BatchRow],
    batch_id: Option<&str>,
    warnings: &[String],
    meta: &CheckJsonMeta<'_>,
) -> String {
    let exit_code = outcome_exit_code(rows);
    let top_summary = summary_line_rich(rows, None, meta.row_meta);

    let mut public_rows: Vec<Value> = Vec::with_capacity(rows.len());
    let mut sum_in: Option<u64> = Some(0);
    let mut sum_cached: Option<u64> = Some(0);
    let mut sum_out: Option<u64> = Some(0);

    for row in rows {
        let extra = meta.row_meta.get(&row.test);
        let job_doc = extra.and_then(|e| e.job_doc.as_ref());
        let is_cached = row.cached_at.is_some();
        let (in_tok, cached_tok, out_tok, share_tok) = extract_row_tokens(job_doc, is_cached);

        match (sum_in, in_tok.as_u64()) {
            (Some(acc), Some(v)) => sum_in = Some(acc.saturating_add(v)),
            _ => sum_in = None,
        }
        match (sum_cached, cached_tok.as_u64()) {
            (Some(acc), Some(v)) => sum_cached = Some(acc.saturating_add(v)),
            _ => sum_cached = None,
        }
        match (sum_out, out_tok.as_u64()) {
            (Some(acc), Some(v)) => sum_out = Some(acc.saturating_add(v)),
            _ => sum_out = None,
        }

        let (checks_obj, criteria_obj, crit_cov) = summarize_checks_and_criteria(row, job_doc);
        let failed_checks = row.failed_checks.clone().unwrap_or_default();
        let refusals: Vec<Value> = row
            .refusals
            .as_ref()
            .map(|list| list.iter().map(normalize_refusal_item).collect())
            .unwrap_or_default();
        let bplan = extra
            .and_then(|e| e.binding_plan.clone())
            .or_else(|| row.binding_plan.clone());
        let compat = extra.and_then(|e| e.compatibility.clone());
        let advice = extra
            .and_then(|e| e.client_advice.clone())
            .unwrap_or(Value::Null);

        let per_story_summary =
            summary_line_rich(std::slice::from_ref(row), Some(&row.story), meta.row_meta);
        let reason_val = match (&row.reason_code, &row.reason) {
            (Some(code), Some(msg)) => serde_json::json!({ "code": code, "message": msg }),
            (Some(code), None) => serde_json::json!({ "code": code, "message": Value::Null }),
            (None, Some(msg)) => serde_json::json!({ "code": Value::Null, "message": msg }),
            (None, None) => Value::Null,
        };
        let seconds_val = row
            .seconds
            .map(|s| (s * 10.0).round() / 10.0)
            .and_then(serde_json::Number::from_f64)
            .map(Value::Number)
            .unwrap_or(Value::Null);
        let calls_val = row
            .calls
            .clone()
            .unwrap_or_else(|| Value::String("unknown".to_string()));
        let known_calls = row.calls.as_ref().and_then(Value::as_u64);
        let unknown_calls: u64 = if known_calls.is_some() { 0 } else { 1 };
        let req_id = row
            .request_ids
            .last()
            .cloned()
            .map(Value::String)
            .unwrap_or(Value::Null);

        let mut rmap = Map::new();
        rmap.insert("story".to_string(), Value::String(row.story.clone()));
        rmap.insert(
            "title".to_string(),
            Value::String(row.title.clone().unwrap_or_else(|| row.story.clone())),
        );
        rmap.insert("test".to_string(), Value::String(row.test.clone()));
        rmap.insert("state".to_string(), Value::String(row.state.clone()));
        rmap.insert("reason".to_string(), reason_val);
        if let Some(bp) = bplan {
            let is_obj = bp.is_object();
            rmap.insert("binding_plan".to_string(), bp);
            if is_obj {
                rmap.insert("binding_diagnostics".to_string(), Value::Array(Vec::new()));
            }
        }
        if let Some(c) = compat {
            rmap.insert("compatibility".to_string(), c);
            rmap.insert("client_advice".to_string(), advice);
        }
        rmap.insert("criterion_coverage".to_string(), crit_cov);
        rmap.insert("checks".to_string(), checks_obj);
        rmap.insert("criteria".to_string(), criteria_obj);
        rmap.insert("failed_checks".to_string(), Value::Array(failed_checks));
        rmap.insert("refusals".to_string(), Value::Array(refusals));
        rmap.insert("calls".to_string(), calls_val);
        rmap.insert("input_tokens".to_string(), in_tok);
        rmap.insert("cached_input_tokens".to_string(), cached_tok);
        rmap.insert("output_tokens".to_string(), out_tok);
        rmap.insert("cached_input_share".to_string(), share_tok);
        rmap.insert("seconds".to_string(), seconds_val);
        rmap.insert(
            "requested_model".to_string(),
            row.requested_model
                .clone()
                .map(Value::String)
                .unwrap_or(Value::Null),
        );
        rmap.insert(
            "report_url".to_string(),
            row.report_url
                .clone()
                .map(Value::String)
                .unwrap_or(Value::Null),
        );
        rmap.insert(
            "known_calls".to_string(),
            known_calls.map(Value::from).unwrap_or(Value::Null),
        );
        rmap.insert("unknown_calls".to_string(), Value::from(unknown_calls));
        rmap.insert(
            "accounting_complete".to_string(),
            Value::Bool(row.accounting_complete.unwrap_or(true)),
        );
        rmap.insert("request_id".to_string(), req_id);
        rmap.insert("draft".to_string(), Value::Bool(row.draft.unwrap_or(false)));
        rmap.insert("busy".to_string(), Value::Bool(false));
        rmap.insert("can_retry".to_string(), Value::Bool(row.state != "passed"));
        rmap.insert("time_limit".to_string(), Value::Null);
        rmap.insert("why".to_string(), Value::Null);
        rmap.insert("who".to_string(), Value::Null);
        rmap.insert("next_step".to_string(), Value::Null);
        rmap.insert("rerun".to_string(), Value::Null);
        rmap.insert("summary_line".to_string(), Value::String(per_story_summary));
        public_rows.push(Value::Object(rmap));
    }

    let token_usage = {
        let complete = sum_in.is_some() && sum_cached.is_some();
        let share = match (sum_in, sum_cached) {
            (Some(i), Some(c)) if i > 0 && c <= i => {
                serde_json::Number::from_f64(c as f64 / i as f64)
                    .map(Value::Number)
                    .unwrap_or(Value::Null)
            }
            _ => Value::Null,
        };
        serde_json::json!({
            "input_tokens": sum_in.map(Value::from).unwrap_or_else(|| Value::String("unknown".to_string())),
            "cached_input_tokens": if sum_in.is_some() {
                sum_cached.map(Value::from).unwrap_or_else(|| Value::String("unknown".to_string()))
            } else {
                Value::String("unknown".to_string())
            },
            "output_tokens": sum_out.map(Value::from).unwrap_or_else(|| Value::String("unknown".to_string())),
            "cached_input_share": share,
            "complete": complete,
        })
    };

    let plan_stories: Vec<Value> = rows
        .iter()
        .map(|r| {
            let closure = meta
                .row_meta
                .get(&r.test)
                .map(|m| m.dependency_closure.clone())
                .unwrap_or_default();
            serde_json::json!({
                "story_path": r.story_path.clone().unwrap_or_else(|| r.story.clone()),
                "tests": [r.test.clone()],
                "role": "target",
                "reason": if meta.explicit_selection { "explicit selection" } else { "full selection" },
                "affected_paths": [],
                "dependency_closure": closure,
            })
        })
        .collect();
    let check_plan = serde_json::json!({
        "schema_version": "pdd.check-plan.v1",
        "full": meta.full,
        "base": "HEAD",
        "changed_paths": [],
        "stories": plan_stories,
        "calls": {
            "estimated": Value::Null,
            "maximum": meta.max_total_calls.map(Value::from).unwrap_or(Value::Null),
            "check_requests": (rows.len() as u64) * 2,
            "lint_model_calls": 0,
        },
        "call_policy": {
            "max_calls_override": meta.max_calls_override.map(Value::from).unwrap_or(Value::Null),
            "per_request_max_calls": [],
            "max_total_calls": meta.max_total_calls.map(Value::from).unwrap_or(Value::Null),
            "restart_replacement": "at-most-one",
            "unbounded_maximum": Value::Null,
            "planned_maximum": meta.max_total_calls.map(Value::from).unwrap_or(Value::Null),
            "unresolved_reservations": {
                "count": 0,
                "reserved_calls": 0,
                "batches": [],
            },
            "accounting_scope": "logical-interpreter-calls",
        },
        "prerequisites": [],
    });

    let all_tests: Vec<String> = rows.iter().map(|r| r.test.clone()).collect();
    let passed_tests: Vec<String> = rows
        .iter()
        .filter(|r| r.state == "passed")
        .map(|r| r.test.clone())
        .collect();
    let failed_tests_list: Vec<String> = rows
        .iter()
        .filter(|r| matches!(r.state.as_str(), "failed" | "refused"))
        .map(|r| r.test.clone())
        .collect();
    let unresolved_tests: Vec<String> = rows
        .iter()
        .filter(|r| !matches!(r.state.as_str(), "passed" | "failed" | "refused"))
        .map(|r| r.test.clone())
        .collect();
    let target_state = if !failed_tests_list.is_empty() {
        "failed"
    } else if !unresolved_tests.is_empty() {
        "unresolved"
    } else if !passed_tests.is_empty() {
        "passed"
    } else {
        "none"
    };
    let guidance = if target_state == "passed" {
        if meta.full {
            "All selected repository checks passed."
        } else {
            "Selected checks passed; required repository gates still apply."
        }
    } else {
        "Fix failing or unresolved checks, then rerun pdd test."
    };
    let check_scope = serde_json::json!({
        "target": {
            "tests": all_tests,
            "passed": passed_tests,
            "failures": failed_tests_list,
            "unresolved": unresolved_tests,
            "state": target_state,
        },
        "baseline": {
            "tests": [],
            "passed": [],
            "failures": [],
            "unresolved": [],
            "state": "none",
        },
        "guidance": guidance,
    });

    let mut payload = Map::new();
    payload.insert(
        "batch".to_string(),
        batch_id
            .map(|b| Value::String(b.to_string()))
            .unwrap_or(Value::Null),
    );
    payload.insert(
        "repo".to_string(),
        Value::String(meta.repo.to_string_lossy().into_owned()),
    );
    payload.insert("coverage".to_string(), meta.coverage.clone());
    payload.insert(
        "source_sha256".to_string(),
        meta.source_sha256
            .map(|s| Value::String(s.to_string()))
            .unwrap_or(Value::Null),
    );
    payload.insert(
        "exit_code".to_string(),
        Value::Number(serde_json::Number::from(exit_code)),
    );
    payload.insert("summary_line".to_string(), Value::String(top_summary));
    payload.insert(
        "draft".to_string(),
        Value::Bool(rows.iter().any(|r| r.draft == Some(true))),
    );
    payload.insert("token_usage".to_string(), token_usage);
    payload.insert("rows".to_string(), Value::Array(public_rows));
    payload.insert(
        "warnings".to_string(),
        Value::Array(warnings.iter().cloned().map(Value::String).collect()),
    );
    payload.insert("check_plan".to_string(), check_plan);
    payload.insert("check_scope".to_string(), check_scope);

    format!(
        "{}
",
        serde_json::to_string(&Value::Object(payload)).unwrap_or_else(|_| "{}".to_string())
    )
}

fn plural_count(n: u64, singular: &str, plural: &str) -> String {
    if n == 1 {
        format!("{n} {singular}")
    } else {
        format!("{n} {plural}")
    }
}

fn summary_line_rich(
    rows: &[BatchRow],
    story: Option<&str>,
    row_meta: &std::collections::HashMap<String, CheckRowMeta>,
) -> String {
    let mut crit_passed: u64 = 0;
    let mut crit_total: u64 = 0;
    let mut some_counted = false;
    let mut not_reported = false;
    let mut chk_passed: u64 = 0;
    let mut chk_total: u64 = 0;
    let mut total_calls: u64 = 0;
    let mut unknown_calls: u64 = 0;
    let mut any_failed = false;
    let mut all_passed = !rows.is_empty();
    let mut any_draft = false;
    let mut other_labels: Vec<String> = Vec::new();

    for row in rows {
        let job_doc = row_meta.get(&row.test).and_then(|e| e.job_doc.as_ref());
        let (checks_obj, criteria_obj, _) = summarize_checks_and_criteria(row, job_doc);
        if row.draft == Some(true) {
            any_draft = true;
        }
        if let Some(co) = checks_obj.as_object() {
            chk_passed += co.get("passed").and_then(Value::as_u64).unwrap_or(0);
            chk_total += co.get("total").and_then(Value::as_u64).unwrap_or(0);
        }
        if let Some(cro) = criteria_obj.as_object() {
            some_counted = true;
            crit_passed += cro.get("passed").and_then(Value::as_u64).unwrap_or(0);
            crit_total += cro.get("total").and_then(Value::as_u64).unwrap_or(0);
        } else if row.state == "passed" {
            not_reported = true;
        }
        if let Some(c) = row.calls.as_ref().and_then(Value::as_u64) {
            total_calls += c;
        } else if row.cached_at.is_none() {
            unknown_calls += 1;
        }
        let failed_checks_n = row.failed_checks.as_ref().map_or(0, Vec::len);
        if row.state == "failed" || failed_checks_n > 0 {
            any_failed = true;
        }
        if row.state != "passed" {
            all_passed = false;
            other_labels.push(row.state.clone());
        }
    }

    let mark = if any_failed {
        "✗"
    } else if all_passed {
        "✓"
    } else {
        "no verdict ·"
    };
    let mut crit_parts: Vec<String> = Vec::new();
    if some_counted || !not_reported {
        crit_parts.push(format!(
            "{crit_passed} of {}",
            plural_count(crit_total, "criterion", "criteria")
        ));
    } else {
        crit_parts.push("passed".to_string());
    }
    if not_reported {
        crit_parts.push("criteria details not reported".to_string());
    }
    let criteria_text = crit_parts.join(" · ");

    let story_suffix = story.map(|s| format!(" ({s})")).unwrap_or_default();
    let draft_suffix = if any_draft { " (DRAFT)" } else { "" };

    let mut parts: Vec<String> = vec![
        format!("Prompt tests{story_suffix}{draft_suffix}: {mark} {criteria_text}"),
        format!("{chk_passed}/{chk_total} checks"),
    ];
    let mut seen_other: Vec<String> = Vec::new();
    for lbl in &other_labels {
        if !seen_other.contains(lbl) {
            seen_other.push(lbl.clone());
        }
    }
    for lbl in seen_other {
        let cnt = other_labels.iter().filter(|x| *x == &lbl).count();
        parts.push(format!("{cnt} {lbl}"));
    }
    let usage = plural_count(total_calls, "AI call", "AI calls");
    if unknown_calls > 0 {
        parts.push(format!("{usage} + {unknown_calls} unknown"));
    } else {
        parts.push(usage);
    }
    parts.join(" · ")
}

/// Format human-readable `Check plan:` stderr lines matching `runtime-check-plan.mjs::checkPlanLines`.
pub fn format_check_plan_lines(
    selected_tests: &[pdd_core::discovery::MatchedTest],
    captured_sources: &[(String, String)],
    max_calls: Option<u64>,
    max_total_calls: Option<u64>,
    explicit_selection: bool,
) -> Vec<String> {
    let mut closure: Vec<String> = captured_sources.iter().map(|(p, _)| p.clone()).collect();
    closure.sort();
    closure.dedup();
    let closure_str = if closure.is_empty() {
        "unavailable".to_string()
    } else {
        closure.join(", ")
    };
    let source_by_path: std::collections::BTreeMap<&str, &str> = captured_sources
        .iter()
        .map(|(p, text)| (p.as_str(), text.as_str()))
        .collect();

    let reason = if explicit_selection {
        "explicit selection"
    } else {
        "no changed paths; conservative selection"
    };

    let mut lines = vec!["Check plan:".to_string()];
    let mut est_calls: u64 = 0;
    const LAZY_INTERFACE_SYNTHESIS_CALLS: u64 = 2;
    for t in selected_tests {
        let sp = t.story_path().unwrap_or(t.story());
        lines.push(format!("  target: {sp} ({}); {reason}", t.path()));
        lines.push(format!("    dependency closure: {closure_str}"));
        let doc = t.doc();
        let doc_has_sim = doc.is_some_and(|d| {
            d.get("$simulation")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.trim().is_empty())
                || d.get("simulation")
                    .and_then(Value::as_object)
                    .is_some_and(|o| !o.is_empty())
        });
        let mut missing_interfaces: std::collections::BTreeSet<&str> =
            std::collections::BTreeSet::new();
        let mut step_sum: u64 = 0;
        if let Some(steps) = doc.and_then(|d| d.get("steps")).and_then(Value::as_array) {
            for step in steps {
                let entry_path = step.get("entry_path").and_then(Value::as_str).unwrap_or("");
                let step_has_sim = doc_has_sim
                    || step
                        .get("simulation_overrides")
                        .and_then(Value::as_object)
                        .is_some_and(|o| !o.is_empty());
                let text = source_by_path.get(entry_path).copied().unwrap_or("");
                if !entry_path.is_empty() && !text.contains("<pdd-interface>") {
                    missing_interfaces.insert(entry_path);
                    step_sum = step_sum.saturating_add(if step_has_sim { 2 } else { 1 });
                } else {
                    step_sum = step_sum.saturating_add(1);
                }
            }
        } else {
            step_sum = 1;
        }
        let mut count = step_sum.saturating_add(
            (missing_interfaces.len() as u64).saturating_mul(LAZY_INTERFACE_SYNTHESIS_CALLS),
        );
        if let Some(mc) = max_calls {
            count = count.min(mc);
        }
        est_calls = est_calls.saturating_add(count);
    }

    let check_requests = (selected_tests.len() as u64).saturating_mul(2);
    let max_str = match max_calls {
        Some(mc) => {
            let raw_max = mc.saturating_mul(check_requests.max(1));
            let capped = match max_total_calls {
                Some(tot) => raw_max.min(tot),
                None => raw_max,
            };
            capped.to_string()
        }
        None => match max_total_calls {
            Some(tot) => tot.to_string(),
            None => "unknown".to_string(),
        },
    };
    let cap_note = match max_total_calls {
        Some(tot) => format!(" (capped by --max-total-calls {tot})"),
        None => String::new(),
    };
    lines.push(format!(
        "  Interpreter calls: about {est_calls}; at most {max_str} including one restart replacement per test{cap_note}; at most {check_requests} Check requests; lint: 0 model calls."
    ));
    let caps = match max_calls {
        Some(mc) => mc.to_string(),
        None => "server default".to_string(),
    };
    let ceiling = match max_total_calls {
        Some(tot) => format!("{tot} (--max-total-calls)"),
        None => "unbounded".to_string(),
    };
    lines.push(format!(
        "  Call policy: per-request cap {caps}; invocation ceiling {ceiling}; restart replacement at most 1 per test on confirmed service-restarted; unresolved prior reservations 0 (logical interpreter call limits; not dollar, token or provider-attempt guarantees)."
    ));
    lines
}
