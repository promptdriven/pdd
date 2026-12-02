//! Pure-Rust port of `src/core/uncited-clauses.mjs` + `uncitedClausesForBatch` (`#3775` / `#3738`):
//! Surfaces prompt clauses that no step cited in one saved `pdd test` batch.
//! Zero regexes: uses pure clause-ID set subtraction against `batch.clauses`.

use crate::check::reconcile::is_valid_uuid;
use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

const MAX_BATCH_FILE_BYTES: u64 = 16 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PromptClauseItem {
    pub id: String,
    pub path: String,
    pub line: i64,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NotCountedRow {
    pub test: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UncitedClausesResult {
    pub total: usize,
    pub cited: usize,
    pub uncited: Vec<PromptClauseItem>,
    pub not_counted: Vec<NotCountedRow>,
}

fn is_valid_batch_id(id: &str) -> bool {
    // Format: YYYYMMDD-HHMMSS-xxxx (e.g. 20261201-081710-727a)
    let parts: Vec<&str> = id.split('-').collect();
    parts.len() == 3
        && parts[0].len() == 8
        && parts[0].bytes().all(|b| b.is_ascii_digit())
        && parts[1].len() == 6
        && parts[1].bytes().all(|b| b.is_ascii_digit())
        && parts[2].len() >= 4
        && parts[2]
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
}

fn parse_clause(val: &Value) -> Option<PromptClauseItem> {
    let obj = val.as_object()?;
    let id = obj.get("id")?.as_str()?.to_string();
    let path = obj.get("path")?.as_str()?.to_string();
    let line = obj.get("line")?.as_i64()?;
    let text = obj.get("text")?.as_str()?.to_string();
    Some(PromptClauseItem {
        id,
        path,
        line,
        text,
    })
}

fn answer_steps(answer: &Value) -> Vec<&Map<String, Value>> {
    let Some(report) = answer
        .get("result")
        .and_then(|r| r.get("report"))
        .and_then(Value::as_object)
    else {
        return Vec::new();
    };
    if let Some(samples) = report.get("samples").and_then(Value::as_array) {
        let mut sample_steps = Vec::new();
        for sample in samples {
            if let Some(steps) = sample.get("steps").and_then(Value::as_array) {
                for step in steps {
                    if let Some(obj) = step.as_object() {
                        sample_steps.push(obj);
                    }
                }
            }
        }
        if !sample_steps.is_empty() {
            return sample_steps;
        }
    }
    report
        .get("steps")
        .and_then(Value::as_array)
        .map(|steps| steps.iter().filter_map(Value::as_object).collect())
        .unwrap_or_default()
}

fn step_citations(step: &Map<String, Value>) -> Option<Vec<String>> {
    if let Some(clauses) = step.get("clauses").and_then(Value::as_array) {
        return Some(
            clauses
                .iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect(),
        );
    }
    let checks: Vec<&Map<String, Value>> = step
        .get("checks")
        .and_then(Value::as_array)
        .map(|arr| arr.iter().filter_map(Value::as_object).collect())
        .unwrap_or_default();
    if !checks.is_empty()
        && checks
            .iter()
            .all(|chk| chk.get("clauses").and_then(Value::as_array).is_some())
    {
        let mut out = Vec::new();
        for chk in checks {
            if let Some(arr) = chk.get("clauses").and_then(Value::as_array) {
                for item in arr {
                    if let Some(s) = item.as_str() {
                        out.push(s.to_string());
                    }
                }
            }
        }
        return Some(out);
    }
    None
}

fn is_passing_step(step: &Map<String, Value>, answer_state: &str) -> bool {
    if step.get("error").is_some_and(|v| !v.is_null()) {
        return false;
    }
    if let Some(verdict) = step.get("verdict").and_then(Value::as_str) {
        return verdict == "passed";
    }
    let checks: Vec<&Map<String, Value>> = step
        .get("checks")
        .and_then(Value::as_array)
        .map(|arr| arr.iter().filter_map(Value::as_object).collect())
        .unwrap_or_default();
    if !checks.is_empty() {
        return checks
            .iter()
            .all(|chk| chk.get("passed").and_then(Value::as_bool) == Some(true));
    }
    !matches!(answer_state, "failed" | "refused" | "unknown")
}

fn row_closure(row: &Map<String, Value>) -> Option<Vec<String>> {
    let steps = row
        .get("binding_plan")
        .and_then(|bp| bp.get("steps"))
        .and_then(Value::as_array)?;
    let mut paths = Vec::new();
    for step in steps {
        if let Some(closure) = step.get("closure").and_then(Value::as_array) {
            for p in closure {
                if let Some(s) = p.as_str() {
                    paths.push(s.to_string());
                }
            }
        }
    }
    (!paths.is_empty()).then_some(paths)
}

/// Pure clause-ID subtraction matching `src/core/uncited-clauses.mjs::uncitedClauses`.
pub fn uncited_clauses<F>(batch: &Value, mut answer_for: F) -> Option<UncitedClausesResult>
where
    F: FnMut(&str) -> Option<Value>,
{
    let batch_obj = batch.as_object()?;
    let table: Vec<PromptClauseItem> = batch_obj
        .get("clauses")
        .and_then(Value::as_array)?
        .iter()
        .filter_map(parse_clause)
        .collect();
    if table.is_empty() {
        return None;
    }
    let known: HashSet<&str> = table.iter().map(|c| c.id.as_str()).collect();
    let mut cited: HashSet<String> = HashSet::new();
    let mut scope: HashSet<String> = HashSet::new();
    let mut whole_table = false;
    let mut counted = 0usize;
    let mut saw_passing_step_citation = false;
    let mut not_counted = Vec::new();

    for row_val in batch_obj
        .get("rows")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[])
    {
        let Some(row) = row_val.as_object() else {
            continue;
        };
        let test = row
            .get("test")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let req_id = row
            .get("request_ids")
            .and_then(Value::as_array)
            .and_then(|arr| arr.last())
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty());
        let Some(id) = req_id else {
            not_counted.push(NotCountedRow {
                test,
                reason: "not sent in this batch".to_string(),
            });
            continue;
        };
        let Some(answer) = answer_for(id) else {
            not_counted.push(NotCountedRow {
                test,
                reason: "answer unavailable".to_string(),
            });
            continue;
        };
        let answer_state = answer.get("state").and_then(Value::as_str).unwrap_or("");
        let steps = answer_steps(&answer);
        let per_step: Vec<Option<Vec<String>>> = steps.iter().map(|s| step_citations(s)).collect();
        if steps.is_empty() || per_step.iter().any(Option::is_none) {
            let reason = if per_step.iter().any(Option::is_some) {
                "incomplete step citations"
            } else {
                "no step citations"
            };
            not_counted.push(NotCountedRow {
                test,
                reason: reason.to_string(),
            });
            continue;
        }
        counted += 1;
        if steps.iter().any(|s| is_passing_step(s, answer_state)) {
            saw_passing_step_citation = true;
        }
        for ids in per_step.into_iter().flatten() {
            for cid in ids {
                if known.contains(cid.as_str()) {
                    cited.insert(cid);
                }
            }
        }
        if let Some(closure) = row_closure(row) {
            for path in closure {
                scope.insert(path);
            }
        } else {
            whole_table = true;
        }
    }

    if counted == 0 || !saw_passing_step_citation {
        return None;
    }

    let in_scope: Vec<PromptClauseItem> = if whole_table {
        table
    } else {
        table
            .into_iter()
            .filter(|c| scope.contains(&c.path))
            .collect()
    };
    if in_scope.is_empty() {
        return None;
    }
    let total = in_scope.len();
    let uncited: Vec<PromptClauseItem> = in_scope
        .into_iter()
        .filter(|c| !cited.contains(&c.id))
        .collect();
    let cited_count = total - uncited.len();
    Some(UncitedClausesResult {
        total,
        cited: cited_count,
        uncited,
        not_counted,
    })
}

pub fn uncited_clause_lines(result: &UncitedClausesResult, details: bool) -> Vec<String> {
    let head = if result.uncited.is_empty() {
        format!(
            "All {} prompt clauses are covered by at least one step (per the interpreter).",
            result.total
        )
    } else if details {
        format!(
            "{} of {} prompt clauses are not covered by any step (per the interpreter):",
            result.uncited.len(),
            result.total
        )
    } else {
        format!(
            "{} of {} prompt clauses are not covered by any step (per the interpreter). Run with --details to list them.",
            result.uncited.len(),
            result.total
        )
    };
    let mut lines = vec![head];
    if details {
        for clause in &result.uncited {
            lines.push(format!(
                "  {}:{}  {}",
                clause.path, clause.line, clause.text
            ));
        }
    }
    if !result.not_counted.is_empty() {
        let tests: Vec<String> = result
            .not_counted
            .iter()
            .map(|item| format!("{} ({})", item.test, item.reason))
            .collect();
        let has_unsent = result
            .not_counted
            .iter()
            .any(|item| item.reason == "not sent in this batch");
        let hint = if has_unsent {
            format!(
                " Run with --fresh to count {}.",
                if result.not_counted.len() == 1 {
                    "it"
                } else {
                    "them"
                }
            )
        } else {
            String::new()
        };
        lines.push(format!("Not counted: {}.{hint}", tests.join(", ")));
    }
    lines
}

fn read_safe_regular_json(path: &Path) -> Option<Value> {
    let meta = fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink()
        || !meta.file_type().is_file()
        || meta.len() > MAX_BATCH_FILE_BYTES
    {
        return None;
    }
    let text = fs::read_to_string(path).ok()?;
    serde_json::from_str(&text).ok()
}

fn canonical_path(p: &Path) -> PathBuf {
    fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())
}

pub fn has_saved_summary_error(state_dir: &Path, batch_id: &str) -> bool {
    if !is_valid_batch_id(batch_id) {
        return false;
    }
    let path = state_dir
        .join("batches")
        .join(batch_id)
        .join("summary.json");
    let Some(val) = read_safe_regular_json(&path) else {
        return false;
    };
    val.get("message")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.is_empty())
}

/// Safe batch-scoped reader matching `runtime-seam.mjs::uncitedClausesForBatch` (`#3738`).
pub fn uncited_clauses_for_batch(
    state_dir: &Path,
    batch_id: &str,
    root: &Path,
) -> Option<UncitedClausesResult> {
    if !is_valid_batch_id(batch_id) {
        return None;
    }
    let folder = state_dir.join("batches").join(batch_id);
    let folder_meta = fs::symlink_metadata(&folder).ok()?;
    if folder_meta.file_type().is_symlink() || !folder_meta.file_type().is_dir() {
        return None;
    }
    let batch = read_safe_regular_json(&folder.join("batch.json"))?;
    let batch_obj = batch.as_object()?;
    let batch_root = batch_obj.get("root")?.as_str()?;
    if canonical_path(Path::new(batch_root)) != canonical_path(root) {
        return None;
    }
    let intent_ok = batch_obj.get("intent").and_then(Value::as_str) == Some("check")
        || (!batch_obj.contains_key("intent")
            && batch_obj.get("version").and_then(Value::as_u64) == Some(1));
    if !intent_ok {
        return None;
    }
    uncited_clauses(&batch, |id| {
        if !is_valid_uuid(id) {
            return None;
        }
        let ans = read_safe_regular_json(&folder.join(format!("{id}.json")))?;
        if ans.get("requestId").and_then(Value::as_str) == Some(id) {
            Some(ans)
        } else {
            None
        }
    })
}

/// Attach `uncited_clauses` and `clause_citations` onto a rendered `pdd test --json` payload
/// when all `#3775` guards hold (non-empty `rows`, valid `batch`, no top-level `message`, exit != 2|5).
pub fn attach_uncited_to_json(
    rendered_json: &str,
    exit_code: i32,
    state_dir: &Path,
    root: &Path,
) -> String {
    if exit_code == 2 || exit_code == 5 {
        return rendered_json.to_string();
    }
    let Ok(mut val) = serde_json::from_str::<Value>(rendered_json) else {
        return rendered_json.to_string();
    };
    let Some(obj) = val.as_object_mut() else {
        return rendered_json.to_string();
    };
    let has_rows = obj
        .get("rows")
        .and_then(Value::as_array)
        .is_some_and(|rows| !rows.is_empty());
    let has_error_message = obj.get("message").and_then(Value::as_str).is_some();
    let batch_id = obj.get("batch").and_then(Value::as_str).map(String::from);
    if !has_rows || has_error_message {
        return rendered_json.to_string();
    }
    let Some(bid) = batch_id else {
        return rendered_json.to_string();
    };
    let Some(res) = uncited_clauses_for_batch(state_dir, &bid, root) else {
        return rendered_json.to_string();
    };
    if let Ok(uncited_val) = serde_json::to_value(&res.uncited) {
        obj.insert("uncited_clauses".to_string(), uncited_val);
    }
    obj.insert(
        "clause_citations".to_string(),
        serde_json::json!({
            "total": res.total,
            "cited": res.cited,
            "not_counted": res.not_counted,
        }),
    );
    match serde_json::to_string(&val) {
        Ok(s) => format!("{s}\n"),
        Err(_) => rendered_json.to_string(),
    }
}

/// Append uncited prompt clause summary lines onto rendered `pdd test` text output when all
/// `#3775` guards hold (exit != 2|5, summary line rendered, no summary error message).
pub fn append_uncited_to_text(
    rendered_text: &str,
    exit_code: i32,
    state_dir: &Path,
    batch_id: &str,
    root: &Path,
    details: bool,
) -> String {
    if exit_code == 2 || exit_code == 5 || has_saved_summary_error(state_dir, batch_id) {
        return rendered_text.to_string();
    }
    let has_summary_line = rendered_text.lines().any(|line| {
        line.starts_with("Prompt tests:")
            || line.starts_with("Prompt tests (")
            || line.starts_with("Runtime check:")
            || line.starts_with("Runtime check (")
    });
    if !has_summary_line {
        return rendered_text.to_string();
    }
    let Some(res) = uncited_clauses_for_batch(state_dir, batch_id, root) else {
        return rendered_text.to_string();
    };
    let lines = uncited_clause_lines(&res, details);
    if lines.is_empty() {
        return rendered_text.to_string();
    }
    let mut out = rendered_text.to_string();
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }
    for line in lines {
        out.push_str(&line);
        out.push('\n');
    }
    out
}
