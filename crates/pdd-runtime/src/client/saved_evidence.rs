//! Read-only saved check evidence reader (`savedStoryEvidence` parity with
//! `@promptdriven/runtime-client@1.1.4` / `pdd@0.1.54`).
//!
//! Invariants:
//! - Strictly local read-only: NEVER validates `PDD_RUNTIME_URL`, NEVER touches network or `gh`,
//!   and NEVER creates or mutates `$PDD_STATE_DIR` or any files inside it.

use crate::client::archive::{capture_source, CaptureSourceOptions, CapturedSource};
use pdd_infra::path::posix_basename;
use pdd_infra::redact::cause_text;
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SavedStoryEvidenceItem {
    pub story: String,
    pub pass: bool,
    pub current: bool,
    pub result: String,
    pub at: i64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SavedStoryEvidenceResult {
    pub stories: Vec<SavedStoryEvidenceItem>,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct SavedStoryEvidenceInput<'a> {
    pub root: &'a Path,
    pub comparison_root: Option<&'a Path>,
    pub any_root: bool,
    pub limit: Option<usize>,
}

fn batch_name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^\d{8}-\d{6}-[a-z0-9]{4}$").expect("valid batch regex"))
}

fn uuid_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$")
            .expect("valid uuid regex")
    })
}

fn sha256_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[a-f0-9]{64}$").expect("valid sha256 regex"))
}

fn canonical_path(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn is_relative_file(path: &str) -> bool {
    !path.is_empty()
        && !path.starts_with('/')
        && !path.contains('\\')
        && path
            .split('/')
            .all(|part| !part.is_empty() && part != "." && part != "..")
}

fn read_regular_text(path: &Path) -> Result<String, std::io::Error> {
    let meta = fs::symlink_metadata(path)?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(std::io::Error::new(
            ErrorKind::InvalidInput,
            "not a regular file",
        ));
    }
    fs::read_to_string(path)
}

fn io_error_code(err: &std::io::Error) -> String {
    match err.kind() {
        ErrorKind::NotFound => "ENOENT".to_string(),
        ErrorKind::PermissionDenied => "EACCES".to_string(),
        ErrorKind::NotADirectory => "ENOTDIR".to_string(),
        ErrorKind::IsADirectory => "EISDIR".to_string(),
        _ => cause_text(&err.to_string(), &[]),
    }
}

fn batches_dir(env: &BTreeMap<String, String>, root: &Path) -> Option<PathBuf> {
    let base = crate::client::auth::resolve_runtime_state_dir(env, Some(root), false, true).ok()?;
    Some(base.join("batches"))
}

fn is_diagnostic_batch(batch: &Map<String, Value>) -> bool {
    if batch.get("diagnostic_subset").and_then(Value::as_bool) == Some(true) {
        return true;
    }
    batch
        .get("rows")
        .and_then(Value::as_array)
        .is_some_and(|rows| {
            rows.iter()
                .any(|r| r.get("diagnostic_subset").and_then(Value::as_bool) == Some(true))
        })
}

fn is_nonblank_str(val: Option<&Value>) -> bool {
    val.and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
}

pub(crate) fn valid_saved_call_ceiling(
    row: &Map<String, Value>,
    allow_server_default: bool,
) -> bool {
    match row.get("max_calls") {
        None | Some(Value::Null) => allow_server_default,
        Some(v) => v.as_i64().is_some_and(|n| (1..=1000).contains(&n)),
    }
}

fn valid_saved_check(row: &Map<String, Value>, allow_server_default: bool) -> bool {
    if !valid_saved_call_ceiling(row, allow_server_default) {
        return false;
    }
    let Some(criteria_total) = row.get("criteria_total").and_then(Value::as_i64) else {
        return false;
    };
    if criteria_total <= 0 {
        return false;
    }
    let Some(steps) = row.get("steps").and_then(Value::as_array) else {
        return false;
    };
    if steps.is_empty() {
        return false;
    }
    let mut step_ids = HashSet::new();
    let mut criteria = HashSet::new();
    for step_val in steps {
        let Some(step) = step_val.as_object() else {
            return false;
        };
        let Some(step_id) = step
            .get("step_id")
            .and_then(Value::as_str)
            .filter(|s| !s.trim().is_empty())
        else {
            return false;
        };
        if !step_ids.insert(step_id) {
            return false;
        }
        if !is_nonblank_str(step.get("entry_path")) || !is_nonblank_str(step.get("operation")) {
            return false;
        }
        let Some(checks) = step.get("checks").and_then(Value::as_array) else {
            return false;
        };
        if checks.is_empty() {
            return false;
        }
        for chk_val in checks {
            let Some(chk) = chk_val.as_object() else {
                return false;
            };
            let Some(cid) = chk
                .get("criterion_id")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
            else {
                return false;
            };
            criteria.insert(cid);
        }
    }
    criteria.len() == criteria_total as usize
}

fn unsaved_post_outcome(row: &Map<String, Value>) -> bool {
    let post_verdict = row.get("post_verdict").and_then(Value::as_str);
    if matches!(post_verdict, Some("not_run" | "busy" | "stop" | "refused")) {
        return true;
    }
    let recovery = row.get("recovery_state").and_then(Value::as_str);
    let state = row.get("state").and_then(Value::as_str);
    if recovery == Some("not_run") || matches!(state, Some("not_run" | "not run")) {
        return true;
    }
    if post_verdict.is_none()
        && row.get("busy").and_then(Value::as_bool) == Some(true)
        && (recovery == Some("waiting") || state == Some("waiting"))
    {
        return true;
    }
    post_verdict.is_none()
        && recovery == Some("refused")
        && row
            .get("refusals")
            .and_then(Value::as_array)
            .is_some_and(|arr| !arr.is_empty())
}

fn parse_batch_created_at_ms(batch: &Map<String, Value>) -> i64 {
    let Some(val) = batch.get("created_at") else {
        return 0;
    };
    if let Some(s) = val.as_str() {
        return chrono::DateTime::parse_from_rfc3339(s)
            .map(|dt| dt.timestamp_millis())
            .unwrap_or(0);
    }
    if let Some(n) = val.as_i64() {
        return if n > 0 && n < 10_000_000_000 {
            n.saturating_mul(1000)
        } else {
            n
        };
    }
    if let Some(f) = val.as_f64().filter(|f| f.is_finite()) {
        return f as i64;
    }
    0
}

fn parse_row_at_ms(row: &Map<String, Value>, batch_created_ms: i64) -> i64 {
    if let Some(n) = row.get("ended_at").and_then(Value::as_i64) {
        return n;
    }
    if let Some(f) = row
        .get("ended_at")
        .and_then(Value::as_f64)
        .filter(|f| f.is_finite())
    {
        return f as i64;
    }
    batch_created_ms
}

fn valid_story_snapshot(snapshot: &Value, story: &str, story_tests: &[String]) -> bool {
    let Some(obj) = snapshot.as_object() else {
        return false;
    };
    if obj.get("story_path").and_then(Value::as_str) != Some(story) {
        return false;
    }
    if obj
        .get("unavailable")
        .and_then(Value::as_array)
        .is_some_and(|arr| !arr.is_empty())
    {
        return false;
    }
    let Some(tests) = obj.get("tests").and_then(Value::as_array) else {
        return false;
    };
    if !story_tests
        .iter()
        .all(|t| tests.iter().any(|v| v.as_str() == Some(t.as_str())))
    {
        return false;
    }
    let Some(files) = obj.get("files").and_then(Value::as_array) else {
        return false;
    };
    if files.is_empty()
        || !files.iter().all(|f| {
            f.as_object().is_some_and(|fo| {
                fo.get("path").and_then(Value::as_str).is_some()
                    && fo
                        .get("sha256")
                        .and_then(Value::as_str)
                        .is_some_and(|s| sha256_re().is_match(s))
            })
        })
    {
        return false;
    }
    let Some(refs) = obj.get("references").and_then(Value::as_array) else {
        return false;
    };
    refs.iter().all(|r| {
        r.as_object().is_some_and(|ro| {
            ro.get("kind").and_then(Value::as_str).is_some()
                && ro.get("target").and_then(Value::as_str).is_some()
        })
    })
}

fn snapshot_matches_capture(snapshot: &Value, captured: &CapturedSource) -> bool {
    let Some(files) = snapshot.get("files").and_then(Value::as_array) else {
        return false;
    };
    let mut saved: Vec<(&str, &str)> = files
        .iter()
        .filter_map(|f| {
            let fo = f.as_object()?;
            Some((fo.get("path")?.as_str()?, fo.get("sha256")?.as_str()?))
        })
        .collect();
    saved.sort_unstable();
    let mut live: Vec<(&str, &str)> = captured
        .sources()
        .iter()
        .map(|s| (s.path(), s.sha256()))
        .collect();
    live.sort_unstable();
    saved == live
}

fn own_not_checked_ids(row: &Map<String, Value>) -> HashSet<String> {
    let arr = row
        .get("own_not_checked")
        .and_then(Value::as_array)
        .or_else(|| row.get("not_checked").and_then(Value::as_array));
    let Some(items) = arr else {
        return HashSet::new();
    };
    items
        .iter()
        .filter_map(|item| {
            item.get("criterion_id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(String::from)
        })
        .collect()
}

fn build_criterion_key_map(row: &Map<String, Value>) -> HashMap<String, String> {
    let Some(texts) = row.get("criterion_texts").and_then(Value::as_object) else {
        return HashMap::new();
    };
    let entries: Vec<(&str, &str)> = texts
        .iter()
        .filter_map(|(k, v)| (!k.is_empty()).then_some((k.as_str(), v.as_str()?)))
        .collect();
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for &(_, text) in &entries {
        *counts.entry(text).or_insert(0) += 1;
    }
    let mut by_id = HashMap::new();
    for (id, text) in entries {
        let key = if counts.get(text).copied().unwrap_or(0) == 1 {
            format!("text:{text}")
        } else {
            format!("id:{id}")
        };
        by_id.insert(id.to_string(), key);
    }
    by_id
}

fn criterion_key_for(by_id: &HashMap<String, String>, cid: &str) -> Option<String> {
    if let Some(k) = by_id.get(cid) {
        return Some(k.clone());
    }
    (!cid.is_empty()).then(|| format!("id:{cid}"))
}

fn collect_receipt_checks(answer: &Map<String, Value>) -> (usize, usize) {
    let Some(result) = answer.get("result").and_then(Value::as_object) else {
        return (0, 0);
    };
    let mut checks: Vec<&Value> = Vec::new();
    if let Some(report) = result.get("report").and_then(Value::as_object) {
        if let Some(samples) = report.get("samples").and_then(Value::as_array) {
            for sample in samples {
                if let Some(steps) = sample.get("steps").and_then(Value::as_array) {
                    for step in steps {
                        if let Some(chks) = step.get("checks").and_then(Value::as_array) {
                            checks.extend(chks.iter());
                        }
                    }
                }
            }
        }
        if checks.is_empty() {
            if let Some(steps) = report.get("steps").and_then(Value::as_array) {
                for step in steps {
                    if let Some(chks) = step.get("checks").and_then(Value::as_array) {
                        checks.extend(chks.iter());
                    }
                }
            }
        }
    }
    if checks.is_empty() {
        if let Some(chks) = result.get("checks").and_then(Value::as_array) {
            checks.extend(chks.iter());
        }
    }
    let total = checks.len();
    let passed = checks
        .iter()
        .filter(|c| c.get("passed").and_then(Value::as_bool) == Some(true))
        .count();
    (total, passed)
}

struct RowReceiptVerdict {
    pass: bool,
    own_passed: bool,
    passed_keys: HashSet<String>,
    required_keys: HashSet<String>,
    legacy_incomplete: bool,
}

fn evaluate_row_receipt(
    row: &Map<String, Value>,
    answer: &Map<String, Value>,
    expected_id: &str,
    legacy: bool,
) -> RowReceiptVerdict {
    let mut verdict = RowReceiptVerdict {
        pass: false,
        own_passed: false,
        passed_keys: HashSet::new(),
        required_keys: HashSet::new(),
        legacy_incomplete: false,
    };

    if answer.get("requestId").and_then(Value::as_str) != Some(expected_id)
        || answer.get("id").and_then(Value::as_str) != Some(expected_id)
        || answer.get("command").and_then(Value::as_str) != Some("check")
    {
        return verdict;
    }

    let answer_state = answer.get("state").and_then(Value::as_str).unwrap_or("");
    let result_obj = answer.get("result").and_then(Value::as_object);
    let has_refusals = result_obj
        .and_then(|r| r.get("refusals"))
        .and_then(Value::as_array)
        .is_some_and(|arr| !arr.is_empty());
    let exit_code_ok = result_obj
        .and_then(|r| r.get("exitCode"))
        .and_then(Value::as_i64)
        .is_none_or(|c| c == 0);
    let (checks_total, checks_passed) = collect_receipt_checks(answer);
    let view_passed = answer_state == "passed"
        && !has_refusals
        && exit_code_ok
        && checks_total > 0
        && checks_passed == checks_total;

    let criteria_total = row
        .get("criteria_total")
        .and_then(Value::as_i64)
        .unwrap_or(0);
    let mut authored: Vec<String> = row
        .get("criterion_texts")
        .and_then(Value::as_object)
        .map(|m| m.keys().cloned().collect())
        .unwrap_or_default();
    if legacy {
        let mut from_checks = Vec::new();
        let mut seen = HashSet::new();
        if let Some(steps) = row.get("steps").and_then(Value::as_array) {
            for step in steps {
                if let Some(checks) = step.get("checks").and_then(Value::as_array) {
                    for chk in checks {
                        if let Some(cid) = chk.get("criterion_id").and_then(Value::as_str) {
                            if seen.insert(cid.to_string()) {
                                from_checks.push(cid.to_string());
                            }
                        }
                    }
                }
            }
        }
        let authored_set: HashSet<&str> = authored.iter().map(String::as_str).collect();
        if authored.len() as i64 != criteria_total
            || !from_checks
                .iter()
                .all(|c| authored_set.contains(c.as_str()))
        {
            authored = from_checks;
        }
    }
    let authored_set: HashSet<&str> = authored.iter().map(String::as_str).collect();
    let criteria_arr = result_obj
        .and_then(|r| r.get("report"))
        .and_then(Value::as_object)
        .and_then(|rep| rep.get("criterion_results"))
        .and_then(Value::as_array);

    if legacy {
        let legacy_ok = criteria_arr.is_some_and(|arr| {
            arr.len() as i64 == criteria_total
                && arr
                    .iter()
                    .filter_map(|item| item.get("criterion_id").and_then(Value::as_str))
                    .collect::<HashSet<_>>()
                    .len() as i64
                    == criteria_total
                && arr.iter().all(|item| {
                    item.get("criterion_id")
                        .and_then(Value::as_str)
                        .is_some_and(|cid| authored_set.contains(cid))
                })
        });
        if !legacy_ok {
            verdict.legacy_incomplete = true;
        }
    }

    let key_map = build_criterion_key_map(row);
    for cid in &authored {
        if let Some(k) = criterion_key_for(&key_map, cid) {
            verdict.required_keys.insert(k);
        }
    }

    if let Some(criteria) = criteria_arr {
        let unique_cids: HashSet<&str> = criteria
            .iter()
            .filter_map(|item| item.get("criterion_id").and_then(Value::as_str))
            .collect();
        let all_authored_passed = criteria.iter().all(|item| {
            item.get("criterion_id")
                .and_then(Value::as_str)
                .is_some_and(|cid| authored_set.contains(cid))
                && item.get("status").and_then(Value::as_str) == Some("passed")
        });
        if view_passed
            && criteria_total > 0
            && authored.len() as i64 == criteria_total
            && unique_cids.len() as i64 == criteria_total
            && all_authored_passed
        {
            verdict.pass = true;
        }

        let own_unchecked = own_not_checked_ids(row);
        let no_failed_or_unknown = criteria.iter().all(|item| {
            item.get("criterion_id")
                .and_then(Value::as_str)
                .is_some_and(|cid| authored_set.contains(cid))
                && !matches!(
                    item.get("status").and_then(Value::as_str),
                    Some("failed" | "unknown")
                )
        });
        if view_passed
            && criteria_total > 0
            && authored.len() as i64 == criteria_total
            && no_failed_or_unknown
        {
            let passed_by_id: HashSet<&str> = criteria
                .iter()
                .filter_map(|item| {
                    if item.get("status").and_then(Value::as_str) != Some("passed") {
                        return None;
                    }
                    let cid = item.get("criterion_id").and_then(Value::as_str)?;
                    (!own_unchecked.contains(cid)).then_some(cid)
                })
                .collect();
            let own_required: Vec<&str> = authored
                .iter()
                .map(String::as_str)
                .filter(|cid| !own_unchecked.contains(*cid))
                .collect();
            if !own_required.is_empty() && own_required.iter().all(|cid| passed_by_id.contains(cid))
            {
                verdict.own_passed = true;
                for cid in passed_by_id {
                    if let Some(k) = criterion_key_for(&key_map, cid) {
                        verdict.passed_keys.insert(k);
                    }
                }
            }
        }
    }

    verdict
}

#[derive(Debug, Clone)]
struct GroupedStory {
    story: String,
    pass: bool,
    own_passed: bool,
    passed_keys: HashSet<String>,
    required_keys: HashSet<String>,
    current: bool,
    at: i64,
}

type CaptureMemoKey = (PathBuf, Vec<String>, bool);

fn format_saved_warning(path: &Path, detail: &str) -> String {
    format!(
        "Could not read saved checks {} ({}).",
        path.display(),
        cause_text(detail, &[])
    )
}

/// Read saved check evidence from `$PDD_STATE_DIR/batches/` (or `$HOME/.pdd/runtime/batches/`)
/// without touching `PDD_RUNTIME_URL`, network, `gh`, or mutating state on disk.
pub fn read_saved_story_evidence(
    input: &SavedStoryEvidenceInput<'_>,
    env: &BTreeMap<String, String>,
) -> SavedStoryEvidenceResult {
    let mut stories = Vec::new();
    let mut warnings = Vec::new();

    let Some(directory) = batches_dir(env, input.root) else {
        return SavedStoryEvidenceResult { stories, warnings };
    };
    let entries = match fs::read_dir(&directory) {
        Ok(rd) => rd,
        Err(err) => {
            if err.kind() != ErrorKind::NotFound {
                warnings.push(format_saved_warning(&directory, &io_error_code(&err)));
            }
            return SavedStoryEvidenceResult { stories, warnings };
        }
    };

    let mut names: Vec<String> = entries
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| batch_name_re().is_match(n))
        .collect();
    names.sort();
    if let Some(lim) = input.limit.filter(|&n| n > 0) {
        if names.len() > lim {
            names = names.split_off(names.len() - lim);
        }
    }

    let wanted_root = (!input.any_root).then(|| canonical_path(input.root));
    let mut capture_memo: HashMap<CaptureMemoKey, Result<CapturedSource, String>> = HashMap::new();

    let mut get_capture = |compare_folder: &Path,
                           tests: &[String],
                           exclude_fixture_projects: bool|
     -> Result<CapturedSource, String> {
        let key = (
            compare_folder.to_path_buf(),
            tests.to_vec(),
            exclude_fixture_projects,
        );
        if let Some(cached) = capture_memo.get(&key) {
            return cached.clone();
        }
        let res = capture_source(
            compare_folder,
            &CaptureSourceOptions {
                tests: Some(tests),
                extra_paths: &[],
                extra_files: &[],
                app_map: None,
                exclude_fixture_projects,
            },
        )
        .map_err(|e| e.message().to_string());
        capture_memo.insert(key, res.clone());
        res
    };

    for name in names {
        let folder = directory.join(&name);
        let batch_path = folder.join("batch.json");
        let raw_batch = match read_regular_text(&batch_path) {
            Ok(text) => text,
            Err(err) => {
                warnings.push(format_saved_warning(&batch_path, &io_error_code(&err)));
                continue;
            }
        };
        let batch_val: Value = match serde_json::from_str(&raw_batch) {
            Ok(v) => v,
            Err(err) => {
                warnings.push(format_saved_warning(&batch_path, &err.to_string()));
                continue;
            }
        };
        let Some(batch_obj) = batch_val.as_object() else {
            warnings.push(format_saved_warning(&batch_path, "invalid batch"));
            continue;
        };
        let valid_header = batch_obj.get("version").and_then(Value::as_u64) == Some(1)
            && batch_obj.get("batch").and_then(Value::as_str) == Some(name.as_str())
            && batch_obj.get("root").and_then(Value::as_str).is_some()
            && batch_obj.get("rows").and_then(Value::as_array).is_some();
        if !valid_header {
            warnings.push(format_saved_warning(&batch_path, "invalid batch"));
            continue;
        }
        if is_diagnostic_batch(batch_obj) {
            continue;
        }
        let batch_root = batch_obj.get("root").and_then(Value::as_str).unwrap_or("");
        if let Some(ref wanted) = wanted_root {
            if canonical_path(Path::new(batch_root)) != *wanted {
                continue;
            }
        }
        let legacy = !batch_obj.contains_key("intent");
        let intent = batch_obj.get("intent").and_then(Value::as_str);
        let raw_rows = batch_obj
            .get("rows")
            .and_then(Value::as_array)
            .expect("validated rows array");
        if intent != Some("check") {
            if !legacy {
                continue;
            }
            if !raw_rows
                .iter()
                .all(|r| r.as_object().is_some_and(|ro| valid_saved_check(ro, false)))
            {
                warnings.push("Older checks are not counted; run pdd test again.".to_string());
                continue;
            }
        }

        let rows_valid = raw_rows.iter().all(|r| {
            r.as_object().is_some_and(|ro| {
                ro.get("test")
                    .and_then(Value::as_str)
                    .is_some_and(is_relative_file)
                    && ro
                        .get("story")
                        .and_then(Value::as_str)
                        .is_some_and(is_relative_file)
                    && ro.get("request_ids").and_then(Value::as_array).is_some()
            })
        });
        if !rows_valid {
            warnings.push(format_saved_warning(&batch_path, "invalid Story identity"));
            continue;
        }

        let batch_files: Vec<&str> = batch_obj
            .get("files")
            .and_then(Value::as_array)
            .map(|arr| arr.iter().filter_map(Value::as_str).collect())
            .unwrap_or_default();

        let mut normalized_rows: Vec<(String, String, &Map<String, Value>)> =
            Vec::with_capacity(raw_rows.len());
        let mut identity_ok = true;
        for row_val in raw_rows {
            let ro = row_val.as_object().expect("validated row object");
            let test = ro.get("test").and_then(Value::as_str).unwrap_or("");
            let story_raw = ro.get("story").and_then(Value::as_str).unwrap_or("");
            let resolved_story = if story_raw.ends_with(".md") {
                Some(story_raw.to_string())
            } else if let Some(sp) = ro.get("story_path").and_then(Value::as_str).filter(|p| {
                is_relative_file(p)
                    && p.ends_with(".md")
                    && posix_basename(p).strip_suffix(".md") == Some(story_raw)
            }) {
                Some(sp.to_string())
            } else {
                let candidates: BTreeSet<&str> = batch_files
                    .iter()
                    .copied()
                    .filter(|f| {
                        is_relative_file(f)
                            && f.ends_with(".md")
                            && posix_basename(f).strip_suffix(".md") == Some(story_raw)
                    })
                    .collect();
                if candidates.len() == 1 {
                    candidates.into_iter().next().map(String::from)
                } else {
                    None
                }
            };
            let Some(story) = resolved_story else {
                identity_ok = false;
                break;
            };
            normalized_rows.push((story, test.to_string(), ro));
        }
        if !identity_ok {
            warnings.push(format_saved_warning(
                &batch_path,
                "missing or ambiguous Story identity",
            ));
            continue;
        }

        let mut selected: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (story, test, _) in &normalized_rows {
            selected
                .entry(story.clone())
                .or_default()
                .insert(test.clone());
        }

        let mut story_current: HashMap<String, bool> = HashMap::new();
        let batch_sha = batch_obj
            .get("source_sha256")
            .and_then(Value::as_str)
            .filter(|s| sha256_re().is_match(s));
        if let (Some(comp), Some(expected_sha)) = (input.comparison_root, batch_sha) {
            let compare_folder = canonical_path(comp);
            let exclude_fixture_projects = batch_obj
                .get("exclude_fixture_projects")
                .and_then(Value::as_bool)
                == Some(true);
            let all_tests: Vec<String> = normalized_rows
                .iter()
                .map(|(_, t, _)| t.clone())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            let snapshots: &[Value] = batch_obj
                .get("contract_snapshots")
                .and_then(Value::as_array)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let mut batch_current_cached: Option<bool> = None;

            for (story, test_set) in &selected {
                let story_tests: Vec<String> = test_set.iter().cloned().collect();
                if let Some(snapshot) = snapshots
                    .iter()
                    .find(|item| valid_story_snapshot(item, story, &story_tests))
                {
                    match get_capture(&compare_folder, &story_tests, exclude_fixture_projects) {
                        Ok(live) => {
                            story_current
                                .insert(story.clone(), snapshot_matches_capture(snapshot, &live));
                        }
                        Err(err) => {
                            warnings.push(format_saved_warning(&batch_path, &err));
                            story_current.insert(story.clone(), false);
                        }
                    }
                    continue;
                }
                let is_curr = match batch_current_cached {
                    Some(b) => b,
                    None => {
                        let computed = match get_capture(
                            &compare_folder,
                            &all_tests,
                            exclude_fixture_projects,
                        ) {
                            Ok(live) => live.sha256() == expected_sha,
                            Err(err) => {
                                warnings.push(format_saved_warning(&batch_path, &err));
                                false
                            }
                        };
                        batch_current_cached = Some(computed);
                        computed
                    }
                };
                story_current.insert(story.clone(), is_curr);
            }
        }

        let batch_created_ms = parse_batch_created_at_ms(batch_obj);
        let mut sent: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut grouped: BTreeMap<String, GroupedStory> = BTreeMap::new();

        for (story, test, ro) in &normalized_rows {
            let req_ids: Vec<&str> = ro
                .get("request_ids")
                .and_then(Value::as_array)
                .map(|arr| arr.iter().filter_map(Value::as_str).collect())
                .unwrap_or_default();
            if req_ids.is_empty() {
                continue;
            }
            sent.entry(story.clone()).or_default().insert(test.clone());

            let mut verdict = RowReceiptVerdict {
                pass: false,
                own_passed: false,
                passed_keys: HashSet::new(),
                required_keys: HashSet::new(),
                legacy_incomplete: false,
            };

            if let Some(last_id) = req_ids.last().copied().filter(|id| uuid_re().is_match(id)) {
                let receipt_path = folder.join(format!("{last_id}.json"));
                match read_regular_text(&receipt_path) {
                    Ok(raw_receipt) => match serde_json::from_str::<Value>(&raw_receipt) {
                        Ok(Value::Object(answer_obj)) => {
                            verdict = evaluate_row_receipt(ro, &answer_obj, last_id, legacy);
                            if verdict.legacy_incomplete {
                                warnings.push(
                                    "Older checks are not counted; run pdd test again.".to_string(),
                                );
                            }
                        }
                        Ok(_) => {
                            warnings.push(format_saved_warning(&receipt_path, "invalid receipt"))
                        }
                        Err(err) => {
                            warnings.push(format_saved_warning(&receipt_path, &err.to_string()))
                        }
                    },
                    Err(err) => {
                        if !(err.kind() == ErrorKind::NotFound && unsaved_post_outcome(ro)) {
                            warnings
                                .push(format_saved_warning(&receipt_path, &io_error_code(&err)));
                        }
                    }
                }
            }

            let at = parse_row_at_ms(ro, batch_created_ms);
            let current = story_current.get(story).copied().unwrap_or(false);
            let entry = grouped
                .entry(story.clone())
                .or_insert_with(|| GroupedStory {
                    story: story.clone(),
                    pass: true,
                    own_passed: true,
                    passed_keys: HashSet::new(),
                    required_keys: HashSet::new(),
                    current,
                    at,
                });
            entry.pass = entry.pass && verdict.pass;
            entry.own_passed = entry.own_passed && verdict.own_passed;
            entry.passed_keys.extend(verdict.passed_keys);
            entry.required_keys.extend(verdict.required_keys);
            entry.current = current;
            if at > entry.at {
                entry.at = at;
            }
        }

        for row in grouped.into_values() {
            let sibling_count = selected.get(&row.story).map_or(0, BTreeSet::len);
            let sent_count = sent.get(&row.story).map_or(0, BTreeSet::len);
            let union_pass = sibling_count > 1
                && sent_count == sibling_count
                && row.own_passed
                && !row.required_keys.is_empty()
                && row
                    .required_keys
                    .iter()
                    .all(|k| row.passed_keys.contains(k));
            let story_pass = row.pass || union_pass;
            if story_pass && sent_count != sibling_count {
                continue;
            }
            stories.push(SavedStoryEvidenceItem {
                story: row.story,
                pass: story_pass,
                current: row.current,
                result: if story_pass {
                    "✓".to_string()
                } else {
                    "no verdict".to_string()
                },
                at: row.at,
            });
        }
    }

    let mut dedup_warnings = Vec::new();
    let mut seen_w = HashSet::new();
    for w in warnings {
        if seen_w.insert(w.clone()) {
            dedup_warnings.push(w);
        }
    }
    SavedStoryEvidenceResult {
        stories,
        warnings: dedup_warnings,
    }
}
