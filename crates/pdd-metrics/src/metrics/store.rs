//! Local Autopilot metrics state directory persistence, recording toggles,
//! and multi-repo run/flake/incident harvesting (`src/autopilot-metrics.mjs`).

use crate::core::tz::{now_utc_ms, parse_timestamp_ms, utc_ms_to_iso};
use crate::incidents::investigator::collect_core_local_incidents;
use crate::incidents::regressions::{parse_flake_ledger, FlakeEntry};
use crate::metrics::model::{
    apply_metrics_toggle, is_metrics_enabled, normalize_metrics_config, normalize_skill,
    validate_repo_name, MetricsConfig,
};
use pdd_infra::fs_safe::open_options_mode;
use pdd_infra::fs_safe::{assert_safe_private_dir, write_atomic_private};
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::UNIX_EPOCH;

const NON_EXECUTED_GATE_STATES: &[&str] = &[
    "not-run",
    "not_run",
    "na",
    "n/a",
    "skipped",
    "pending",
    "running",
    "none",
    "proved_spec_model",
];

pub fn autopilot_state_root(state_dir: Option<&Path>, env: &BTreeMap<String, String>) -> PathBuf {
    if let Some(d) = state_dir {
        return d.join("autopilot");
    }
    if let Some(s) = env
        .get("PDD_STATE_DIR")
        .map(|v| v.trim())
        .filter(|v| !v.is_empty())
    {
        return PathBuf::from(s).join("autopilot");
    }
    let home = env
        .get("HOME")
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("/tmp"));
    home.join(".local/state/pdd/autopilot")
}

pub fn read_metrics_config(
    state_dir: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> MetricsConfig {
    let path = autopilot_state_root(state_dir, env).join("metrics-config.json");
    let raw = fs::read_to_string(&path)
        .ok()
        .and_then(|s| serde_json::from_str::<Value>(&s).ok());
    normalize_metrics_config(raw.as_ref())
}

pub fn set_autopilot_metrics_recording(
    action: &str,
    repo: Option<&str>,
    state_dir: Option<&Path>,
    env: &BTreeMap<String, String>,
    now_ms: i64,
) -> Result<MetricsConfig, String> {
    let root = autopilot_state_root(state_dir, env);
    let current = read_metrics_config(state_dir, env);
    let updated = apply_metrics_toggle(&current, action, repo, now_ms)?;
    let encoded = serde_json::to_string_pretty(&updated)
        .map_err(|e| format!("serialize metrics config: {e}"))?;
    write_atomic_private(
        &root.join("metrics-config.json"),
        format!("{encoded}\n").as_bytes(),
        0o700,
        0o600,
    )?;
    Ok(updated)
}

fn positive_u64(v: Option<&Value>) -> Option<u64> {
    v.and_then(Value::as_u64).filter(|&n| n > 0)
}

fn parse_ts_val(v: Option<&Value>) -> Option<i64> {
    let val = v?;
    val.as_i64()
        .or_else(|| val.as_str().and_then(parse_timestamp_ms))
}

pub fn record_autopilot_metric(
    entry: &Value,
    state_dir: Option<&Path>,
    env: &BTreeMap<String, String>,
    now_ms: i64,
) -> (bool, bool, Option<Value>) {
    let Some(repo_raw) = entry.get("repo").and_then(Value::as_str) else {
        return (false, true, None);
    };
    let Ok(repo) = validate_repo_name(repo_raw) else {
        return (false, true, None);
    };
    let cfg = read_metrics_config(state_dir, env);
    if !is_metrics_enabled(&cfg, Some(&repo)) {
        return (false, false, None);
    }
    let Some(issue) = positive_u64(entry.get("issue")) else {
        return (false, true, None);
    };
    let at_iso = parse_ts_val(entry.get("at"))
        .map(utc_ms_to_iso)
        .unwrap_or_else(|| utc_ms_to_iso(now_ms));
    let started_iso = parse_ts_val(entry.get("startedAt"))
        .map(utc_ms_to_iso)
        .unwrap_or_else(|| at_iso.clone());
    let id = entry
        .get("id")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
        .unwrap_or_else(|| format!("{}#{issue}@{started_iso}", repo.to_ascii_lowercase()));
    let skill = normalize_skill(
        entry.get("skill").and_then(Value::as_str),
        entry.get("pathsOnlyD").and_then(Value::as_bool) == Some(true),
        entry.get("promptChanged").and_then(Value::as_bool),
        entry.get("title").and_then(Value::as_str),
    );
    let mut record = json!({
        "id": id,
        "repo": repo,
        "issue": issue,
        "skill": skill,
        "startedAt": started_iso,
        "at": at_iso,
        "status": entry.get("status").or_else(|| entry.get("outcome")).and_then(Value::as_str).unwrap_or("ended"),
        "pr": positive_u64(entry.get("pr")),
        "gates": entry.get("gates").filter(|v| v.is_object()).cloned().unwrap_or_else(|| json!({})),
        "reopened": entry.get("reopened").and_then(Value::as_bool) == Some(true),
        "reverted": entry.get("reverted").and_then(Value::as_bool) == Some(true),
        "durationMinutes": entry.get("durationMinutes").and_then(Value::as_f64).filter(|v| v.is_finite() && *v > 0.0).map(|v| (v * 100.0).round() / 100.0),
    });
    if let Some(merged_iso) = parse_ts_val(entry.get("mergedAt")).map(utc_ms_to_iso) {
        record["mergedAt"] = json!(merged_iso);
    }
    if let Some(arr) = entry.get("issues").and_then(Value::as_array) {
        let nums: Vec<u64> = arr.iter().filter_map(|v| positive_u64(Some(v))).collect();
        if !nums.is_empty() {
            record["issues"] = json!(nums);
        }
    }
    if let Some(gc) = entry.get("gateCounts").filter(|v| v.is_object()) {
        record["gateCounts"] = gc.clone();
    }
    if let Some(arr) = entry.get("regressionIssues").and_then(Value::as_array) {
        let nums: Vec<u64> = arr
            .iter()
            .filter_map(|v| positive_u64(Some(v)))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        if !nums.is_empty() {
            record["regressionIssues"] = json!(nums);
        }
    }
    if let Some(pc) = entry.get("promptChanged").and_then(Value::as_bool) {
        record["promptChanged"] = json!(pc);
    }
    if let Some(pod) = entry.get("pathsOnlyD").and_then(Value::as_bool) {
        record["pathsOnlyD"] = json!(pod);
    }
    if let Some(t) = entry
        .get("title")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        record["title"] = json!(t.chars().take(200).collect::<String>());
    }

    let metrics_dir = autopilot_state_root(state_dir, env).join("metrics");
    if assert_safe_private_dir(&metrics_dir, false, None, "metrics dir").is_err() {
        return (false, true, None);
    }
    let runs_path = metrics_dir.join("runs.jsonl");
    let mut opts = OpenOptions::new();
    opts.create(true).append(true);
    open_options_mode(&mut opts, 0o600);
    if let Ok(mut f) = opts.open(&runs_path) {
        if writeln!(f, "{record}").is_ok() {
            return (true, true, Some(record));
        }
    }
    (false, true, None)
}

#[derive(Default)]
struct RegressedIndex {
    reopened: BTreeSet<String>,
    reverted: BTreeSet<String>,
    regression_issues: BTreeMap<String, BTreeSet<u64>>,
}

fn add_issue_and_pr_keys(target: &mut BTreeSet<String>, item: &Value) {
    if let Some(i) = positive_u64(item.get("issue")) {
        target.insert(format!("issue:{i}"));
    }
    if let Some(arr) = item.get("issues").and_then(Value::as_array) {
        for v in arr {
            if let Some(i) = positive_u64(Some(v)) {
                target.insert(format!("issue:{i}"));
            }
        }
    }
    if let Some(p) = positive_u64(item.get("pr")) {
        target.insert(format!("pr:{p}"));
    }
}

fn read_regressed_issues(core_dir: &Path) -> RegressedIndex {
    let mut idx = RegressedIndex::default();
    let Ok(raw) = fs::read_to_string(core_dir.join("post-merge.json")) else {
        return idx;
    };
    let Ok(doc) = serde_json::from_str::<Value>(&raw) else {
        return idx;
    };
    let Some(obj) = doc.as_object() else {
        return idx;
    };
    let entries: Vec<&Value> = if let Some(arr) = obj.get("items").and_then(Value::as_array) {
        arr.iter().collect()
    } else if let Some(arr) = obj.get("merges").and_then(Value::as_array) {
        arr.iter().collect()
    } else if let Some(map) = obj.get("merges").and_then(Value::as_object) {
        map.values().collect()
    } else {
        obj.values().collect()
    };
    for item in entries {
        if !item.is_object() {
            continue;
        }
        if item.get("reopened").and_then(Value::as_bool) == Some(true) {
            add_issue_and_pr_keys(&mut idx.reopened, item);
        }
        if item.get("reverted").and_then(Value::as_bool) == Some(true) {
            add_issue_and_pr_keys(&mut idx.reverted, item);
        }
        if let Some(arr) = item.get("regressionIssues").and_then(Value::as_array) {
            let nums: Vec<u64> = arr.iter().filter_map(|v| positive_u64(Some(v))).collect();
            if !nums.is_empty() {
                if let Some(i) = positive_u64(item.get("issue")) {
                    idx.regression_issues
                        .entry(format!("issue:{i}"))
                        .or_default()
                        .extend(&nums);
                }
                if let Some(iarr) = item.get("issues").and_then(Value::as_array) {
                    for v in iarr {
                        if let Some(i) = positive_u64(Some(v)) {
                            idx.regression_issues
                                .entry(format!("issue:{i}"))
                                .or_default()
                                .extend(&nums);
                        }
                    }
                }
                if let Some(p) = positive_u64(item.get("pr")) {
                    idx.regression_issues
                        .entry(format!("pr:{p}"))
                        .or_default()
                        .extend(&nums);
                }
            }
        }
    }
    idx
}

struct EvidenceFile {
    path: PathBuf,
    head: String,
    mtime_ms: u128,
}

fn index_latest_evidence_by_issue(logs_dir: &Path) -> BTreeMap<u64, Vec<EvidenceFile>> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"(?i)^(\d+)-evidence-([0-9a-f]+)\.json$").expect("re"));
    let mut by_issue: BTreeMap<u64, Vec<EvidenceFile>> = BTreeMap::new();
    let Ok(entries) = fs::read_dir(logs_dir) else {
        return by_issue;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let Some(cap) = re.captures(&name) else {
            continue;
        };
        let Ok(issue) = cap[1].parse::<u64>() else {
            continue;
        };
        let path = entry.path();
        let Ok(meta) = fs::metadata(&path) else {
            continue;
        };
        let mtime_ms = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_millis())
            .unwrap_or(0);
        by_issue.entry(issue).or_default().push(EvidenceFile {
            path,
            head: cap[2].to_ascii_lowercase(),
            mtime_ms,
        });
    }
    for list in by_issue.values_mut() {
        list.sort_by_key(|e| e.mtime_ms);
    }
    by_issue
}

fn extract_pair_count(val: Option<&Value>) -> Option<Value> {
    let obj = val?.as_object()?;
    let raw_state = obj
        .get("state")
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    if !raw_state.is_empty() && NON_EXECUTED_GATE_STATES.contains(&raw_state.as_str()) {
        return None;
    }
    let passed = obj
        .get("passed")
        .or_else(|| obj.get("pass"))
        .and_then(Value::as_u64)?;
    let total = obj
        .get("total")
        .or_else(|| obj.get("tests"))
        .or_else(|| obj.get("applicable"))
        .or_else(|| obj.get("count"))
        .and_then(Value::as_u64)?;
    if total > 0 && passed <= total {
        Some(json!({ "passed": passed, "total": total }))
    } else {
        None
    }
}

fn derive_gates(
    evidence: Option<&Value>,
    ev_doc: Option<&Value>,
    outcome: &str,
    text: &str,
) -> (Value, Option<Value>) {
    static SUITE_FAIL_RE: OnceLock<Regex> = OnceLock::new();
    static CI_FAIL_RE: OnceLock<Regex> = OnceLock::new();
    static REV_FAIL_RE: OnceLock<Regex> = OnceLock::new();
    static E2E_FAIL_RE: OnceLock<Regex> = OnceLock::new();
    static RT_FAIL_RE: OnceLock<Regex> = OnceLock::new();

    let ev = evidence.filter(|v| v.is_object()).or_else(|| {
        ev_doc
            .and_then(|d| d.get("evidence"))
            .filter(|v| v.is_object())
    });
    let mut runtime = ev
        .and_then(|e| e.get("runtime"))
        .and_then(|r| r.get("state"))
        .and_then(Value::as_str)
        .map(String::from);
    let mut runtime_cnt = extract_pair_count(ev.and_then(|e| e.get("runtime")));

    if let Some(lines) = ev_doc
        .and_then(|d| d.get("runtime"))
        .and_then(|r| r.get("lines"))
        .and_then(Value::as_array)
    {
        if !lines.is_empty() {
            let executed: Vec<String> = lines
                .iter()
                .filter_map(|l| l.get("verdict").and_then(Value::as_str))
                .map(|s| s.trim().to_ascii_lowercase())
                .filter(|v| matches!(v.as_str(), "pass" | "fail" | "other"))
                .collect();
            if runtime.is_none() {
                runtime = Some(if executed.is_empty() {
                    "not-run".to_string()
                } else if executed.iter().any(|v| v == "other" || v == "fail") {
                    "fail".to_string()
                } else {
                    "pass".to_string()
                });
            }
            if runtime_cnt.is_none() && !executed.is_empty() {
                let passed = executed.iter().filter(|v| v.as_str() == "pass").count();
                runtime_cnt = Some(json!({ "passed": passed, "total": executed.len() }));
            }
        }
    }

    let vectors = ev
        .and_then(|e| e.get("vectors"))
        .and_then(|v| v.get("state"))
        .or_else(|| ev_doc.and_then(|d| d.pointer("/vectors/kinds/vectors/state")))
        .and_then(Value::as_str)
        .map(String::from);
    let formal_kind = ev_doc.and_then(|d| d.pointer("/vectors/kinds/formal"));
    let formal_spec_only = ev
        .and_then(|e| e.pointer("/formal/state"))
        .and_then(Value::as_str)
        .is_some_and(|s| s.trim().eq_ignore_ascii_case("proved_spec_model"))
        || formal_kind
            .and_then(|f| f.get("tier"))
            .and_then(Value::as_str)
            .is_some_and(|s| s.trim().eq_ignore_ascii_case("proved_spec_model"));
    let formal = if formal_spec_only {
        Some("proved_spec_model".to_string())
    } else {
        ev.and_then(|e| e.pointer("/formal/state"))
            .and_then(Value::as_str)
            .or_else(|| {
                let tier = formal_kind
                    .and_then(|f| f.get("tier"))
                    .and_then(Value::as_str);
                match tier {
                    Some(t) if t != "failed" => Some(t),
                    _ => formal_kind
                        .and_then(|f| f.get("state"))
                        .and_then(Value::as_str),
                }
            })
            .map(String::from)
    };
    let vectors_cnt = extract_pair_count(ev.and_then(|e| e.get("vectors")))
        .or_else(|| extract_pair_count(ev_doc.and_then(|d| d.pointer("/vectors/kinds/vectors"))));
    let formal_cnt = if formal_spec_only {
        None
    } else {
        extract_pair_count(ev.and_then(|e| e.get("formal")))
            .or_else(|| extract_pair_count(formal_kind))
    };

    let mut suite = ev_doc
        .and_then(|d| d.pointer("/suite/state"))
        .and_then(Value::as_str)
        .map(String::from);
    let mut review = ev_doc
        .and_then(|d| {
            d.pointer("/review/state")
                .or_else(|| d.pointer("/review/verdict"))
        })
        .and_then(Value::as_str)
        .map(String::from);
    let mut ci = ev_doc
        .and_then(|d| d.pointer("/ci/state"))
        .and_then(Value::as_str)
        .map(String::from);
    let mut e2e = ev_doc
        .and_then(|d| d.pointer("/e2e/state"))
        .or_else(|| ev.and_then(|e| e.pointer("/e2e/state")))
        .and_then(Value::as_str)
        .map(String::from);

    if matches!(outcome, "merged" | "would-merge") {
        if suite.is_none() {
            suite = Some("pass".to_string());
        }
        if review.is_none() {
            review = Some("pass".to_string());
        }
        if ci.is_none() {
            ci = Some("pass".to_string());
        }
    } else if matches!(outcome, "ended" | "failed") {
        if suite.is_none()
            && SUITE_FAIL_RE
                .get_or_init(|| Regex::new(r"(?i)full test suite|suite runner failed").expect("re"))
                .is_match(text)
        {
            suite = Some("fail".to_string());
        }
        if ci.is_none()
            && CI_FAIL_RE
                .get_or_init(|| {
                    Regex::new(r"(?i)\bCI check\b.*failed|\bchecks-stuck\b").expect("re")
                })
                .is_match(text)
        {
            ci = Some("fail".to_string());
        }
        if review.is_none()
            && REV_FAIL_RE
                .get_or_init(|| {
                    Regex::new(r"(?i)\bReview FAIL\b|fresh reviewer ended").expect("re")
                })
                .is_match(text)
        {
            review = Some("fail".to_string());
        }
        if e2e.is_none()
            && E2E_FAIL_RE
                .get_or_init(|| Regex::new(r"(?i)\be2e\b.*fail").expect("re"))
                .is_match(text)
        {
            e2e = Some("fail".to_string());
        }
        if (runtime.is_none() || runtime.as_deref() == Some("not-run"))
            && RT_FAIL_RE
                .get_or_init(|| {
                    Regex::new(
                        r"(?i)Runtime coverage went down|saved pdd test check.*failed|Runtime:\s*FAIL",
                    )
                    .expect("re")
                })
                .is_match(text)
        {
            runtime = Some("fail".to_string());
        }
    }

    let mut gates = json!({
        "runtime": runtime,
        "vectors": vectors,
        "formal": formal,
        "suite": suite,
        "review": review,
        "ci": ci,
    });
    if let Some(e) = e2e {
        gates["e2e"] = json!(e);
    }
    let mut gc_map = serde_json::Map::new();
    if let Some(rc) = runtime_cnt {
        gc_map.insert("runtime".to_string(), rc);
    }
    if let Some(vc) = vectors_cnt {
        gc_map.insert("vectors".to_string(), vc);
    }
    if let Some(fc) = formal_cnt {
        gc_map.insert("formal".to_string(), fc);
    }
    let gate_counts = (!gc_map.is_empty()).then_some(Value::Object(gc_map));
    (gates, gate_counts)
}

fn outcome_rank(status: &str) -> u8 {
    match status.trim().to_ascii_lowercase().as_str() {
        "merged" => 5,
        "would-merge" => 4,
        "running" => 3,
        "needs-person" => 2,
        _ => 1,
    }
}

fn is_informative_gate(v: Option<&Value>) -> bool {
    let s = v
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    !s.is_empty() && s != "na" && s != "not-run"
}

fn merge_run_fields(primary: &Value, secondary: &Value) -> Value {
    let mut out = secondary.clone();
    if let (Some(out_obj), Some(p_obj)) = (out.as_object_mut(), primary.as_object()) {
        for (k, v) in p_obj {
            out_obj.insert(k.clone(), v.clone());
        }
    }

    let mut merged_issues = Vec::new();
    let mut seen_i = BTreeSet::new();
    for src in [primary, secondary] {
        if let Some(arr) = src.get("issues").and_then(Value::as_array) {
            for v in arr {
                if let Some(n) = positive_u64(Some(v)) {
                    if seen_i.insert(n) {
                        merged_issues.push(n);
                    }
                }
            }
        }
        if let Some(n) = positive_u64(src.get("issue")) {
            if seen_i.insert(n) {
                merged_issues.push(n);
            }
        }
    }
    if merged_issues.len() > 1 {
        out["issues"] = json!(merged_issues);
    }

    let p_gates = primary.get("gates").and_then(Value::as_object);
    let s_gates = secondary.get("gates").and_then(Value::as_object);
    let mut keys = BTreeSet::new();
    if let Some(m) = s_gates {
        keys.extend(m.keys().cloned());
    }
    if let Some(m) = p_gates {
        keys.extend(m.keys().cloned());
    }
    let mut merged_gates = serde_json::Map::new();
    for k in keys {
        let pv = p_gates.and_then(|m| m.get(&k));
        let sv = s_gates.and_then(|m| m.get(&k));
        if is_informative_gate(pv) {
            if let Some(v) = pv {
                merged_gates.insert(k, v.clone());
            }
        } else if is_informative_gate(sv) {
            if let Some(v) = sv {
                merged_gates.insert(k, v.clone());
            }
        } else if let Some(v) = pv.or(sv) {
            merged_gates.insert(k, v.clone());
        }
    }
    out["gates"] = Value::Object(merged_gates);

    let mut reg_set = BTreeSet::new();
    for src in [primary, secondary] {
        if let Some(arr) = src.get("regressionIssues").and_then(Value::as_array) {
            for v in arr {
                if let Some(n) = positive_u64(Some(v)) {
                    reg_set.insert(n);
                }
            }
        }
    }
    if !reg_set.is_empty() {
        out["regressionIssues"] = json!(reg_set.into_iter().collect::<Vec<_>>());
    }
    if let Some(pc) = match (
        primary.get("promptChanged").and_then(Value::as_bool),
        secondary.get("promptChanged").and_then(Value::as_bool),
    ) {
        (Some(true), _) | (_, Some(true)) => Some(true),
        (Some(v), _) | (_, Some(v)) => Some(v),
        _ => None,
    } {
        out["promptChanged"] = json!(pc);
    }
    let p_sk = primary.get("skill").and_then(Value::as_str);
    let s_sk = secondary.get("skill").and_then(Value::as_str);
    if let Some(sk) = match (p_sk, s_sk) {
        (Some(p), _) if p != "feature" => Some(p),
        (_, Some(s)) if s != "feature" => Some(s),
        (Some(p), _) => Some(p),
        (_, Some(s)) => Some(s),
        _ => None,
    } {
        out["skill"] = json!(sk);
    }
    out["reopened"] = json!(
        primary.get("reopened").and_then(Value::as_bool) == Some(true)
            || secondary.get("reopened").and_then(Value::as_bool) == Some(true)
    );
    out["reverted"] = json!(
        primary.get("reverted").and_then(Value::as_bool) == Some(true)
            || secondary.get("reverted").and_then(Value::as_bool) == Some(true)
    );
    if primary.get("mergedAt").is_none_or(Value::is_null) {
        if let Some(ma) = secondary.get("mergedAt").filter(|v| !v.is_null()) {
            out["mergedAt"] = ma.clone();
        }
    }
    if primary.get("durationMinutes").is_none_or(Value::is_null) {
        if let Some(dm) = secondary.get("durationMinutes").filter(|v| !v.is_null()) {
            out["durationMinutes"] = dm.clone();
        }
    }
    out
}

fn read_core_runs(repo: &str, core_dir: &Path, now_ms: i64) -> Vec<Value> {
    static SHA_RE: OnceLock<Regex> = OnceLock::new();
    let sha_re = SHA_RE.get_or_init(|| Regex::new(r"(?i)\b([0-9a-f]{7,40})\b").expect("re"));
    let mut runs = Vec::new();
    let ev_index = index_latest_evidence_by_issue(&core_dir.join("logs"));
    let regressed = read_regressed_issues(core_dir);

    let pick_ev = |issue: u64, text: &str| -> Option<Value> {
        let cands = ev_index.get(&issue)?;
        if cands.is_empty() {
            return None;
        }
        if let Some(cap) = sha_re.captures(text) {
            let prefix = cap[1].to_ascii_lowercase();
            if let Some(hit) = cands.iter().rev().find(|c| c.head.starts_with(&prefix)) {
                return fs::read_to_string(&hit.path)
                    .ok()
                    .and_then(|s| serde_json::from_str(&s).ok());
            }
        }
        cands
            .last()
            .and_then(|c| fs::read_to_string(&c.path).ok())
            .and_then(|s| serde_json::from_str(&s).ok())
    };

    if let Ok(raw_hist) = fs::read_to_string(core_dir.join("history.jsonl")) {
        for line in raw_hist.lines() {
            let Ok(row) = serde_json::from_str::<Value>(line.trim()) else {
                continue;
            };
            let outcome = row.get("outcome").and_then(Value::as_str).unwrap_or("");
            if !matches!(
                outcome,
                "merged"
                    | "would-merge"
                    | "ended"
                    | "needs-person"
                    | "released"
                    | "abandoned"
                    | "stopped"
            ) {
                continue;
            }
            let Some(issue) = positive_u64(row.get("issue")) else {
                continue;
            };
            let Some(at_ms) = parse_ts_val(row.get("at")) else {
                continue;
            };
            let text = row.get("text").and_then(Value::as_str).unwrap_or("");
            let ev_doc = pick_ev(issue, text);
            let (gates, gate_counts) =
                derive_gates(row.get("evidence"), ev_doc.as_ref(), outcome, text);
            let wall_min = row
                .pointer("/telemetry/phases/wallClockMinutes")
                .or_else(|| row.pointer("/telemetry/phases/totalDurationMinutes"))
                .and_then(Value::as_f64)
                .filter(|v| v.is_finite() && *v > 0.0);
            let started_ms = wall_min
                .map(|m| at_ms - (m * 60_000.0).round() as i64)
                .unwrap_or(at_ms);
            let pr = positive_u64(row.get("pr"));
            let reopened = row.get("reopened").and_then(Value::as_bool) == Some(true)
                || regressed.reopened.contains(&format!("issue:{issue}"))
                || pr.is_some_and(|p| regressed.reopened.contains(&format!("pr:{p}")));
            let reverted = row.get("reverted").and_then(Value::as_bool) == Some(true)
                || regressed.reverted.contains(&format!("issue:{issue}"))
                || pr.is_some_and(|p| regressed.reverted.contains(&format!("pr:{p}")));
            let mut reg_set = BTreeSet::new();
            if let Some(arr) = row.get("regressionIssues").and_then(Value::as_array) {
                for v in arr {
                    if let Some(n) = positive_u64(Some(v)) {
                        reg_set.insert(n);
                    }
                }
            }
            if let Some(set) = regressed.regression_issues.get(&format!("issue:{issue}")) {
                reg_set.extend(set);
            }
            if let Some(p) = pr {
                if let Some(set) = regressed.regression_issues.get(&format!("pr:{p}")) {
                    reg_set.extend(set);
                }
            }
            let has_prompt_check = ["runtime", "vectors", "formal"].iter().any(|k| {
                matches!(
                    gates
                        .get(*k)
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .trim()
                        .to_ascii_lowercase()
                        .as_str(),
                    "pass" | "fail" | "proved" | "bounded" | "proved_solver_code" | "failed"
                )
            });
            let prompt_changed = row
                .get("promptChanged")
                .and_then(Value::as_bool)
                .or_else(|| {
                    ev_doc
                        .as_ref()
                        .and_then(|d| d.get("promptChanged"))
                        .and_then(Value::as_bool)
                })
                .or_else(|| has_prompt_check.then_some(true));
            let paths_only_d = row.get("pathsOnlyD").and_then(Value::as_bool) == Some(true)
                || row
                    .pointer("/paths/letters")
                    .and_then(Value::as_array)
                    .is_some_and(|a| !a.is_empty() && a.iter().all(|v| v.as_str() == Some("d")));
            let skill = normalize_skill(
                row.get("skill").and_then(Value::as_str),
                paths_only_d,
                prompt_changed,
                row.get("title").and_then(Value::as_str),
            );
            let mut item = json!({
                "id": format!("{}#{issue}@{at_ms}", repo.to_ascii_lowercase()),
                "repo": repo,
                "issue": issue,
                "skill": skill,
                "startedAt": utc_ms_to_iso(started_ms),
                "at": utc_ms_to_iso(at_ms),
                "status": outcome,
                "pr": pr,
                "gates": gates,
                "reopened": reopened,
                "reverted": reverted,
                "durationMinutes": wall_min,
            });
            if let Some(arr) = row
                .get("issues")
                .and_then(Value::as_array)
                .filter(|a| !a.is_empty())
            {
                item["issues"] = json!(arr);
            }
            if let Some(gc) = gate_counts {
                item["gateCounts"] = gc;
            }
            if let Some(pc) = prompt_changed {
                item["promptChanged"] = json!(pc);
            }
            if !reg_set.is_empty() {
                item["regressionIssues"] = json!(reg_set.into_iter().collect::<Vec<_>>());
            }
            runs.push(item);
        }
    }

    if let Ok(job_entries) = fs::read_dir(core_dir.join("jobs")) {
        for entry in job_entries.flatten() {
            let p = entry.path();
            if p.extension().and_then(|s| s.to_str()) != Some("json") {
                continue;
            }
            let Ok(raw) = fs::read_to_string(&p) else {
                continue;
            };
            let Ok(job) = serde_json::from_str::<Value>(&raw) else {
                continue;
            };
            let Some(issue) = positive_u64(job.get("issue")) else {
                continue;
            };
            let started_ms = parse_ts_val(job.get("started")).unwrap_or(now_ms);
            let updated_ms = parse_ts_val(job.pointer("/progress/at"))
                .or_else(|| parse_ts_val(job.get("prAt")))
                .unwrap_or(started_ms);
            let head = job.get("head").and_then(Value::as_str).unwrap_or("");
            let ev_doc = pick_ev(issue, head);
            let last_err = job.get("lastError").and_then(Value::as_str).unwrap_or("");
            let (gates, gate_counts) =
                derive_gates(job.get("evidence"), ev_doc.as_ref(), "running", last_err);
            let paths_only_d = job
                .pointer("/paths/letters")
                .and_then(Value::as_array)
                .is_some_and(|a| !a.is_empty() && a.iter().all(|v| v.as_str() == Some("d")));
            let prompt_changed = job
                .get("promptChanged")
                .and_then(Value::as_bool)
                .or_else(|| {
                    ev_doc
                        .as_ref()
                        .and_then(|d| d.get("promptChanged"))
                        .and_then(Value::as_bool)
                });
            let skill = normalize_skill(
                job.get("skill").and_then(Value::as_str),
                paths_only_d,
                prompt_changed,
                job.get("title").and_then(Value::as_str),
            );
            let mut item = json!({
                "id": format!("{}#{issue}@running", repo.to_ascii_lowercase()),
                "repo": repo,
                "issue": issue,
                "skill": skill,
                "startedAt": utc_ms_to_iso(started_ms),
                "at": utc_ms_to_iso(updated_ms),
                "status": "running",
                "pr": positive_u64(job.get("pr")),
                "gates": gates,
                "reopened": false,
                "reverted": false,
                "durationMinutes": Value::Null,
            });
            if let Some(arr) = job
                .get("issues")
                .and_then(Value::as_array)
                .filter(|a| !a.is_empty())
            {
                item["issues"] = json!(arr);
            }
            if let Some(gc) = gate_counts {
                item["gateCounts"] = gc;
            }
            if let Some(pc) = prompt_changed {
                item["promptChanged"] = json!(pc);
            }
            runs.push(item);
        }
    }

    runs
}

#[derive(Debug, Clone)]
pub struct AutopilotMetricsState {
    pub root: PathBuf,
    pub config: MetricsConfig,
    pub repos: Vec<String>,
    pub runs: Vec<Value>,
    pub core_dirs: BTreeMap<String, PathBuf>,
    pub flake_entries: Vec<FlakeEntry>,
    pub local_incidents: Vec<Value>,
}

/// Harvest all saved metrics runs, per-repo `<stem>-core/history.jsonl` rows,
/// flake ledger entries, and local incidents from the Autopilot state directory.
pub fn read_autopilot_metrics_state(
    state_dir: Option<&Path>,
    env: &BTreeMap<String, String>,
    since_ms: Option<i64>,
) -> AutopilotMetricsState {
    let now_ms = now_utc_ms();
    let root = autopilot_state_root(state_dir, env);
    let config = read_metrics_config(state_dir, env);
    let mut active_repos: BTreeMap<String, String> = BTreeMap::new();
    let mut by_run_key: BTreeMap<String, Value> = BTreeMap::new();
    let mut core_dirs: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut flake_entries: Vec<FlakeEntry> = Vec::new();
    let mut local_incidents: Vec<Value> = Vec::new();

    let remember_repo = |raw: &str, preferred: bool, map: &mut BTreeMap<String, String>| {
        if let Ok(valid) = validate_repo_name(raw) {
            let low = valid.to_ascii_lowercase();
            if preferred || !map.contains_key(&low) {
                map.insert(low, valid);
            }
        }
    };

    let add_run = |run: Value, prefer_recorded: bool, map: &mut BTreeMap<String, Value>| {
        let Some(repo) = run.get("repo").and_then(Value::as_str) else {
            return;
        };
        let Some(issue) = positive_u64(run.get("issue")) else {
            return;
        };
        let status = run
            .get("status")
            .or_else(|| run.get("outcome"))
            .and_then(Value::as_str)
            .unwrap_or("ended");
        let suffix = if status == "running" {
            "running".to_string()
        } else if let Some(p) = positive_u64(run.get("pr")) {
            p.to_string()
        } else {
            run.get("at")
                .map(|v| match v {
                    Value::String(s) => s.clone(),
                    other => other.to_string(),
                })
                .unwrap_or_default()
        };
        let key = format!("{}#{issue}@{suffix}", repo.to_ascii_lowercase());
        if let Some(existing) = map.get(&key) {
            let new_rank = outcome_rank(status);
            let prev_status = existing
                .get("status")
                .or_else(|| existing.get("outcome"))
                .and_then(Value::as_str)
                .unwrap_or("ended");
            let prev_rank = outcome_rank(prev_status);
            let new_at = parse_ts_val(run.get("at")).unwrap_or(0);
            let prev_at = parse_ts_val(existing.get("at")).unwrap_or(0);
            let new_wins = new_rank > prev_rank
                || (new_rank == prev_rank && new_at > prev_at)
                || (new_rank == prev_rank && new_at == prev_at && prefer_recorded);
            let merged = if new_wins {
                merge_run_fields(&run, existing)
            } else {
                merge_run_fields(existing, &run)
            };
            map.insert(key, merged);
        } else {
            map.insert(key, run);
        }
    };

    // 1. Per-checkout `<id>.json` + `<id>-core/` directories (sorted deterministically)
    if let Ok(entries) = fs::read_dir(&root) {
        let mut names: Vec<(String, PathBuf)> = entries
            .flatten()
            .map(|e| (e.file_name().to_string_lossy().into_owned(), e.path()))
            .collect();
        names.sort_by(|a, b| a.0.cmp(&b.0));

        for (name, path) in names {
            if !name.ends_with(".json")
                || matches!(
                    name.as_str(),
                    "autopilot-update.json" | "metrics-config.json"
                )
            {
                continue;
            }
            let stem = &name[..name.len() - 5];
            let Ok(raw_cfg) = fs::read_to_string(&path) else {
                continue;
            };
            let Ok(cfg_val) = serde_json::from_str::<Value>(&raw_cfg) else {
                continue;
            };
            let Some(repo_raw) = cfg_val.get("repo").and_then(Value::as_str) else {
                continue;
            };
            let Ok(repo) = validate_repo_name(repo_raw) else {
                continue;
            };
            let cfg_enabled = cfg_val.get("enabled").and_then(Value::as_bool) == Some(true);
            let core_dir = root.join(format!("{stem}-core"));
            let mut core_runs = Vec::new();
            let mut core_flakes = Vec::new();
            let mut core_incidents = Vec::new();
            if core_dir.is_dir() {
                core_runs = read_core_runs(&repo, &core_dir, now_ms);
                if let Ok(raw_fl) = fs::read_to_string(core_dir.join("flakes.jsonl")) {
                    for mut fe in parse_flake_ledger(&raw_fl) {
                        if fe.repo.is_none() {
                            fe.repo = Some(repo.clone());
                        }
                        core_flakes.push(fe);
                    }
                }
                core_incidents = collect_core_local_incidents(&core_dir, Some(&repo), since_ms);
            }
            if cfg_enabled
                || !core_runs.is_empty()
                || !core_flakes.is_empty()
                || !core_incidents.is_empty()
            {
                remember_repo(&repo, cfg_enabled, &mut active_repos);
                if core_dir.is_dir() {
                    let low = repo.to_ascii_lowercase();
                    if cfg_enabled || !core_dirs.contains_key(&low) {
                        core_dirs.insert(low, core_dir);
                    }
                }
            }
            for r in core_runs {
                add_run(r, false, &mut by_run_key);
            }
            flake_entries.extend(core_flakes);
            local_incidents.extend(core_incidents);
        }
    }

    // 2. Direct metrics/runs.jsonl (takes precedence on equal rank + timestamp)
    if let Ok(raw) = fs::read_to_string(root.join("metrics/runs.jsonl")) {
        for line in raw.lines() {
            if let Ok(v) = serde_json::from_str::<Value>(line.trim()) {
                if let Some(r) = v.get("repo").and_then(Value::as_str) {
                    remember_repo(r, false, &mut active_repos);
                    add_run(v, true, &mut by_run_key);
                }
            }
        }
    }

    AutopilotMetricsState {
        root,
        config,
        repos: active_repos.into_values().collect(),
        runs: by_run_key.into_values().collect(),
        core_dirs,
        flake_entries,
        local_incidents,
    }
}
