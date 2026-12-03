//! Workpad formatting, append-only JSONL ledger, runner state persistence,
//! handled-issue detection, and BACKLOG-PLANNER output validation matching
//! `src/autopilot/cli-and-ledger.mjs`.

use crate::breaker::{iso_from_ms, now_ms};
use crate::claims::{detect_dependency_cycles, CLAIM_PREFIX};
use crate::redaction::{
    autopilot_state_root, redact_json_line, redact_outbound, FAIL_CLOSED_REDACTED,
};
use chrono::DateTime;
use pdd_infra::fs_safe::{
    assert_safe_private_dir, is_path_at_or_inside, read_json_object_quiet, short_hash,
    write_atomic_private,
};
use pdd_infra::fs_safe::{open_options_mode, open_options_nofollow, set_unix_mode};
use regex::Regex;
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const WORKPAD_HEADER: &str = "## PDD Autopilot Workpad";

const PLANNER_KEYS: &[&str] = &[
    "independent",
    "bundles",
    "dependencies",
    "needs_person",
    "duplicates",
];

const SKIP_WP_STATUS: &[&str] = &[
    "needs-person",
    "duplicate",
    "already-fixed",
    "cross-repo",
    "held-observe",
    "held-protected",
    "held-breaker",
    "review-before-exec-hold",
    "blocked",
    "enqueue-mq",
    "merge-squash",
    "merge-commit",
    "repair-exhausted",
    "failed",
    "land-failed",
];

fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| (c as u32) < 0x20 || (c as u32) == 0x7f)
}

fn resolve_store(
    sub_dir: &str,
    ext: &str,
    state_root: Option<&Path>,
    repo_key: &str,
    env: &BTreeMap<String, String>,
) -> Result<(String, PathBuf, PathBuf), String> {
    if repo_key.trim().is_empty() || has_ctrl(repo_key) {
        return Err("repoKey must be a non-empty control-free string".to_string());
    }
    let norm_repo = repo_key.trim().to_ascii_lowercase();
    let root = state_root
        .map(Path::to_path_buf)
        .unwrap_or_else(|| autopilot_state_root(env));
    let dir = root.join(sub_dir);
    let file = dir.join(format!("{}{ext}", short_hash(&norm_repo)));
    Ok((norm_repo, dir, file))
}

fn assert_writable_store(dir: &Path, file: &Path, label: &str) -> Result<(), String> {
    assert_safe_private_dir(dir, false, None, label)?;
    if !is_path_at_or_inside(file, dir) {
        return Err(format!("{label} path escaped state directory"));
    }
    match fs::symlink_metadata(file) {
        Ok(st) if st.file_type().is_symlink() || !st.is_file() => {
            Err(format!("Refusing non-regular {label} file"))
        }
        Ok(_) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e.to_string()),
    }
}

pub fn format_workpad_comment(state: &Value, extra_secrets: &[String]) -> String {
    let obj = state.as_object();
    let get = |k: &str| obj.and_then(|m| m.get(k));
    let fmt_nums = |v: Option<&Value>| -> String {
        match v {
            Some(Value::Array(arr)) if !arr.is_empty() => arr
                .iter()
                .filter_map(|x| x.as_u64().map(|n| format!("#{n}")))
                .collect::<Vec<_>>()
                .join(", "),
            Some(Value::String(s)) if !s.trim().is_empty() => s.trim().to_string(),
            _ => "none".to_string(),
        }
    };

    let issue_num = get("issue").and_then(Value::as_u64).filter(|&n| n > 0);
    let stage = get("stage").and_then(Value::as_str).unwrap_or("idle");
    let mode = get("mode").and_then(Value::as_str).unwrap_or("observe");
    let status = get("status").and_then(Value::as_str).unwrap_or("active");
    let bundle = match get("bundle")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
    {
        Some(b) => b.trim().to_string(),
        None => match get("bundledChildren").and_then(Value::as_array) {
            Some(arr) if !arr.is_empty() => {
                let p = get("parentIssue")
                    .and_then(Value::as_u64)
                    .or(issue_num)
                    .map(|n| n.to_string())
                    .unwrap_or_else(|| "?".to_string());
                format!("#{p} + {}", fmt_nums(get("bundledChildren")))
            }
            _ => "none".to_string(),
        },
    };
    let blocked_by = fmt_nums(get("blockedBy"));
    let hold = match get("protectedHold") {
        Some(Value::Array(arr)) if !arr.is_empty() => arr
            .iter()
            .filter_map(Value::as_str)
            .collect::<Vec<_>>()
            .join(", "),
        Some(Value::String(s)) if !s.trim().is_empty() => s.trim().to_string(),
        _ => "none".to_string(),
    };
    let pr = get("prUrl")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .map(|s| s.trim().to_string())
        .or_else(|| {
            get("pr")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .map(|s| s.trim().to_string())
        })
        .or_else(|| {
            get("prNumber")
                .and_then(Value::as_u64)
                .filter(|&n| n > 0)
                .map(|n| format!("#{n}"))
        })
        .unwrap_or_else(|| "none".to_string());
    let head = get("headSha")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.chars().take(12).collect::<String>())
        .unwrap_or_else(|| "none".to_string());
    let checks = get("checks").and_then(Value::as_str).unwrap_or("pending");
    let next = get("next").and_then(Value::as_str).unwrap_or("none");
    let updated = get("updatedAt")
        .and_then(Value::as_str)
        .map(str::to_string)
        .unwrap_or_else(|| iso_from_ms(now_ms()));

    let mut lines = vec![
        WORKPAD_HEADER.to_string(),
        String::new(),
        format!(
            "- **Issue:** {}",
            issue_num
                .map(|n| format!("#{n}"))
                .unwrap_or_else(|| "none".to_string())
        ),
        format!("- **Stage:** `{stage}`"),
        format!("- **Mode:** `{mode}`"),
        format!("- **Status:** `{status}`"),
        format!("- **Bundle:** {bundle}"),
        format!("- **Blocked-By:** {blocked_by}"),
        format!("- **Protected-Hold:** {hold}"),
        format!("- **PR:** {pr}"),
        format!("- **HEAD:** `{head}`"),
        format!("- **Checks:** {checks}"),
        format!("- **Next:** {next}"),
        format!("- **Updated:** {updated}"),
    ];

    if let Some(q) = get("question") {
        if let Some(qobj) = q.as_object() {
            if let Some(prompt) = qobj
                .get("prompt")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                lines.push(String::new());
                lines.push("### Question".to_string());
                lines.push(String::new());
                lines.push(prompt.to_string());
                if let Some(opts) = qobj.get("options").and_then(Value::as_array) {
                    for o in opts {
                        if let Some(os) = o.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                            lines.push(format!("- {os}"));
                        }
                    }
                }
                if let Some(rec) = qobj
                    .get("recommended")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    lines.push(String::new());
                    lines.push(format!("Recommended: {rec}"));
                }
            }
        } else if let Some(qs) = q.as_str().map(str::trim).filter(|s| !s.is_empty()) {
            lines.push(String::new());
            lines.push("### Question".to_string());
            lines.push(String::new());
            lines.push(qs.to_string());
        }
    }

    let raw_spec = get("specMarkdown")
        .or_else(|| get("spec_markdown"))
        .and_then(Value::as_str)
        .unwrap_or("");
    if !raw_spec.trim().is_empty() {
        let rs = redact_outbound(raw_spec, extra_secrets);
        let rs = rs.trim();
        if rs == FAIL_CLOSED_REDACTED {
            return format!("{WORKPAD_HEADER}\n\n{FAIL_CLOSED_REDACTED}");
        }
        if !rs.is_empty() {
            lines.push(String::new());
            lines.push("### Refined Spec".to_string());
            lines.push(String::new());
            lines.push(rs.chars().take(12_000).collect());
        }
    }

    let redacted = redact_outbound(&lines.join("\n"), extra_secrets);
    if redacted == FAIL_CLOSED_REDACTED || !redacted.starts_with(WORKPAD_HEADER) {
        return format!("{WORKPAD_HEADER}\n\n{FAIL_CLOSED_REDACTED}");
    }
    let Some(nl) = redacted.find('\n') else {
        return redacted;
    };
    static DUP_HDR_RE: OnceLock<Regex> = OnceLock::new();
    let dup_re = DUP_HDR_RE.get_or_init(|| {
        Regex::new(r"(?mi)^[ \t]*##[ \t]+PDD[ \t]+Autopilot[ \t]+Workpad\b").expect("re")
    });
    let rest = dup_re.replace_all(&redacted[nl + 1..], "### PDD Autopilot Workpad");
    format!("{}\n{rest}", &redacted[..nl])
}

pub fn append_ledger_entry(
    state_root: Option<&Path>,
    repo_key: &str,
    entry: &Map<String, Value>,
    now_override_ms: Option<i64>,
    env: &BTreeMap<String, String>,
    extra_secrets: &[String],
) -> Result<(PathBuf, Value), String> {
    let (norm_repo, dir, file) = resolve_store("ledger", ".jsonl", state_root, repo_key, env)?;
    assert_writable_store(&dir, &file, "Autopilot ledger")?;
    let at = iso_from_ms(now_override_ms.unwrap_or_else(now_ms));
    let mut full = Map::new();
    full.insert("v".to_string(), json!(1));
    full.insert("at".to_string(), Value::String(at));
    full.insert("repo".to_string(), Value::String(norm_repo));
    for (k, v) in entry {
        full.insert(k.clone(), v.clone());
    }
    let line = redact_json_line(&Value::Object(full), extra_secrets);
    let mut aopts = OpenOptions::new();
    aopts.create(true).append(true);
    open_options_mode(&mut aopts, 0o600);
    open_options_nofollow(&mut aopts);
    let mut f = aopts.open(&file).map_err(|e| format!("open ledger: {e}"))?;
    if !f.metadata().map(|m| m.is_file()).unwrap_or(false) {
        return Err("Refusing non-regular ledger file".to_string());
    }
    writeln!(f, "{line}").map_err(|e| format!("write ledger: {e}"))?;
    let _ = set_unix_mode(&file, 0o600);
    let parsed: Value = serde_json::from_str(&line).unwrap_or_else(|_| json!({}));
    Ok((file, parsed))
}

pub fn read_ledger(
    state_root: Option<&Path>,
    repo_key: &str,
    limit: usize,
    env: &BTreeMap<String, String>,
) -> Result<Vec<Value>, String> {
    let (_norm, dir, file) = resolve_store("ledger", ".jsonl", state_root, repo_key, env)?;
    match fs::symlink_metadata(&dir) {
        Ok(st) if st.file_type().is_symlink() || !st.is_dir() => {
            return Err("Refusing non-directory ledger dir".to_string());
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(e.to_string()),
    }
    if !is_path_at_or_inside(&file, &dir) {
        return Err("Ledger path escaped state directory".to_string());
    }
    match fs::symlink_metadata(&file) {
        Ok(st) if st.file_type().is_symlink() || !st.is_file() => {
            return Err("Refusing non-regular ledger file".to_string());
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(e.to_string()),
    }
    let mut ropts = OpenOptions::new();
    ropts.read(true);
    open_options_nofollow(&mut ropts);
    let mut f = ropts.open(&file).map_err(|e| e.to_string())?;
    if !f.metadata().map(|m| m.is_file()).unwrap_or(false) {
        return Err("Refusing non-regular ledger file".to_string());
    }
    let mut raw = String::new();
    f.read_to_string(&mut raw).map_err(|e| e.to_string())?;
    if limit == 0 {
        return Ok(Vec::new());
    }
    let mut rows = Vec::new();
    for l in raw.lines() {
        let t = l.trim();
        if t.is_empty() {
            continue;
        }
        if let Ok(v) = serde_json::from_str::<Value>(t) {
            if v.is_object() {
                rows.push(v);
            }
        }
    }
    if rows.len() > limit {
        let drop_n = rows.len() - limit;
        rows.drain(..drop_n);
    }
    Ok(rows)
}

pub fn save_runner_state(
    state_root: Option<&Path>,
    repo_key: &str,
    data: &Value,
    env: &BTreeMap<String, String>,
) -> Result<PathBuf, String> {
    let (_norm, dir, file) = resolve_store("runner", ".json", state_root, repo_key, env)?;
    assert_writable_store(&dir, &file, "Autopilot runner")?;
    let safe_val: Value =
        serde_json::from_str(&redact_json_line(data, &[])).unwrap_or_else(|_| json!({}));
    let pretty = format!(
        "{}\n",
        serde_json::to_string_pretty(&safe_val).unwrap_or_else(|_| "{}".to_string())
    );
    write_atomic_private(&file, pretty.as_bytes(), 0o700, 0o600)?;
    Ok(file)
}

pub fn read_runner_state(
    state_root: Option<&Path>,
    repo_key: &str,
    env: &BTreeMap<String, String>,
) -> Option<Value> {
    let (_norm, dir, file) = resolve_store("runner", ".json", state_root, repo_key, env).ok()?;
    if fs::symlink_metadata(&dir)
        .map(|s| s.file_type().is_symlink())
        .unwrap_or(true)
    {
        return None;
    }
    if fs::symlink_metadata(&file)
        .map(|s| s.file_type().is_symlink())
        .unwrap_or(true)
    {
        return None;
    }
    read_json_object_quiet(&file).map(Value::Object)
}

pub fn should_skip_handled_issue(trusted_comments: &[Value]) -> bool {
    static STATUS_RE: OnceLock<Regex> = OnceLock::new();
    let status_re =
        STATUS_RE.get_or_init(|| Regex::new(r"(?m)^- \*\*Status:\*\* `([a-z-]+)`$").expect("re"));
    let Some(wp) = trusted_comments.iter().find(|c| {
        c.get("body")
            .and_then(Value::as_str)
            .is_some_and(|b| b.trim_start().starts_with(WORKPAD_HEADER))
    }) else {
        return false;
    };
    let body = wp.get("body").and_then(Value::as_str).unwrap_or("");
    let Some(st) = status_re
        .captures(body)
        .and_then(|c| c.get(1))
        .map(|m| m.as_str())
    else {
        return false;
    };
    if !SKIP_WP_STATUS.contains(&st) {
        return false;
    }
    if st != "needs-person" {
        return true;
    }
    let wp_id = wp.get("id").and_then(Value::as_u64);
    let wp_ts = wp
        .get("updated_at")
        .or_else(|| wp.get("created_at"))
        .and_then(Value::as_str)
        .and_then(|s| DateTime::parse_from_rfc3339(s).ok())
        .map(|d| d.timestamp_millis());
    let has_reply = trusted_comments.iter().any(|c| {
        if std::ptr::eq(c, wp) {
            return false;
        }
        let b = c.get("body").and_then(Value::as_str).unwrap_or("");
        if b.trim_start().starts_with(WORKPAD_HEADER) || b.contains(CLAIM_PREFIX) {
            return false;
        }
        let c_id = c.get("id").and_then(Value::as_u64);
        let c_ts = c
            .get("created_at")
            .or_else(|| c.get("updated_at"))
            .and_then(Value::as_str)
            .and_then(|s| DateTime::parse_from_rfc3339(s).ok())
            .map(|d| d.timestamp_millis());
        match (wp_ts, c_ts) {
            (Some(wt), Some(ct)) => ct > wt || (ct == wt && c_id > wp_id),
            _ => c_id.zip(wp_id).is_some_and(|(ci, wi)| ci > wi),
        }
    });
    !has_reply
}

pub struct ValidatedClusterPlan {
    pub edges: Vec<(u64, u64)>,
    pub bundle_edges: Vec<(u64, u64)>,
}

pub fn validate_cluster_plan(plan: &Value) -> Result<ValidatedClusterPlan, String> {
    let Some(obj) = plan.as_object() else {
        return Err("BACKLOG-PLANNER output must contain exact 5 array buckets".to_string());
    };
    if obj.len() != PLANNER_KEYS.len()
        || !PLANNER_KEYS
            .iter()
            .all(|k| obj.get(*k).is_some_and(Value::is_array))
    {
        return Err("BACKLOG-PLANNER output must contain exact 5 array buckets".to_string());
    }
    let mut edges: Vec<(u64, u64)> = Vec::new();
    let mut bundle_edges: Vec<(u64, u64)> = Vec::new();
    let mut slots: Vec<u64> = Vec::new();

    for it in obj["dependencies"].as_array().unwrap() {
        let a = it.get("issue").and_then(Value::as_u64).filter(|&n| n > 0);
        let bs = it.get("blocked_by").and_then(Value::as_array);
        let (Some(a), Some(bs)) = (a, bs) else {
            return Err("Invalid dependency entry in BACKLOG-PLANNER output".to_string());
        };
        slots.push(a);
        for bv in bs {
            let Some(b) = bv.as_u64().filter(|&n| n > 0) else {
                return Err("Invalid dependency entry in BACKLOG-PLANNER output".to_string());
            };
            edges.push((a, b));
        }
    }
    for it in obj["bundles"].as_array().unwrap() {
        let p = it.get("parent").and_then(Value::as_u64).filter(|&n| n > 0);
        let cs = it.get("children").and_then(Value::as_array);
        let (Some(p), Some(cs)) = (p, cs) else {
            return Err("Invalid bundle entry in BACKLOG-PLANNER output".to_string());
        };
        if cs.is_empty() {
            return Err("Invalid bundle entry in BACKLOG-PLANNER output".to_string());
        }
        slots.push(p);
        for cv in cs {
            let Some(c) = cv.as_u64().filter(|&n| n > 0) else {
                return Err("Invalid bundle entry in BACKLOG-PLANNER output".to_string());
            };
            slots.push(c);
            bundle_edges.push((c, p));
        }
    }
    for k in ["independent", "needs_person"] {
        for it in obj[k].as_array().unwrap() {
            let Some(n) = it.get("issue").and_then(Value::as_u64).filter(|&n| n > 0) else {
                return Err(format!("Invalid {k} entry in BACKLOG-PLANNER output"));
            };
            slots.push(n);
        }
    }
    for it in obj["duplicates"].as_array().unwrap() {
        let n = it.get("issue").and_then(Value::as_u64).filter(|&n| n > 0);
        let d = it
            .get("duplicate_of")
            .and_then(Value::as_u64)
            .filter(|&n| n > 0);
        let (Some(n), Some(d)) = (n, d) else {
            return Err("Invalid duplicate entry in BACKLOG-PLANNER output".to_string());
        };
        if n == d {
            return Err("Invalid duplicate entry in BACKLOG-PLANNER output".to_string());
        }
        slots.push(n);
    }

    let str_edges: Vec<(String, String)> = edges
        .iter()
        .chain(bundle_edges.iter())
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect();
    let cyc = detect_dependency_cycles(&str_edges);
    if cyc.has_cycle {
        return Err(format!(
            "Dependency cycle detected: {}",
            serde_json::to_string(&cyc.cycles).unwrap_or_default()
        ));
    }
    let unique: BTreeSet<u64> = slots.iter().copied().collect();
    if unique.len() != slots.len() {
        return Err("Overlapping issue placement in BACKLOG-PLANNER output".to_string());
    }
    Ok(ValidatedClusterPlan {
        edges,
        bundle_edges,
    })
}
