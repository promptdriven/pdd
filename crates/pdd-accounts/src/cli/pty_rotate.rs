// Prompt: prompts/cli/accounts-cli.prompt.md

//! Native Rust PTY Codex rollout session pinning, structured JSONL quota inspection,
//! and interactive auto-rotation supervisor (`pdd accounts codex`) — 100% pure Rust PTY.

use super::enroll::{apply_materialized_lease, has_local_materialized_file};
use super::format::format_account_quota_summary;
use super::import_auth::strip_ansi_text;
use super::share::fetch_accounts_list;
use super::status_sync::{run_sync_command, SyncCommandInput};
use crate::cloud::classify::{
    classify_rate_limit_failure, extract_error_account_id, extract_rate_limit_report,
    is_reauth_required_account, is_reauth_required_error,
};
use crate::cloud::client::report_cloud_account_usage;
use crate::cloud::state::{
    is_cloud_accounts_active, local_codex_home, mark_local_account_reauth_required,
    pdd_managed_codex_home, read_cloud_accounts_state, write_cloud_accounts_state, StateUpdate,
};
use crate::core::pty::{run_command_in_pty, PtyRunRequest};
use crate::core::types::{now_epoch_ms, parse_iso_to_epoch_ms};
use crate::leases::{lease_cloud_account, LeaseRequest};
use pdd_infra::fs_safe::resolve_absolute;
use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, Read, Seek, SeekFrom, Write};
#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant, UNIX_EPOCH};

const CODEX_VALUE_OPTIONS: &[&str] = &[
    "-c",
    "--config",
    "--enable",
    "--disable",
    "--remote",
    "--remote-auth-token-env",
    "-i",
    "--image",
    "-m",
    "--model",
    "--local-provider",
    "-p",
    "--profile",
    "-s",
    "--sandbox",
    "-C",
    "--cd",
    "--add-dir",
    "-a",
    "--ask-for-approval",
    "--color",
    "-o",
    "--output-last-message",
];
const CODEX_PRESERVED_VALUE_OPTIONS: &[&str] = &[
    "-c",
    "--config",
    "--enable",
    "--disable",
    "--remote",
    "--remote-auth-token-env",
    "-i",
    "--image",
    "-m",
    "--model",
    "--local-provider",
    "-p",
    "--profile",
    "-s",
    "--sandbox",
    "-C",
    "--cd",
    "--add-dir",
    "-a",
    "--ask-for-approval",
];
const CODEX_PRESERVED_FLAG_OPTIONS: &[&str] = &[
    "--oss",
    "--strict-config",
    "--approve-for-me",
    "--dangerously-bypass-approvals-and-sandbox",
    "--yolo",
    "--dangerously-bypass-hook-trust",
    "--worktree",
    "--search",
    "--no-alt-screen",
    "--no-daemon",
    "--include-non-interactive",
];
const CODEX_NON_INTERACTIVE_SUBCOMMANDS: &[&str] = &[
    "agents",
    "exec",
    "e",
    "review",
    "login",
    "logout",
    "mcp",
    "mcp-server",
    "plugin",
    "app-server",
    "remote-control",
    "app",
    "completion",
    "update",
    "doctor",
    "sandbox",
    "debug",
    "apply",
    "a",
    "queue",
    "archive",
    "delete",
    "migrate-rollouts",
    "migrate-nfs-db",
    "unarchive",
    "cloud",
    "exec-server",
    "features",
    "help",
];
const CODEX_INTERACTIVE_SUBCOMMANDS: &[&str] = &["resume", "fork"];
const QUOTA_ERROR_CODES: &[&str] = &[
    "usage_limit_exceeded",
    "usage_limit_reached",
    "insufficient_quota",
    "quota_exceeded",
    "out_of_credits",
    "billing_hard_limit_reached",
];
const MAX_ROLLOUT_HEADER_BYTES: usize = 4 * 1024 * 1024;
const MAX_ROLLOUT_SLICE_BYTES: usize = 2 * 1024 * 1024;

fn uuid_token_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$")
            .expect("re")
    })
}

fn output_session_id_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r#"(?i)(?:session[_\s-]*id|thread[_\s-]*id|conversation[_\s-]*id)["'\s:=]+([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})"#)
            .expect("re")
    })
}

fn rollout_file_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^rollout-.*\.jsonl$").expect("re"))
}

fn rollout_uuid_file_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})\.jsonl$")
            .expect("re")
    })
}

struct PtyCodexInvocation {
    is_resume: bool,
    is_fork: bool,
    interactive: bool,
    explicit_session_id: Option<String>,
    effective_cwd: PathBuf,
}

fn inspect_codex_invocation(args: &[String], base_cwd: &Path) -> PtyCodexInvocation {
    let mut subcommand = String::new();
    let mut has_help_or_version = false;
    let mut explicit_session_id = None;
    let mut after_subcommand = false;
    let mut cd_override: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        let word = &args[i];
        if word == "--" {
            break;
        }
        if matches!(word.as_str(), "-h" | "--help" | "-V" | "--version") {
            has_help_or_version = true;
            i += 1;
            continue;
        }
        if let Some(eq_idx) = word.find('=') {
            let flag_name = &word[..eq_idx];
            if eq_idx > 0 && CODEX_VALUE_OPTIONS.contains(&flag_name) {
                if flag_name == "-C" || flag_name == "--cd" {
                    cd_override = Some(word[eq_idx + 1..].to_string());
                }
                i += 1;
                continue;
            }
        }
        if CODEX_VALUE_OPTIONS.contains(&word.as_str()) {
            if (word == "-C" || word == "--cd") && i + 1 < args.len() {
                cd_override = Some(args[i + 1].clone());
            }
            i += 2;
            continue;
        }
        if word.starts_with('-') {
            i += 1;
            continue;
        }
        if !after_subcommand {
            if CODEX_INTERACTIVE_SUBCOMMANDS.contains(&word.as_str())
                || CODEX_NON_INTERACTIVE_SUBCOMMANDS.contains(&word.as_str())
            {
                subcommand = word.clone();
                after_subcommand = true;
                i += 1;
                continue;
            }
            break;
        }
        if (subcommand == "resume" || subcommand == "fork")
            && explicit_session_id.is_none()
            && uuid_token_re().is_match(word)
        {
            explicit_session_id = Some(word.clone());
            break;
        }
        i += 1;
    }

    let effective_cwd = match cd_override {
        Some(cd) => resolve_absolute(&base_cwd.join(cd)),
        None => resolve_absolute(base_cwd),
    };
    let interactive = !has_help_or_version
        && (subcommand.is_empty() || CODEX_INTERACTIVE_SUBCOMMANDS.contains(&subcommand.as_str()));

    PtyCodexInvocation {
        is_resume: subcommand == "resume",
        is_fork: subcommand == "fork",
        interactive,
        explicit_session_id,
        effective_cwd,
    }
}

pub fn build_codex_resume_args(initial_args: &[String], session_id: Option<&str>) -> Vec<String> {
    let mut preserved = Vec::new();
    let mut i = 0;
    while i < initial_args.len() {
        let word = &initial_args[i];
        if word == "--" {
            break;
        }
        if CODEX_PRESERVED_VALUE_OPTIONS.contains(&word.as_str()) {
            if i + 1 < initial_args.len() {
                preserved.push(word.clone());
                preserved.push(initial_args[i + 1].clone());
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        if let Some(eq_idx) = word.find('=') {
            let flag = &word[..eq_idx];
            if eq_idx > 0 && CODEX_PRESERVED_VALUE_OPTIONS.contains(&flag) {
                preserved.push(word.clone());
                i += 1;
                continue;
            }
            if eq_idx > 0 && CODEX_VALUE_OPTIONS.contains(&flag) {
                i += 1;
                continue;
            }
        }
        if CODEX_VALUE_OPTIONS.contains(&word.as_str()) {
            i += 2;
            continue;
        }
        if CODEX_PRESERVED_FLAG_OPTIONS.contains(&word.as_str()) {
            preserved.push(word.clone());
        }
        i += 1;
    }
    let mut out = Vec::with_capacity(preserved.len() + 2);
    out.push("resume".to_string());
    out.extend(preserved);
    out.push(session_id.unwrap_or("--last").to_string());
    out
}

fn canonical_path_safe(p: &Path) -> PathBuf {
    fs::canonicalize(p).unwrap_or_else(|_| resolve_absolute(p))
}

fn paths_match_cwd(candidate: &Path, expected: &Path) -> bool {
    resolve_absolute(candidate) == resolve_absolute(expected)
        || canonical_path_safe(candidate) == canonical_path_safe(expected)
}

fn safe_file_size(path: &Path) -> u64 {
    fs::metadata(path)
        .ok()
        .filter(|m| m.file_type().is_file())
        .map(|m| m.len())
        .unwrap_or(0)
}

fn read_first_json_line(path: &Path) -> Option<Value> {
    let mut file = File::open(path).ok()?;
    let mut chunk = [0u8; 65_536];
    let mut acc = Vec::new();
    let mut found_nl = false;
    while acc.len() < MAX_ROLLOUT_HEADER_BYTES {
        let to_read = chunk.len().min(MAX_ROLLOUT_HEADER_BYTES - acc.len());
        let n = file.read(&mut chunk[..to_read]).ok()?;
        if n == 0 {
            break;
        }
        if let Some(nl) = chunk[..n].iter().position(|&b| b == b'\n') {
            acc.extend_from_slice(&chunk[..nl]);
            found_nl = true;
            break;
        }
        acc.extend_from_slice(&chunk[..n]);
    }
    if !found_nl {
        return None;
    }
    let text = String::from_utf8(acc).ok()?;
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return None;
    }
    let val: Value = serde_json::from_str(trimmed).ok()?;
    val.is_object().then_some(val)
}

enum RolloutChunkStatus {
    Empty,
    Partial,
    Lines(String),
    SkippedOversized,
}

struct RolloutChunk {
    status: RolloutChunkStatus,
    next_offset: u64,
    eof_size: u64,
}

fn read_rollout_chunk_from_offset(path: &Path, start_offset: u64) -> RolloutChunk {
    let Ok(mut file) = File::open(path) else {
        return RolloutChunk {
            status: RolloutChunkStatus::Empty,
            next_offset: start_offset,
            eof_size: start_offset,
        };
    };
    let Ok(meta) = file.metadata() else {
        return RolloutChunk {
            status: RolloutChunkStatus::Empty,
            next_offset: start_offset,
            eof_size: start_offset,
        };
    };
    let size = meta.len();
    if size <= start_offset {
        return RolloutChunk {
            status: RolloutChunkStatus::Empty,
            next_offset: start_offset,
            eof_size: size,
        };
    }
    if file.seek(SeekFrom::Start(start_offset)).is_err() {
        return RolloutChunk {
            status: RolloutChunkStatus::Empty,
            next_offset: start_offset,
            eof_size: size,
        };
    }
    let len = ((size - start_offset) as usize).min(MAX_ROLLOUT_SLICE_BYTES);
    let mut buf = vec![0u8; len];
    let mut read_total = 0;
    while read_total < len {
        match file.read(&mut buf[read_total..]) {
            Ok(0) | Err(_) => break,
            Ok(n) => read_total += n,
        }
    }
    let valid = &buf[..read_total];
    if let Some(last_nl) = valid.iter().rposition(|&b| b == b'\n') {
        let complete = &valid[..=last_nl];
        return RolloutChunk {
            status: RolloutChunkStatus::Lines(String::from_utf8_lossy(complete).into_owned()),
            next_offset: start_offset + complete.len() as u64,
            eof_size: size,
        };
    }
    if (size - start_offset) as usize <= MAX_ROLLOUT_SLICE_BYTES {
        return RolloutChunk {
            status: RolloutChunkStatus::Partial,
            next_offset: start_offset,
            eof_size: size,
        };
    }
    let mut scan = [0u8; 65_536];
    let mut pos = start_offset + read_total as u64;
    while pos < size {
        match file.read(&mut scan) {
            Ok(0) | Err(_) => break,
            Ok(n) => {
                if let Some(nl) = scan[..n].iter().position(|&b| b == b'\n') {
                    return RolloutChunk {
                        status: RolloutChunkStatus::SkippedOversized,
                        next_offset: pos + nl as u64 + 1,
                        eof_size: size,
                    };
                }
                pos += n as u64;
            }
        }
    }
    RolloutChunk {
        status: RolloutChunkStatus::Partial,
        next_offset: start_offset,
        eof_size: size,
    }
}

struct RolloutFile {
    path: PathBuf,
    canonical_path: PathBuf,
    uuid: Option<String>,
    mtime_ms: i64,
}

fn collect_rollout_files(codex_homes: &[PathBuf], min_mtime_ms: Option<i64>) -> Vec<RolloutFile> {
    let mut visited_dirs = BTreeSet::new();
    let mut seen_files = BTreeSet::new();
    let mut files = Vec::new();
    let mut stack: Vec<(PathBuf, usize)> = Vec::new();
    let mut unique_homes = BTreeSet::new();
    for home in codex_homes {
        if !home.as_os_str().is_empty() && unique_homes.insert(home.clone()) {
            stack.push((home.join("sessions"), 0));
        }
    }

    while let Some((dir, depth)) = stack.pop() {
        if depth > 4 {
            continue;
        }
        let canon = canonical_path_safe(&dir);
        if !visited_dirs.insert(canon) {
            continue;
        }
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for ent in entries.flatten() {
            let full = ent.path();
            let Ok(ft) = ent.file_type() else {
                continue;
            };
            if ft.is_dir() {
                stack.push((full, depth + 1));
            } else if ft.is_file() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !rollout_file_re().is_match(&name) {
                    continue;
                }
                let Ok(st) = fs::metadata(&full) else {
                    continue;
                };
                let mtime_ms = st
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                    .map(|d| d.as_millis() as i64)
                    .unwrap_or(0);
                if min_mtime_ms.is_some_and(|min| mtime_ms < min) {
                    continue;
                }
                let canon_file = canonical_path_safe(&full);
                if !seen_files.insert(canon_file.clone()) {
                    continue;
                }
                let uuid = rollout_uuid_file_re()
                    .captures(&name)
                    .and_then(|c| c.get(1))
                    .map(|m| m.as_str().to_string());
                files.push(RolloutFile {
                    path: full,
                    canonical_path: canon_file,
                    uuid,
                    mtime_ms,
                });
            }
        }
    }
    files
}

fn is_subagent_session_meta(meta: &Value) -> bool {
    let Some(obj) = meta.as_object() else {
        return false;
    };
    obj.get("thread_source").and_then(Value::as_str) == Some("subagent")
        || obj
            .get("parent_thread_id")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.is_empty())
        || meta
            .pointer("/source/subagent")
            .is_some_and(|v| !v.is_null() && v.as_bool() != Some(false))
}

fn read_session_index_ids(codex_homes: &[PathBuf]) -> BTreeSet<String> {
    let mut ids = BTreeSet::new();
    let mut seen_idx = BTreeSet::new();
    for home in codex_homes {
        if home.as_os_str().is_empty() {
            continue;
        }
        let idx_path = home.join("session_index.jsonl");
        if !seen_idx.insert(canonical_path_safe(&idx_path)) {
            continue;
        }
        if let Ok(raw) = fs::read_to_string(&idx_path) {
            for line in raw.lines() {
                let t = line.trim();
                if t.is_empty() {
                    continue;
                }
                if let Ok(row) = serde_json::from_str::<Value>(t) {
                    if let Some(id) = row.get("id").and_then(Value::as_str) {
                        if uuid_token_re().is_match(id) {
                            ids.insert(id.to_string());
                        }
                    }
                }
            }
        }
    }
    ids
}

struct PreSpawnSnapshot {
    rollout_paths: BTreeSet<PathBuf>,
    session_ids: BTreeSet<String>,
}

fn snapshot_pre_spawn_codex_sessions(codex_homes: &[PathBuf]) -> PreSpawnSnapshot {
    PreSpawnSnapshot {
        rollout_paths: collect_rollout_files(codex_homes, None)
            .into_iter()
            .map(|f| f.canonical_path)
            .collect(),
        session_ids: read_session_index_ids(codex_homes),
    }
}

fn find_rollout_path_by_session_id(codex_homes: &[PathBuf], target_sid: &str) -> Option<PathBuf> {
    if target_sid.is_empty() {
        return None;
    }
    let target_lower = target_sid.to_ascii_lowercase();
    let mut candidates = Vec::new();
    for item in collect_rollout_files(codex_homes, None) {
        if item
            .uuid
            .as_deref()
            .is_some_and(|u| u.to_ascii_lowercase() == target_lower)
        {
            candidates.push(item);
            continue;
        }
        if let Some(header) = read_first_json_line(&item.path) {
            let meta = header
                .get("payload")
                .filter(|v| v.is_object())
                .unwrap_or(&header);
            let id_str = meta
                .get("id")
                .or_else(|| meta.get("session_id"))
                .and_then(Value::as_str)
                .unwrap_or("");
            if id_str.to_ascii_lowercase() == target_lower {
                candidates.push(item);
            }
        }
    }
    candidates.sort_by_key(|a| std::cmp::Reverse(a.mtime_ms));
    candidates.into_iter().next().map(|c| c.path)
}

fn discover_pinned_codex_rollout(
    codex_homes: &[PathBuf],
    pre_spawn: &PreSpawnSnapshot,
    expected_cwd: &Path,
    turn_started_ms: i64,
    excluded_session_id: Option<&str>,
) -> Option<(String, PathBuf)> {
    let mut matches: Vec<(i64, String, PathBuf)> = Vec::new();
    for item in collect_rollout_files(codex_homes, Some(turn_started_ms - 2000)) {
        if pre_spawn.rollout_paths.contains(&item.canonical_path) {
            continue;
        }
        let Some(header) = read_first_json_line(&item.path) else {
            continue;
        };
        if header.get("type").and_then(Value::as_str) != Some("session_meta") {
            continue;
        }
        let meta = header
            .get("payload")
            .filter(|v| v.is_object())
            .unwrap_or(&header);
        if is_subagent_session_meta(meta) {
            continue;
        }
        let sid = [
            meta.get("id").and_then(Value::as_str),
            meta.get("session_id").and_then(Value::as_str),
            item.uuid.as_deref(),
        ]
        .into_iter()
        .flatten()
        .find(|v| uuid_token_re().is_match(v))
        .map(String::from);
        let Some(sid) = sid else {
            continue;
        };
        if pre_spawn.session_ids.contains(&sid) {
            continue;
        }
        if excluded_session_id.is_some_and(|ex| ex.eq_ignore_ascii_case(&sid)) {
            continue;
        }
        let Some(meta_cwd) = meta
            .get("cwd")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        else {
            continue;
        };
        if !paths_match_cwd(Path::new(meta_cwd), expected_cwd) {
            continue;
        }
        let sort_time = meta
            .get("timestamp")
            .or_else(|| header.get("timestamp"))
            .and_then(Value::as_str)
            .and_then(parse_iso_to_epoch_ms)
            .unwrap_or(item.mtime_ms);
        if sort_time < turn_started_ms - 2000 {
            continue;
        }
        matches.push((sort_time, sid, item.path));
    }
    matches.sort_by_key(|(t, _, _)| *t);
    matches.into_iter().next().map(|(_, sid, p)| (sid, p))
}

fn has_structured_http_status(val: &Value, status_code: i64, depth: usize) -> bool {
    if depth > 4 {
        return false;
    }
    let Some(obj) = val.as_object() else {
        return false;
    };
    for (k, v) in obj {
        if matches!(
            k.as_str(),
            "status" | "http_status" | "status_code" | "http_status_code"
        ) && v.as_i64() == Some(status_code)
        {
            return true;
        }
        if v.is_object() && has_structured_http_status(v, status_code, depth + 1) {
            return true;
        }
    }
    false
}

pub fn inspect_rollout_quota_error(
    rollout_path: &Path,
    from_offset: u64,
    turn_started_ms: i64,
) -> (u64, Option<String>) {
    let mut cur_offset = from_offset;
    for _pass in 0..16 {
        let chunk = read_rollout_chunk_from_offset(rollout_path, cur_offset);
        match chunk.status {
            RolloutChunkStatus::Empty | RolloutChunkStatus::Partial => {
                return (chunk.next_offset, None);
            }
            RolloutChunkStatus::SkippedOversized => {
                cur_offset = chunk.next_offset;
                if cur_offset >= chunk.eof_size {
                    break;
                }
                continue;
            }
            RolloutChunkStatus::Lines(text) => {
                cur_offset = chunk.next_offset;
                for raw_line in text.lines() {
                    let trimmed = raw_line.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let Ok(row) = serde_json::from_str::<Value>(trimmed) else {
                        continue;
                    };
                    if !row.is_object() {
                        continue;
                    }
                    if let Some(ts) = row.get("timestamp").and_then(Value::as_str) {
                        if let Some(row_ms) = parse_iso_to_epoch_ms(ts) {
                            if row_ms < turn_started_ms - 2000 {
                                continue;
                            }
                        }
                    }
                    let row_type = row.get("type").and_then(Value::as_str).unwrap_or("");
                    let (err_obj, is_terminal) = if row_type == "event_msg" {
                        let payload = row.get("payload").and_then(Value::as_object);
                        let ptype = payload
                            .and_then(|p| p.get("type").and_then(Value::as_str))
                            .unwrap_or("");
                        if ptype == "task_complete" {
                            (
                                payload
                                    .and_then(|p| p.get("error"))
                                    .filter(|v| v.is_object()),
                                true,
                            )
                        } else if ptype == "error" || ptype == "turn_failed" {
                            let eo = payload.and_then(|p| {
                                p.get("error")
                                    .filter(|v| v.is_object())
                                    .or_else(|| row.get("payload"))
                            });
                            (eo, ptype == "turn_failed")
                        } else {
                            (None, false)
                        }
                    } else if matches!(row_type, "error" | "turn.failed" | "response.failed") {
                        let eo = row
                            .get("error")
                            .filter(|v| v.is_object())
                            .or_else(|| row.pointer("/payload/error").filter(|v| v.is_object()))
                            .or_else(|| row.get("payload").filter(|v| v.is_object()))
                            .or(Some(&row));
                        (eo, true)
                    } else {
                        (None, false)
                    };

                    let Some(eo) = err_obj else {
                        continue;
                    };
                    let info_code = eo
                        .get("codex_error_info")
                        .and_then(Value::as_str)
                        .map(|s| s.trim().to_ascii_lowercase())
                        .unwrap_or_default();
                    let err_code = eo
                        .get("code")
                        .or_else(|| eo.get("error_code"))
                        .and_then(Value::as_str)
                        .or_else(|| {
                            eo.get("type")
                                .and_then(Value::as_str)
                                .filter(|t| *t != "error" && *t != "turn_failed")
                        })
                        .map(|s| s.trim().to_ascii_lowercase())
                        .unwrap_or_default();
                    let message = eo
                        .get("message")
                        .or_else(|| row.pointer("/payload/message"))
                        .or_else(|| row.get("message"))
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .unwrap_or("");
                    let is_http_429 = has_structured_http_status(eo, 429, 0)
                        || has_structured_http_status(&row, 429, 0);

                    if QUOTA_ERROR_CODES.contains(&info_code.as_str())
                        || QUOTA_ERROR_CODES.contains(&err_code.as_str())
                        || ((is_http_429 || err_code == "rate_limit_exceeded")
                            && (message.is_empty()
                                || classify_rate_limit_failure(message, None)
                                    == Some("quota_exhausted")))
                        || (is_terminal
                            && !message.is_empty()
                            && classify_rate_limit_failure(message, None)
                                == Some("quota_exhausted"))
                    {
                        let reason = if !message.is_empty() {
                            message.to_string()
                        } else if !err_code.is_empty() {
                            err_code
                        } else if !info_code.is_empty() {
                            info_code
                        } else {
                            "usage_limit_reached".to_string()
                        };
                        return (cur_offset, Some(reason));
                    }
                }
                if cur_offset >= chunk.eof_size {
                    break;
                }
            }
        }
    }
    (cur_offset, None)
}

fn check_cloud_account_quota_exhausted(
    account_id: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Option<Value> {
    if account_id.is_empty() {
        return None;
    }
    let listed = fetch_accounts_list(cwd, env, false).ok()?;
    let acc = listed
        .accounts()
        .iter()
        .find(|a| a.get("account_id").and_then(Value::as_str) == Some(account_id))?;
    let limit = acc.get("limit_reached").and_then(Value::as_bool) == Some(true)
        || acc
            .get("five_hour_used_percent")
            .and_then(Value::as_f64)
            .is_some_and(|v| v >= 100.0)
        || acc
            .get("weekly_used_percent")
            .and_then(Value::as_f64)
            .is_some_and(|v| v >= 100.0);
    limit.then(|| acc.clone())
}

fn build_codex_execution_env(
    base_env: &BTreeMap<String, String>,
    managed_home: &Path,
) -> BTreeMap<String, String> {
    let mut out = base_env.clone();
    crate::wrappers::session::remove_herdr_reporting_env(&mut out);
    if !managed_home.as_os_str().is_empty() {
        out.insert(
            "CODEX_HOME".to_string(),
            managed_home.to_string_lossy().into_owned(),
        );
        for &key in pdd_infra::redact::CODEX_CHILD_ENV_KEYS {
            out.remove(key);
        }
    }
    out
}

#[cfg(test)]
#[test]
fn managed_pty_uses_the_shared_codex_credential_filter() {
    let env = BTreeMap::from([
        (
            "CODEX_CONNECTORS_TOKEN".into(),
            "synthetic-connectors".into(),
        ),
        ("PDD_CODEX_GATEWAY_GRANT".into(), "synthetic-grant".into()),
        ("PATH".into(), "/test/bin".into()),
    ]);
    let filtered = build_codex_execution_env(&env, Path::new("managed"));
    assert_eq!(
        filtered,
        BTreeMap::from([
            ("CODEX_HOME".into(), "managed".into()),
            ("PATH".into(), "/test/bin".into()),
        ])
    );
    assert_eq!(build_codex_execution_env(&env, Path::new("")), env);
}

fn run_plain_codex_once(
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> (i32, String) {
    let mut child_env = env.clone();
    crate::wrappers::session::remove_herdr_reporting_env(&mut child_env);
    let bin = child_env
        .get("PDD_CODEX_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .unwrap_or("codex");
    match Command::new(bin)
        .args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(&child_env)
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
    {
        Ok(st) => {
            if let Some(code) = st.code() {
                (code, String::new())
            } else {
                #[cfg(unix)]
                if let Some(sig) = st.signal() {
                    return (128 + sig, String::new());
                }
                (1, String::new())
            }
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            (1, "codex CLI not found on PATH.".to_string())
        }
        Err(err) => (
            1,
            redact_secrets(&format!("Failed to run codex: {err}"), &[]),
        ),
    }
}

enum NextLeaseOutcome {
    Leased(Value),
    AllCooling(Option<String>),
    Unavailable,
}

fn lease_next_healthy_codex_for_rotation(
    skip_account_ids: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> NextLeaseOutcome {
    let mut skip_ids: Vec<String> = Vec::new();
    for id in skip_account_ids {
        if !id.is_empty() && !skip_ids.contains(id) {
            skip_ids.push(id.clone());
        }
    }
    for _attempt in 0..8 {
        let req = LeaseRequest {
            provider: "codex",
            current_account_id: Some(None),
            preferred_label: None,
            skip_account_ids: &skip_ids,
            holder_id: "codex-pty",
            update_state: false,
            auto_rotate: None,
            allow_cooling: false,
            allow_paid_credits: None,
            requested_pool: None,
            previous_lease_id: None,
            timeout_ms: 8000,
            max_retries: None,
            now_ms: None,
        };
        let reply = match lease_cloud_account(&req, cwd, env) {
            Ok(v) => v,
            Err(err) => {
                if is_reauth_required_error(&err) {
                    if let Some(fid) = extract_error_account_id(&err) {
                        if !skip_ids.contains(&fid) {
                            mark_local_account_reauth_required(&fid, env, None);
                            skip_ids.push(fid);
                            continue;
                        }
                    }
                    return NextLeaseOutcome::Unavailable;
                }
                return NextLeaseOutcome::Unavailable;
            }
        };
        if reply.get("state").and_then(Value::as_str) == Some("all_cooling") {
            let wake_at = reply
                .get("wake_at")
                .and_then(Value::as_str)
                .map(String::from);
            let latest = read_cloud_accounts_state(env);
            if latest.enrolled() && latest.providers().iter().any(|p| p == "codex") {
                let mut next_cooling = latest.cooling().clone();
                next_cooling.insert("codex".to_string(), json!({ "wake_at": wake_at }));
                let _ = write_cloud_accounts_state(
                    &StateUpdate {
                        enrolled: latest.enrolled(),
                        providers: latest.providers().to_vec(),
                        active: latest.active().clone(),
                        cooling: next_cooling,
                        reauth: Some(latest.reauth().clone()),
                        managed_claude_token_hashes: Some(
                            latest.managed_claude_token_hashes().to_vec(),
                        ),
                    },
                    env,
                    None,
                );
            }
            return NextLeaseOutcome::AllCooling(wake_at);
        }
        if reply.get("state").and_then(Value::as_str) != Some("leased")
            || !reply.get("account").is_some_and(Value::is_object)
            || !reply.get("lease").is_some_and(Value::is_object)
        {
            return NextLeaseOutcome::Unavailable;
        }
        let acc = reply.get("account").expect("checked");
        let acc_id = acc.get("account_id").and_then(Value::as_str).unwrap_or("");
        if is_reauth_required_account(acc)
            && !acc_id.is_empty()
            && !skip_ids.iter().any(|s| s == acc_id)
        {
            mark_local_account_reauth_required(acc_id, env, None);
            skip_ids.push(acc_id.to_string());
            continue;
        }
        let over_limit = acc
            .get("five_hour_used_percent")
            .and_then(Value::as_f64)
            .is_some_and(|v| v >= 100.0)
            || acc
                .get("weekly_used_percent")
                .and_then(Value::as_f64)
                .is_some_and(|v| v >= 100.0);
        if over_limit && !acc_id.is_empty() && !skip_ids.iter().any(|s| s == acc_id) {
            skip_ids.push(acc_id.to_string());
            continue;
        }
        return NextLeaseOutcome::Leased(reply);
    }
    NextLeaseOutcome::Unavailable
}

pub fn run_interactive_codex_with_auto_rotate(
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_is_tty: bool,
    stdout_is_tty: bool,
) -> (i32, String) {
    let invocation = inspect_codex_invocation(args, cwd);
    let expected_managed = pdd_managed_codex_home(env);
    let mut managed_home = PathBuf::new();

    if is_cloud_accounts_active(env, None, Some("codex")) {
        let (_, synced_msg) = run_sync_command(&SyncCommandInput {
            provider: Some("codex"),
            quiet: true,
            print_codex_home: true,
            timeout_ms: 2000,
            cwd,
            env,
            now_ms: None,
        });
        let trimmed = synced_msg.trim();
        if !trimmed.is_empty() {
            managed_home = PathBuf::from(trimmed);
        } else if has_local_materialized_file("codex", env) {
            let cur = read_cloud_accounts_state(env);
            if cur
                .active_for("codex")
                .and_then(|c| c.get("state").and_then(Value::as_str))
                == Some("ready")
            {
                managed_home = expected_managed.clone();
            }
        }
    }

    if managed_home.as_os_str().is_empty() {
        let mut fallback_env = env.clone();
        crate::wrappers::session::remove_herdr_reporting_env(&mut fallback_env);
        if let Some(ch) = fallback_env.get("CODEX_HOME") {
            if resolve_absolute(Path::new(ch)) == resolve_absolute(&expected_managed) {
                fallback_env.remove("CODEX_HOME");
            }
        }
        return run_plain_codex_once(args, cwd, &fallback_env);
    }

    if !invocation.interactive {
        let exec_env = build_codex_execution_env(env, &managed_home);
        return run_plain_codex_once(args, cwd, &exec_env);
    }

    let mut clean_env_for_user_home = env.clone();
    clean_env_for_user_home.remove("CODEX_HOME");
    let user_codex_home = local_codex_home(&clean_env_for_user_home);
    let codex_homes = vec![managed_home.clone(), user_codex_home];
    let pre_spawn = snapshot_pre_spawn_codex_sessions(&codex_homes);

    let mut session_id = if invocation.is_resume {
        invocation.explicit_session_id.clone()
    } else {
        None
    };
    let excluded_fork_sid = if invocation.is_fork {
        invocation.explicit_session_id.clone()
    } else {
        None
    };
    let mut rollout_path = session_id
        .as_deref()
        .and_then(|sid| find_rollout_path_by_session_id(&codex_homes, sid));

    let codex_bin = env
        .get("PDD_CODEX_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .unwrap_or("codex");

    let mut current_args = args.to_vec();
    let mut tried_ids: Vec<String> = Vec::new();
    const MAX_ROTATIONS: usize = 8;

    for turn in 0..=MAX_ROTATIONS {
        let turn_started_ms = now_epoch_ms();
        let active_before = read_cloud_accounts_state(env)
            .active_for("codex")
            .cloned()
            .map(Value::Object);
        let exec_env = build_codex_execution_env(env, &managed_home);

        let mut rolling_plain = String::new();
        let mut captured_sid: Option<String> = None;
        let mut quota_exhausted = false;
        let mut quota_reason = String::new();
        let mut rollout_offset = rollout_path.as_deref().map(safe_file_size).unwrap_or(0);
        let mut last_poll = Instant::now() - Duration::from_secs(1);

        let poll_rollout = |sid: &mut Option<String>,
                            rpath: &mut Option<PathBuf>,
                            roff: &mut u64,
                            q_hit: &mut bool,
                            q_reason: &mut String| {
            if rpath.is_none() {
                if let Some(ref cur_sid) = sid {
                    if let Some(found) = find_rollout_path_by_session_id(&codex_homes, cur_sid) {
                        *rpath = Some(found);
                        *roff = 0;
                    }
                } else if let Some((found_sid, found_path)) = discover_pinned_codex_rollout(
                    &codex_homes,
                    &pre_spawn,
                    &invocation.effective_cwd,
                    turn_started_ms,
                    excluded_fork_sid.as_deref(),
                ) {
                    *sid = Some(found_sid);
                    *rpath = Some(found_path);
                    *roff = 0;
                }
            }
            if let Some(ref rp) = rpath {
                if !*q_hit {
                    let (next_off, maybe_err) =
                        inspect_rollout_quota_error(rp, *roff, turn_started_ms);
                    *roff = next_off;
                    if let Some(msg) = maybe_err {
                        *q_hit = true;
                        *q_reason = msg;
                    }
                }
            }
        };

        let (turn_code, turn_signal, aborted_by_parent) = if stdin_is_tty && stdout_is_tty {
            let pty_req = PtyRunRequest {
                command: codex_bin,
                args: &current_args,
                cwd,
                env: &exec_env,
                forward_stdout: true,
                settle_ms: 60,
            };
            match run_command_in_pty(
                &pty_req,
                |chunk| {
                    let clean = strip_ansi_text(&String::from_utf8_lossy(chunk));
                    if !clean.is_empty() {
                        if let Some(caps) = output_session_id_re().captures(&clean) {
                            if let Some(m) = caps.get(1) {
                                captured_sid = Some(m.as_str().to_string());
                            }
                        }
                        rolling_plain.push_str(&clean);
                        if rolling_plain.len() > 16_384 {
                            let mut cut = rolling_plain.len() - 16_384;
                            while !rolling_plain.is_char_boundary(cut) {
                                cut += 1;
                            }
                            rolling_plain.drain(..cut);
                        }
                    }
                },
                || {
                    if last_poll.elapsed() >= Duration::from_millis(200) {
                        last_poll = Instant::now();
                        poll_rollout(
                            &mut session_id,
                            &mut rollout_path,
                            &mut rollout_offset,
                            &mut quota_exhausted,
                            &mut quota_reason,
                        );
                    }
                    quota_exhausted
                },
            ) {
                Ok(out) => (
                    out.exit_code(),
                    out.signal().map(String::from),
                    out.aborted_by_parent_signal().map(String::from),
                ),
                Err(err) if err.kind() == io::ErrorKind::NotFound => {
                    return (1, "codex CLI not found on PATH.".to_string());
                }
                Err(err) => {
                    return (
                        1,
                        redact_secrets(&format!("Failed to run codex: {err}"), &[]),
                    );
                }
            }
        } else {
            let (code, msg) = run_plain_codex_once(&current_args, cwd, &exec_env);
            if !msg.is_empty() {
                return (code, msg);
            }
            (code, None, None)
        };

        poll_rollout(
            &mut session_id,
            &mut rollout_path,
            &mut rollout_offset,
            &mut quota_exhausted,
            &mut quota_reason,
        );
        if session_id.is_none() {
            if let Some(ref csid) = captured_sid {
                if excluded_fork_sid
                    .as_deref()
                    .is_none_or(|ex| !ex.eq_ignore_ascii_case(csid))
                {
                    session_id = Some(csid.clone());
                }
            }
        }

        if aborted_by_parent.is_some() {
            return (turn_code, String::new());
        }

        let mut hit_quota = quota_exhausted;
        let mut cloud_exhausted_acc: Option<Value> = None;
        if !hit_quota
            && turn_code != 0
            && turn_code != 130
            && turn_signal.as_deref() != Some("SIGINT")
        {
            if let Some(aid) = active_before
                .as_ref()
                .and_then(|a| a.get("account_id").and_then(Value::as_str))
            {
                cloud_exhausted_acc = check_cloud_account_quota_exhausted(aid, cwd, env);
                if cloud_exhausted_acc.is_some() {
                    hit_quota = true;
                }
            }
            if !hit_quota
                && rollout_path.is_none()
                && classify_rate_limit_failure(&rolling_plain, active_before.as_ref())
                    == Some("quota_exhausted")
            {
                hit_quota = true;
            }
        }

        if !hit_quota {
            return (turn_code, String::new());
        }

        let exhausted_entry = read_cloud_accounts_state(env)
            .active_for("codex")
            .cloned()
            .map(Value::Object)
            .or(active_before);
        let exhausted_id = exhausted_entry
            .as_ref()
            .and_then(|e| e.get("account_id").and_then(Value::as_str))
            .map(String::from);

        if let Some(ref eid) = exhausted_id {
            if !tried_ids.contains(eid) {
                tried_ids.push(eid.clone());
            }
            let report_src = if !quota_reason.is_empty() {
                quota_reason.as_str()
            } else if rollout_path.is_none() {
                rolling_plain.as_str()
            } else {
                "usage_limit_reached"
            };
            let report = extract_rate_limit_report(
                report_src,
                cloud_exhausted_acc.as_ref().or(exhausted_entry.as_ref()),
                now_epoch_ms(),
            );
            let _ = report_cloud_account_usage(eid, &report, cwd, env, 3500);
        }

        if turn >= MAX_ROTATIONS {
            return (
                1,
                "Reached maximum automatic Codex account rotations for this session.".to_string(),
            );
        }

        let next_reply = match lease_next_healthy_codex_for_rotation(&tried_ids, cwd, env) {
            NextLeaseOutcome::Leased(r) => r,
            NextLeaseOutcome::AllCooling(wake_at) => {
                let wake = wake_at.map(|w| format!(" until {w}")).unwrap_or_default();
                return (1, format!("All codex accounts are cooling{wake}."));
            }
            NextLeaseOutcome::Unavailable => {
                return (
                    1,
                    "No additional ready Codex Cloud accounts are available to resume this session."
                        .to_string(),
                );
            }
        };

        let _ = apply_materialized_lease(&next_reply, env, None);
        let prev_label = exhausted_entry
            .as_ref()
            .and_then(|e| e.get("label").and_then(Value::as_str))
            .or(exhausted_id.as_deref())
            .unwrap_or("previous");
        let next_acc = next_reply.get("account").unwrap_or(&Value::Null);
        let next_label = next_acc
            .get("label")
            .or_else(|| next_acc.get("account_id"))
            .and_then(Value::as_str)
            .unwrap_or("next");
        let quota_info = format_account_quota_summary(next_acc);
        let keep_initial = session_id.is_none() && !invocation.is_resume;
        let resume_desc = match session_id.as_deref() {
            Some(sid) => format!("session {sid}"),
            None if keep_initial => "initial arguments".to_string(),
            None => "--last".to_string(),
        };
        let notice = redact_secrets(
            &format!(
                "\n[pdd accounts] Quota reached on \"{prev_label}\"; switched active Codex account to \"{next_label}\"{quota_info} and resuming ({resume_desc}).\n"
            ),
            &[],
        );
        let _ = io::stderr().write_all(notice.as_bytes());
        let _ = io::stderr().flush();

        current_args = if keep_initial {
            args.to_vec()
        } else {
            build_codex_resume_args(args, session_id.as_deref())
        };
    }

    (
        1,
        "No additional ready Codex Cloud accounts are available.".to_string(),
    )
}
