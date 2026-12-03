//! Try-page saved tests & approval request wire sync (`@promptdriven/runtime-client@2.0.0`).
//!
//! Mirrors `runtime-client.mjs::collectSavedTests`, `collectApprovals`, and
//! `deliverApprovalAnswers`:
//! - `GET /v1/try/{id}/tests`
//! - `GET /v1/try/{id}/approvals`
//! - `POST /v1/try/{id}/approvals/{approval_id}`

use crate::client::auth::now_epoch_secs;
use crate::client::{HttpReply, RuntimeClient};
use pdd_infra::fs_safe::write_atomic;
use pdd_infra::subprocess::write_stdout_epipe_safe;
use serde_json::{Map, Value};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TrySyncOutcome {
    Ok,
    Missing,
    Ended,
    Retry(u64),
}

#[derive(Debug, Clone, PartialEq)]
pub struct SavedTestRecord {
    pub id: String,
    pub name: Option<String>,
    pub story_path: Option<String>,
    pub test: Value,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApprovalRequestRecord {
    pub id: String,
    pub state: String,
    pub prompt_path: String,
    pub prose_sha256: String,
}

fn is_valid_approval_id(id: &str) -> bool {
    !id.is_empty()
        && id.len() <= 128
        && id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

fn try_retry_delay_ms(reply: &HttpReply) -> u64 {
    if let Some(secs) = reply.retry_after_secs() {
        return secs.saturating_mul(1000).clamp(1_000, 60_000);
    }
    2_000
}

fn clean_single_line(raw: &str) -> String {
    raw.chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect::<String>()
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

fn classify_list_reply(reply: &HttpReply, key: &str) -> Option<TrySyncOutcome> {
    match reply.status() {
        404 | 405 | 501 => return Some(TrySyncOutcome::Missing),
        401 | 403 | 410 => return Some(TrySyncOutcome::Ended),
        200 => {}
        _ => return Some(TrySyncOutcome::Retry(try_retry_delay_ms(reply))),
    }
    let Some(items) = reply
        .json()
        .and_then(|v| v.get(key))
        .and_then(Value::as_array)
    else {
        return Some(TrySyncOutcome::Retry(try_retry_delay_ms(reply)));
    };
    let valid = items.iter().all(|rec| {
        let Some(obj) = rec.as_object() else {
            return false;
        };
        let Some(id) = obj.get("id").and_then(Value::as_str) else {
            return false;
        };
        if id.is_empty() {
            return false;
        }
        if key == "tests" {
            return obj.get("test").is_some_and(Value::is_object);
        }
        is_valid_approval_id(id)
            && obj
                .get("state")
                .and_then(Value::as_str)
                .is_some_and(|st| matches!(st, "pending" | "done" | "declined"))
            && obj.get("prompt_path").and_then(Value::as_str).is_some()
            && obj.get("prose_sha256").and_then(Value::as_str).is_some()
    });
    if !valid {
        return Some(TrySyncOutcome::Retry(try_retry_delay_ms(reply)));
    }
    None
}

/// Fetch saved cases recorded in the Try page (`GET /v1/try/{try_id}/tests`).
pub fn fetch_try_saved_tests(
    client: &RuntimeClient,
    try_id: &str,
) -> (TrySyncOutcome, Vec<SavedTestRecord>) {
    let path = format!("/v1/try/{try_id}/tests");
    let reply = match client.get_json(&path, None) {
        Ok(r) => r,
        Err(e) if e.exit_code() == 5 => return (TrySyncOutcome::Ended, Vec::new()),
        Err(e) => {
            return (
                TrySyncOutcome::Retry(e.retry_after_ms().unwrap_or(2_000)),
                Vec::new(),
            )
        }
    };
    if let Some(outcome) = classify_list_reply(&reply, "tests") {
        return (outcome, Vec::new());
    }
    let mut records = Vec::new();
    if let Some(arr) = reply
        .json()
        .and_then(|v| v.get("tests"))
        .and_then(Value::as_array)
    {
        for item in arr {
            let Some(obj) = item.as_object() else {
                continue;
            };
            let Some(id) = obj.get("id").and_then(Value::as_str) else {
                continue;
            };
            let Some(test) = obj.get("test").cloned() else {
                continue;
            };
            let name = obj.get("name").and_then(Value::as_str).map(String::from);
            let story_path = obj
                .get("story_path")
                .and_then(Value::as_str)
                .or_else(|| test.get("story_path").and_then(Value::as_str))
                .map(String::from);
            records.push(SavedTestRecord {
                id: id.to_string(),
                name,
                story_path,
                test,
            });
        }
    }
    (TrySyncOutcome::Ok, records)
}

/// Fetch approval requests posed by the Try page (`GET /v1/try/{try_id}/approvals`).
pub fn fetch_try_approvals(
    client: &RuntimeClient,
    try_id: &str,
) -> (TrySyncOutcome, Vec<ApprovalRequestRecord>) {
    let path = format!("/v1/try/{try_id}/approvals");
    let reply = match client.get_json(&path, None) {
        Ok(r) => r,
        Err(e) if e.exit_code() == 5 => return (TrySyncOutcome::Ended, Vec::new()),
        Err(e) => {
            return (
                TrySyncOutcome::Retry(e.retry_after_ms().unwrap_or(2_000)),
                Vec::new(),
            )
        }
    };
    if let Some(outcome) = classify_list_reply(&reply, "approvals") {
        return (outcome, Vec::new());
    }
    let mut records = Vec::new();
    if let Some(arr) = reply
        .json()
        .and_then(|v| v.get("approvals"))
        .and_then(Value::as_array)
    {
        for item in arr {
            let Some(obj) = item.as_object() else {
                continue;
            };
            let Some(id) = obj.get("id").and_then(Value::as_str) else {
                continue;
            };
            let Some(state) = obj.get("state").and_then(Value::as_str) else {
                continue;
            };
            let Some(prompt_path) = obj.get("prompt_path").and_then(Value::as_str) else {
                continue;
            };
            let Some(prose_sha256) = obj.get("prose_sha256").and_then(Value::as_str) else {
                continue;
            };
            records.push(ApprovalRequestRecord {
                id: id.to_string(),
                state: state.to_string(),
                prompt_path: prompt_path.to_string(),
                prose_sha256: prose_sha256.to_string(),
            });
        }
    }
    (TrySyncOutcome::Ok, records)
}

/// Deliver a terminal person's approval answer (`POST /v1/try/{try_id}/approvals/{approval_id}`).
pub fn post_try_approval_answer(
    client: &RuntimeClient,
    try_id: &str,
    approval_id: &str,
    state: &str,
) -> Result<TrySyncOutcome, String> {
    if !is_valid_approval_id(approval_id) {
        return Err(format!("Invalid approval id: {approval_id}"));
    }
    if !matches!(state, "done" | "declined") {
        return Err(format!("Invalid approval state: {state}"));
    }
    let path = format!("/v1/try/{try_id}/approvals/{approval_id}");
    let body = serde_json::json!({ "state": state });
    let reply = match client.post_json(&path, None, &body) {
        Ok(r) => r,
        Err(e) if e.exit_code() == 5 => return Ok(TrySyncOutcome::Ended),
        Err(e) => return Ok(TrySyncOutcome::Retry(e.retry_after_ms().unwrap_or(2_000))),
    };
    if matches!(reply.status(), 401 | 403 | 410) {
        return Ok(TrySyncOutcome::Ended);
    }
    if reply.status() == 409 {
        let msg = reply
            .json()
            .and_then(|v| v.get("error").and_then(|e| e.get("message")))
            .and_then(Value::as_str)
            .unwrap_or("already decided");
        return Err(format!(
            "Approval answer conflicts with the server decision: {}",
            clean_single_line(msg)
        ));
    }
    if (200..300).contains(&reply.status()) {
        return Ok(TrySyncOutcome::Ok);
    }
    Ok(TrySyncOutcome::Retry(try_retry_delay_ms(&reply)))
}

fn tries_journal_path(state_dir: &Path, try_id: &str, suffix: &str) -> PathBuf {
    state_dir
        .join("tries")
        .join(format!("{try_id}.{suffix}.json"))
}

fn read_journal_map(path: &Path) -> Map<String, Value> {
    fs::read_to_string(path)
        .ok()
        .and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
        .and_then(|v| v.as_object().cloned())
        .unwrap_or_default()
}

fn write_journal_map(path: &Path, map: &Map<String, Value>) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let serialized = serde_json::to_string_pretty(&Value::Object(map.clone())).unwrap_or_default();
    let _ = write_atomic(
        path,
        format!(
            "{serialized}
"
        )
        .as_bytes(),
    );
}

/// Deliver all locally journaled approval answers (`done`/`declined`) that have not yet been posted.
pub fn deliver_journaled_approval_answers(
    client: &RuntimeClient,
    state_dir: &Path,
    try_id: &str,
) -> Result<TrySyncOutcome, String> {
    let journal_path = tries_journal_path(state_dir, try_id, "approvals");
    let mut handled = read_journal_map(&journal_path);
    let mut dirty = false;
    let mut retry_ms: Option<u64> = None;
    let keys: Vec<String> = handled.keys().cloned().collect();
    for id in keys {
        let Some(rec) = handled.get(&id).and_then(Value::as_object) else {
            continue;
        };
        let posted = rec.get("posted").and_then(Value::as_bool).unwrap_or(false);
        let state = rec.get("state").and_then(Value::as_str).unwrap_or("");
        if posted || !matches!(state, "done" | "declined") || !is_valid_approval_id(&id) {
            continue;
        }
        match post_try_approval_answer(client, try_id, &id, state)? {
            TrySyncOutcome::Ended => {
                if dirty {
                    write_journal_map(&journal_path, &handled);
                }
                return Ok(TrySyncOutcome::Ended);
            }
            TrySyncOutcome::Ok => {
                if let Some(entry) = handled.get_mut(&id).and_then(Value::as_object_mut) {
                    entry.insert("posted".to_string(), Value::Bool(true));
                    entry.remove("retryAt");
                }
                dirty = true;
            }
            TrySyncOutcome::Retry(ms) => {
                let delay = ms.max(1_000);
                retry_ms = Some(retry_ms.map_or(delay, |prev| prev.min(delay)));
            }
            TrySyncOutcome::Missing => {
                let delay = 2_000;
                retry_ms = Some(retry_ms.map_or(delay, |prev| prev.min(delay)));
            }
        }
    }
    if dirty {
        write_journal_map(&journal_path, &handled);
    }
    Ok(match retry_ms {
        Some(ms) => TrySyncOutcome::Retry(ms),
        None => TrySyncOutcome::Ok,
    })
}

/// Non-blocking single sync pass for a Try session: reads `/tests`, reads `/approvals`,
/// records newly observed pending approvals (informing non-interactive callers), and
/// delivers any previously journaled approval decisions.
pub fn sync_try_session_once(
    client: &RuntimeClient,
    state_dir: &Path,
    try_id: &str,
    story_hint: &str,
) {
    let (tests_outcome, saved_tests) = fetch_try_saved_tests(client, try_id);
    if tests_outcome == TrySyncOutcome::Ok && !saved_tests.is_empty() {
        let tests_path = tries_journal_path(state_dir, try_id, "tests");
        let mut seen = read_journal_map(&tests_path);
        let mut dirty = false;
        for rec in &saved_tests {
            if seen.contains_key(&rec.id) {
                continue;
            }
            let label = rec
                .name
                .as_deref()
                .map(clean_single_line)
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| rec.id.clone());
            seen.insert(
                rec.id.clone(),
                serde_json::json!({
                    "at": now_epoch_secs(),
                    "name": label,
                    "story_path": rec.story_path,
                }),
            );
            dirty = true;
        }
        if dirty {
            write_journal_map(&tests_path, &seen);
        }
    }

    let (approvals_outcome, approvals) = fetch_try_approvals(client, try_id);
    if approvals_outcome == TrySyncOutcome::Ok {
        let journal_path = tries_journal_path(state_dir, try_id, "approvals");
        let mut handled = read_journal_map(&journal_path);
        let mut dirty = false;
        for req in &approvals {
            if req.state != "pending" {
                continue;
            }
            let already_posted = handled
                .get(&req.id)
                .and_then(|v| v.get("posted"))
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let already_decided = handled
                .get(&req.id)
                .and_then(|v| v.get("state"))
                .and_then(Value::as_str)
                .is_some();
            if already_posted || already_decided {
                continue;
            }
            let noticed = handled
                .get(&req.id)
                .and_then(|v| v.get("noticed"))
                .and_then(Value::as_bool)
                .unwrap_or(false);
            if !noticed {
                let asked = clean_single_line(&req.prompt_path);
                let _ = write_stdout_epipe_safe(&format!(
                    "The Try page asks to approve {asked}. A person answers it in a terminal: pdd {story_hint}
"
                ));
                handled.insert(req.id.clone(), serde_json::json!({ "noticed": true }));
                dirty = true;
            }
        }
        if dirty {
            write_journal_map(&journal_path, &handled);
        }
        let _ = deliver_journaled_approval_answers(client, state_dir, try_id);
    }
}
