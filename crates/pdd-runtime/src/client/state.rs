//! Persistent local runtime state: slots (`pdd jobs` / `PDD_MAX_JOBS`), saved batches,
//! repository Try records, and `.pdd/cache/test/` unchanged-pass cache & `--lf` failure tracking.

use crate::client::auth::{now_epoch_ms, now_epoch_secs, repo_state_key, sha256_hex};
use chrono::{DateTime, Utc};
use pdd_infra::fs_safe::write_atomic;
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use uuid::Uuid;

const PASS_CACHE_MAX_AGE_SECS: u64 = 7 * 86_400;
const DEFAULT_BATCH_RETENTION_DAYS: u64 = 14;
const LINT_CACHE_MAX_AGE_SECS: u64 = 10 * 60;
const SLOT_STALE_OWNER_MS: u64 = 60_000;
const SLOT_STALE_ACTIVE_MS: u64 = 30 * 60_000;
const EPOCH_MS_THRESHOLD: u64 = 10_000_000_000;

fn parse_timestamp_value_ms(v: &Value) -> Result<u64, String> {
    match v {
        Value::Number(n) => {
            if let Some(u) = n.as_u64() {
                Ok(u)
            } else if let Some(i) = n.as_i64() {
                if i >= 0 {
                    Ok(i as u64)
                } else {
                    Err(format!("negative timestamp: {i}"))
                }
            } else if let Some(f) = n.as_f64() {
                if f.is_finite() && f >= 0.0 {
                    Ok(f.trunc() as u64)
                } else {
                    Err(format!("invalid float timestamp: {f}"))
                }
            } else {
                Err("invalid numeric timestamp".to_string())
            }
        }
        Value::String(s) => {
            let trimmed = s.trim();
            if let Ok(dt) = DateTime::parse_from_rfc3339(trimmed) {
                Ok(dt.timestamp_millis().max(0) as u64)
            } else if let Ok(u) = trimmed.parse::<u64>() {
                Ok(u)
            } else {
                Err(format!("invalid timestamp string: {s:?}"))
            }
        }
        other => Err(format!("expected timestamp string or integer, got {other}")),
    }
}

fn parse_timestamp_value_secs(v: &Value) -> Result<u64, String> {
    match v {
        Value::Number(_) => {
            let raw = parse_timestamp_value_ms(v)?;
            Ok(if raw >= EPOCH_MS_THRESHOLD {
                raw / 1000
            } else {
                raw
            })
        }
        Value::String(s) => {
            let trimmed = s.trim();
            if let Ok(dt) = DateTime::parse_from_rfc3339(trimmed) {
                Ok(dt.timestamp().max(0) as u64)
            } else if let Ok(u) = trimmed.parse::<u64>() {
                Ok(if u >= EPOCH_MS_THRESHOLD { u / 1000 } else { u })
            } else {
                Err(format!("invalid timestamp string: {s:?}"))
            }
        }
        other => Err(format!("expected timestamp string or integer, got {other}")),
    }
}

fn de_epoch_ms<'de, D>(deserializer: D) -> Result<u64, D::Error>
where
    D: Deserializer<'de>,
{
    let v = Value::deserialize(deserializer)?;
    parse_timestamp_value_ms(&v).map_err(serde::de::Error::custom)
}

fn de_opt_epoch_ms<'de, D>(deserializer: D) -> Result<Option<u64>, D::Error>
where
    D: Deserializer<'de>,
{
    match Option::<Value>::deserialize(deserializer)? {
        None | Some(Value::Null) => Ok(None),
        Some(v) => parse_timestamp_value_ms(&v)
            .map(Some)
            .map_err(serde::de::Error::custom),
    }
}

fn de_epoch_secs<'de, D>(deserializer: D) -> Result<u64, D::Error>
where
    D: Deserializer<'de>,
{
    let v = Value::deserialize(deserializer)?;
    parse_timestamp_value_secs(&v).map_err(serde::de::Error::custom)
}

fn de_opt_epoch_secs<'de, D>(deserializer: D) -> Result<Option<u64>, D::Error>
where
    D: Deserializer<'de>,
{
    match Option::<Value>::deserialize(deserializer)? {
        None | Some(Value::Null) => Ok(None),
        Some(v) => parse_timestamp_value_secs(&v)
            .map(Some)
            .map_err(serde::de::Error::custom),
    }
}

/// Accept both Rust's `checks: [...]` array and Node `0.1.54`'s `checks: { passed, total }` summary object.
fn de_opt_checks_array<'de, D>(deserializer: D) -> Result<Option<Vec<Value>>, D::Error>
where
    D: Deserializer<'de>,
{
    match Option::<Value>::deserialize(deserializer)? {
        None | Some(Value::Null) | Some(Value::Object(_)) => Ok(None),
        Some(Value::Array(arr)) => Ok(Some(arr)),
        Some(other) => Err(serde::de::Error::custom(format!(
            "expected checks array or summary object, got {other}"
        ))),
    }
}

/// Accept both plain string `reason` and Node `0.1.54` structured `{ code, message }` reason objects.
fn de_opt_reason_string<'de, D>(deserializer: D) -> Result<Option<String>, D::Error>
where
    D: Deserializer<'de>,
{
    match Option::<Value>::deserialize(deserializer)? {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => Ok(Some(s)),
        Some(Value::Object(obj)) => Ok(obj
            .get("message")
            .or_else(|| obj.get("code"))
            .and_then(Value::as_str)
            .map(String::from)),
        Some(other) => Err(serde::de::Error::custom(format!(
            "expected reason string or object, got {other}"
        ))),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SlotRecord {
    pub id: String,
    pub state: String,
    pub pid: u32,
    pub kind: String,
    #[serde(deserialize_with = "de_epoch_ms")]
    pub started_at: u64,
    #[serde(
        default,
        deserialize_with = "de_opt_epoch_ms",
        skip_serializing_if = "Option::is_none"
    )]
    pub updated_at: Option<u64>,
    #[serde(default)]
    pub request_ids: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub batch: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub host: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct BatchRow {
    pub test: String,
    #[serde(default)]
    pub story: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub story_path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    pub state: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason_code: Option<String>,
    #[serde(
        default,
        deserialize_with = "de_opt_reason_string",
        skip_serializing_if = "Option::is_none"
    )]
    pub reason: Option<String>,
    #[serde(default)]
    pub request_ids: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub calls: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub accounting_complete: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seconds: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub report_url: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub engine_sha: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requested_model: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub failed_checks: Option<Vec<Value>>,
    #[serde(
        default,
        deserialize_with = "de_opt_checks_array",
        skip_serializing_if = "Option::is_none"
    )]
    pub checks: Option<Vec<Value>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub all_checks: Option<Vec<Value>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refusals: Option<Vec<Value>>,
    #[serde(
        default,
        deserialize_with = "de_opt_epoch_secs",
        skip_serializing_if = "Option::is_none"
    )]
    pub cached_at: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub draft: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub restarted_once: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cap: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dropped_clause_citations: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub clause_warnings: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub targeted_scenario: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sibling_covered_criteria: Option<Vec<Value>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reservation_reconciled: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub note: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub recovery_state: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub binding_plan: Option<Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BatchRecord {
    #[serde(default)]
    pub version: u32,
    pub batch: String,
    #[serde(default)]
    pub intent: String,
    #[serde(default)]
    pub root: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub origin: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub login: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_sha256: Option<String>,
    #[serde(
        default,
        deserialize_with = "de_opt_epoch_secs",
        skip_serializing_if = "Option::is_none"
    )]
    pub created_at: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_calls: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_total_calls: Option<u64>,
    #[serde(default)]
    pub no_restart_replacement: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub report_url: Option<String>,
    #[serde(default)]
    pub rows: Vec<BatchRow>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub check_plan: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub clauses: Option<Vec<Value>>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct RepoState {
    pub root: String,
    #[serde(default)]
    pub last_batch: Option<String>,
    #[serde(default)]
    pub tries: BTreeMap<String, Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub last_door: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub last_run: Option<Value>,
    #[serde(flatten)]
    pub extra: BTreeMap<String, Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachedPassEntry {
    pub test: String,
    pub story: String,
    pub source_sha256: String,
    pub origin: String,
    #[serde(default)]
    pub max_calls: Option<u64>,
    pub client_version: String,
    pub engine_sha: String,
    pub requested_model: String,
    #[serde(deserialize_with = "de_epoch_secs")]
    pub passed_at_secs: u64,
    pub anchor_token: String,
    pub row: BatchRow,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachedLintReceipt {
    pub key: String,
    pub source_sha256: String,
    pub engine_sha: Option<String>,
    pub report_url: Option<String>,
    #[serde(deserialize_with = "de_epoch_secs")]
    pub cached_at_secs: u64,
}

pub fn generate_batch_id() -> String {
    let ts = Utc::now().format("%Y%m%d-%H%M%S");
    let uid = Uuid::new_v4().simple().to_string();
    let suffix: String = uid
        .chars()
        .filter(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
        .take(4)
        .collect();
    format!("{ts}-{suffix}")
}

fn is_regular_non_symlink(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .map(|m| !m.file_type().is_symlink() && m.file_type().is_file())
        .unwrap_or(false)
}

fn ensure_pdd_gitignore(root: &Path) -> Result<(), String> {
    let pdd_dir = root.join(".pdd");
    if let Ok(meta) = fs::symlink_metadata(&pdd_dir) {
        if meta.file_type().is_symlink() {
            return Err(".pdd path is a symbolic link.".to_string());
        }
    }
    fs::create_dir_all(&pdd_dir).map_err(|e| format!("mkdir .pdd: {e}"))?;
    let gi = pdd_dir.join(".gitignore");
    if let Ok(meta) = fs::symlink_metadata(&gi) {
        if meta.file_type().is_symlink() {
            return Err(".pdd/.gitignore path is a symbolic link.".to_string());
        }
        return Ok(());
    }
    if let Ok(mut f) = OpenOptions::new().write(true).create_new(true).open(&gi) {
        let _ = f.write_all(b"*\n");
    }
    Ok(())
}

pub fn pid_is_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    #[cfg(unix)]
    {
        // SAFETY: `kill(pid, 0)` only checks process existence without delivering a signal.
        let rc = unsafe { libc::kill(pid as libc::pid_t, 0) };
        if rc == 0 {
            return true;
        }
        let err = std::io::Error::last_os_error();
        err.raw_os_error() == Some(libc::EPERM)
    }
    #[cfg(not(unix))]
    {
        let _ = pid;
        true
    }
}

pub fn list_all_slots(state_dir: &Path) -> Vec<(String, SlotRecord)> {
    let slots_root = state_dir.join("slots");
    let Ok(host_dirs) = fs::read_dir(&slots_root) else {
        return Vec::new();
    };
    let mut results = Vec::new();
    for host_ent in host_dirs.flatten() {
        let Ok(ft) = host_ent.file_type() else {
            continue;
        };
        if !ft.is_dir() || ft.is_symlink() {
            continue;
        }
        let encoded_host = host_ent.file_name().to_string_lossy().into_owned();
        let decoded_host = percent_encoding::percent_decode_str(&encoded_host)
            .decode_utf8_lossy()
            .into_owned();
        let Ok(files) = fs::read_dir(host_ent.path()) else {
            continue;
        };
        for file_ent in files.flatten() {
            let path = file_ent.path();
            if path.extension().and_then(|e| e.to_str()) != Some("json") {
                continue;
            }
            if !is_regular_non_symlink(&path) {
                continue;
            }
            let Ok(raw) = fs::read_to_string(&path) else {
                continue;
            };
            if let Ok(mut rec) = serde_json::from_str::<SlotRecord>(&raw) {
                if rec.host.is_none() {
                    rec.host = Some(decoded_host.clone());
                }
                results.push((decoded_host.clone(), rec));
            }
        }
    }
    results.sort_by_key(|a| a.1.started_at);
    results
}

pub struct SlotGuard {
    path: PathBuf,
    record: SlotRecord,
    keep_on_drop: bool,
}

impl SlotGuard {
    pub fn record_request_id(&mut self, request_id: &str) {
        if !self.record.request_ids.iter().any(|r| r == request_id) {
            self.record.request_ids.push(request_id.to_string());
        }
        self.record.updated_at = Some(now_epoch_ms());
        if let Ok(json) = serde_json::to_string_pretty(&self.record) {
            let _ = write_atomic(&self.path, json.as_bytes());
        }
    }

    pub fn keep_uncertain(&mut self) {
        self.keep_on_drop = true;
    }

    pub fn release(mut self) {
        self.keep_on_drop = false;
        let _ = fs::remove_file(&self.path);
    }
}

impl Drop for SlotGuard {
    fn drop(&mut self) {
        if !self.keep_on_drop {
            let _ = fs::remove_file(&self.path);
        }
    }
}

pub fn acquire_slot(
    state_dir: &Path,
    host_key: &str,
    kind: &str,
    batch: Option<&str>,
) -> Option<SlotGuard> {
    let dir = state_dir.join("slots").join(host_key);
    fs::create_dir_all(&dir).ok()?;
    let now = now_epoch_ms();
    // Clean expired dead-owner waiting tickets & very old active leases.
    if let Ok(entries) = fs::read_dir(&dir) {
        for ent in entries.flatten() {
            let p = ent.path();
            if !is_regular_non_symlink(&p) {
                continue;
            }
            if let Ok(raw) = fs::read_to_string(&p) {
                if let Ok(rec) = serde_json::from_str::<SlotRecord>(&raw) {
                    let ref_time = rec.updated_at.unwrap_or(rec.started_at);
                    let age = now.saturating_sub(ref_time);
                    let dead = !pid_is_alive(rec.pid);
                    if (rec.state == "waiting" && dead && age > SLOT_STALE_OWNER_MS)
                        || (rec.state == "active" && dead && age > SLOT_STALE_ACTIVE_MS)
                    {
                        let _ = fs::remove_file(&p);
                    }
                }
            }
        }
    }

    let id = format!("job-{kind}-{}", Uuid::new_v4().simple());
    let path = dir.join(format!("{id}.json"));
    let record = SlotRecord {
        id,
        state: "active".to_string(),
        pid: std::process::id(),
        kind: kind.to_string(),
        started_at: now,
        updated_at: Some(now),
        request_ids: Vec::new(),
        batch: batch.map(String::from),
        host: None,
    };
    let json = serde_json::to_string_pretty(&record).ok()?;
    write_atomic(&path, json.as_bytes()).ok()?;
    Some(SlotGuard {
        path,
        record,
        keep_on_drop: false,
    })
}

/// Batch directory retention window in days (`PDD_BATCH_RETENTION_DAYS`, default 14; 0 disables GC).
pub fn batch_retention_days(env: &BTreeMap<String, String>) -> u64 {
    let Some(raw) = env.get("PDD_BATCH_RETENTION_DAYS").map(|s| s.trim()) else {
        return DEFAULT_BATCH_RETENTION_DAYS;
    };
    if raw.is_empty() {
        return DEFAULT_BATCH_RETENTION_DAYS;
    }
    raw.parse::<u64>().unwrap_or(DEFAULT_BATCH_RETENTION_DAYS)
}

/// Remove completed local batch directories older than `PDD_BATCH_RETENTION_DAYS`.
pub fn prune_expired_batches(
    state_dir: &Path,
    env: &BTreeMap<String, String>,
    keep_batch: Option<&str>,
) {
    let days = batch_retention_days(env);
    if days == 0 {
        return;
    }
    let cutoff_secs = now_epoch_secs().saturating_sub(days.saturating_mul(86_400));
    let batches_dir = state_dir.join("batches");
    let Ok(entries) = fs::read_dir(&batches_dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if keep_batch.is_some_and(|k| k == name) {
            continue;
        }
        let dir = entry.path();
        if !dir.is_dir() {
            continue;
        }
        let batch_file = dir.join("batch.json");
        let Ok(meta) = fs::metadata(&batch_file) else {
            continue;
        };
        let modified_secs = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map(|d| d.as_secs())
            .unwrap_or(u64::MAX);
        if modified_secs >= cutoff_secs {
            continue;
        }
        let is_settled = fs::read_to_string(&batch_file)
            .ok()
            .and_then(|raw| serde_json::from_str::<BatchRecord>(&raw).ok())
            .is_some_and(|rec| {
                rec.rows.iter().all(|r| {
                    matches!(r.state.as_str(), "passed" | "failed" | "refused")
                        || r.reservation_reconciled
                            .as_ref()
                            .and_then(|v| v.get("cleared"))
                            .and_then(Value::as_bool)
                            == Some(true)
                })
            });
        if is_settled {
            let _ = fs::remove_dir_all(&dir);
        }
    }
}

pub fn save_batch(state_dir: &Path, record: &BatchRecord) -> Result<PathBuf, String> {
    let dir = state_dir.join("batches").join(&record.batch);
    fs::create_dir_all(&dir).map_err(|e| format!("mkdir batch dir: {e}"))?;
    let path = dir.join("batch.json");
    let json = serde_json::to_string_pretty(record).map_err(|e| e.to_string())?;
    write_atomic(&path, format!("{json}\n").as_bytes())?;
    Ok(path)
}

pub fn save_run_receipt(
    state_dir: &Path,
    batch_id: &str,
    request_id: &str,
    receipt: &Value,
) -> Result<PathBuf, String> {
    let dir = state_dir.join("batches").join(batch_id);
    fs::create_dir_all(&dir).map_err(|e| format!("mkdir batch dir: {e}"))?;
    let path = dir.join(format!("{request_id}.json"));
    let json = serde_json::to_string_pretty(receipt).map_err(|e| e.to_string())?;
    write_atomic(&path, format!("{json}\n").as_bytes())?;
    Ok(path)
}

pub fn load_run_receipt(state_dir: &Path, batch_id: &str, request_id: &str) -> Option<Value> {
    let path = state_dir
        .join("batches")
        .join(batch_id)
        .join(format!("{request_id}.json"));
    if !is_regular_non_symlink(&path) {
        return None;
    }
    let raw = fs::read_to_string(&path).ok()?;
    serde_json::from_str(&raw).ok()
}

pub fn save_batch_summary(
    state_dir: &Path,
    batch_id: &str,
    summary: &Value,
) -> Result<PathBuf, String> {
    let dir = state_dir.join("batches").join(batch_id);
    fs::create_dir_all(&dir).map_err(|e| format!("mkdir batch dir: {e}"))?;
    let path = dir.join("summary.json");
    let json = serde_json::to_string_pretty(summary).map_err(|e| e.to_string())?;
    write_atomic(&path, format!("{json}\n").as_bytes())?;
    Ok(path)
}

pub fn load_batch_summary(state_dir: &Path, batch_id: &str) -> Option<Value> {
    let path = state_dir
        .join("batches")
        .join(batch_id)
        .join("summary.json");
    if !is_regular_non_symlink(&path) {
        return None;
    }
    let raw = fs::read_to_string(&path).ok()?;
    serde_json::from_str(&raw).ok()
}

pub fn load_batch(state_dir: &Path, batch_id: &str) -> Result<BatchRecord, String> {
    let path = state_dir.join("batches").join(batch_id).join("batch.json");
    if !is_regular_non_symlink(&path) {
        return Err(format!("Saved batch \"{batch_id}\" was not found."));
    }
    let raw = fs::read_to_string(&path).map_err(|e| format!("read batch {batch_id}: {e}"))?;
    serde_json::from_str(&raw).map_err(|e| format!("malformed batch {batch_id}: {e}"))
}

pub fn list_repo_batches(state_dir: &Path, real_root: &Path) -> Vec<BatchRecord> {
    let batches_dir = state_dir.join("batches");
    let Ok(entries) = fs::read_dir(&batches_dir) else {
        return Vec::new();
    };
    let canon_root = fs::canonicalize(real_root).unwrap_or_else(|_| real_root.to_path_buf());
    let mut out = Vec::new();
    for ent in entries.flatten() {
        let bp = ent.path().join("batch.json");
        if !is_regular_non_symlink(&bp) {
            continue;
        }
        let Ok(raw) = fs::read_to_string(&bp) else {
            continue;
        };
        if let Ok(rec) = serde_json::from_str::<BatchRecord>(&raw) {
            let rec_root = fs::canonicalize(&rec.root).unwrap_or_else(|_| PathBuf::from(&rec.root));
            if rec_root == canon_root {
                out.push(rec);
            }
        }
    }
    out.sort_by(|a, b| a.batch.cmp(&b.batch));
    out
}

pub fn load_repo_state(state_dir: &Path, real_root: &Path) -> RepoState {
    let key = repo_state_key(real_root);
    let path = state_dir.join("repos").join(format!("{key}.json"));
    if is_regular_non_symlink(&path) {
        if let Ok(raw) = fs::read_to_string(&path) {
            if let Ok(st) = serde_json::from_str::<RepoState>(&raw) {
                return st;
            }
        }
    }
    RepoState {
        root: real_root.to_string_lossy().into_owned(),
        ..Default::default()
    }
}

pub fn save_repo_state(
    state_dir: &Path,
    real_root: &Path,
    state: &RepoState,
) -> Result<PathBuf, String> {
    let dir = state_dir.join("repos");
    fs::create_dir_all(&dir).map_err(|e| format!("mkdir repos dir: {e}"))?;
    let key = repo_state_key(real_root);
    let path = dir.join(format!("{key}.json"));
    let json = serde_json::to_string_pretty(state).map_err(|e| e.to_string())?;
    write_atomic(&path, format!("{json}\n").as_bytes())?;
    Ok(path)
}

fn ensure_cache_anchor(state_dir: &Path, real_root: &Path) -> Option<String> {
    let dir = state_dir.join("cache-anchors");
    fs::create_dir_all(&dir).ok()?;
    let key = repo_state_key(real_root);
    let path = dir.join(format!("{key}.json"));
    if is_regular_non_symlink(&path) {
        if let Ok(raw) = fs::read_to_string(&path) {
            if let Ok(val) = serde_json::from_str::<Value>(&raw) {
                if let Some(tok) = val.get("token").and_then(Value::as_str) {
                    if !tok.is_empty() {
                        return Some(tok.to_string());
                    }
                }
            }
        }
    }
    let token = Uuid::new_v4().to_string();
    let body = serde_json::json!({ "token": token });
    write_atomic(&path, body.to_string().as_bytes()).ok()?;
    Some(token)
}

pub fn ci_disables_cache(env: &BTreeMap<String, String>) -> bool {
    match env.get("CI").map(|s| s.trim().to_ascii_lowercase()) {
        None => false,
        Some(v) if v.is_empty() || v == "0" || v == "false" => false,
        Some(_) => true,
    }
}

pub fn cache_key_file(root: &Path, test_path: &str) -> PathBuf {
    let hash = sha256_hex(test_path.as_bytes());
    root.join(".pdd")
        .join("cache")
        .join("test")
        .join(format!("{}.json", &hash[..24]))
}

pub fn read_cached_pass(
    root: &Path,
    state_dir: &Path,
    test_path: &str,
    source_sha256: &str,
    origin: &str,
    max_calls: u64,
    client_version: &str,
) -> Option<CachedPassEntry> {
    read_cached_pass_checked(
        root,
        state_dir,
        test_path,
        source_sha256,
        origin,
        max_calls,
        client_version,
        None,
    )
}

/// Port of `runtime-client.mjs::passSatisfiesMaxCalls`.
/// Accepts a cached pass when the requested `--max-calls` cap is at least the number of calls
/// required by the saved passing row (or the saved entry's max_calls when call count is absent).
pub fn pass_satisfies_max_calls(
    saved_row: &BatchRow,
    cached_max_calls: u64,
    requested_max_calls: u64,
) -> bool {
    pass_satisfies_opt_max_calls(saved_row, Some(cached_max_calls), Some(requested_max_calls))
}

/// Port of `@promptdriven/runtime-client@1.2.2::passSatisfiesMaxCalls` (`#3746`):
/// When `requested_max_calls` is `None` (server-owned default), any valid saved pass satisfies it.
pub fn pass_satisfies_opt_max_calls(
    saved_row: &BatchRow,
    cached_max_calls: Option<u64>,
    requested_max_calls: Option<u64>,
) -> bool {
    let Some(req) = requested_max_calls.filter(|&n| n >= 1) else {
        return true;
    };
    let required = saved_row
        .calls
        .as_ref()
        .and_then(Value::as_u64)
        .or(cached_max_calls)
        .unwrap_or(0);
    req >= required
}

/// Validate cached pass identity (`engine_sha` & `requested_model`).
pub fn pass_identity_is_valid(
    cached_engine_sha: &str,
    cached_model: &str,
    current_engine_sha: Option<&str>,
) -> bool {
    let eng = cached_engine_sha.trim();
    let mdl = cached_model.trim();
    if eng.is_empty() || eng.eq_ignore_ascii_case("unknown") {
        return false;
    }
    if mdl.is_empty() || mdl.eq_ignore_ascii_case("unknown") {
        return false;
    }
    if let Some(cur) = current_engine_sha
        .map(str::trim)
        .filter(|s| !s.is_empty() && !s.eq_ignore_ascii_case("unknown"))
    {
        if cur != eng {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
pub fn read_cached_pass_checked(
    root: &Path,
    state_dir: &Path,
    test_path: &str,
    source_sha256: &str,
    origin: &str,
    max_calls: u64,
    client_version: &str,
    current_engine_sha: Option<&str>,
) -> Option<CachedPassEntry> {
    read_cached_pass_opt_checked(
        root,
        state_dir,
        test_path,
        source_sha256,
        origin,
        Some(max_calls),
        client_version,
        current_engine_sha,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn read_cached_pass_opt_checked(
    root: &Path,
    state_dir: &Path,
    test_path: &str,
    source_sha256: &str,
    origin: &str,
    max_calls: Option<u64>,
    client_version: &str,
    current_engine_sha: Option<&str>,
) -> Option<CachedPassEntry> {
    let anchor = ensure_cache_anchor(state_dir, root)?;
    let path = cache_key_file(root, test_path);
    if !is_regular_non_symlink(&path) {
        return None;
    }
    let raw = fs::read_to_string(&path).ok()?;
    let entry: CachedPassEntry = serde_json::from_str(&raw).ok()?;
    if entry.test != test_path
        || entry.source_sha256 != source_sha256
        || entry.origin != origin
        || entry.client_version != client_version
        || entry.anchor_token != anchor
    {
        return None;
    }
    if !pass_satisfies_opt_max_calls(&entry.row, entry.max_calls, max_calls) {
        return None;
    }
    if !pass_identity_is_valid(
        &entry.engine_sha,
        &entry.requested_model,
        current_engine_sha,
    ) {
        return None;
    }
    let age = now_epoch_secs().saturating_sub(entry.passed_at_secs);
    if age > PASS_CACHE_MAX_AGE_SECS {
        return None;
    }
    Some(entry)
}

pub fn write_cached_pass(
    root: &Path,
    state_dir: &Path,
    entry: &mut CachedPassEntry,
) -> Result<(), String> {
    ensure_pdd_gitignore(root)?;
    let Some(anchor) = ensure_cache_anchor(state_dir, root) else {
        return Ok(());
    };
    entry.anchor_token = anchor;
    let dir = root.join(".pdd").join("cache").join("test");
    fs::create_dir_all(&dir).map_err(|e| format!("mkdir cache: {e}"))?;
    let path = cache_key_file(root, &entry.test);
    let json = serde_json::to_string_pretty(entry).map_err(|e| e.to_string())?;
    write_atomic(&path, format!("{json}\n").as_bytes())
}

pub fn read_last_failed(root: &Path) -> Vec<String> {
    let path = root
        .join(".pdd")
        .join("cache")
        .join("test")
        .join("last-failed.json");
    if !is_regular_non_symlink(&path) {
        return Vec::new();
    }
    let Ok(raw) = fs::read_to_string(&path) else {
        return Vec::new();
    };
    serde_json::from_str::<Vec<String>>(&raw).unwrap_or_default()
}

pub fn write_last_failed(root: &Path, failed_tests: &[String]) -> Result<(), String> {
    ensure_pdd_gitignore(root)?;
    let dir = root.join(".pdd").join("cache").join("test");
    fs::create_dir_all(&dir).map_err(|e| format!("mkdir cache: {e}"))?;
    let path = dir.join("last-failed.json");
    let json = serde_json::to_string_pretty(failed_tests).map_err(|e| e.to_string())?;
    write_atomic(&path, format!("{json}\n").as_bytes())
}

pub fn clear_test_cache(root: &Path) -> Result<(), String> {
    let dir = root.join(".pdd").join("cache").join("test");
    if !dir.exists() {
        return Ok(());
    }
    let Ok(entries) = fs::read_dir(&dir) else {
        return Ok(());
    };
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        // Preserve in-progress marks per spec.
        if name.starts_with("in-progress-") {
            continue;
        }
        let p = ent.path();
        if is_regular_non_symlink(&p) {
            let _ = fs::remove_file(&p);
        }
    }
    Ok(())
}

pub fn read_cached_lint(state_dir: &Path, key: &str) -> Option<CachedLintReceipt> {
    let path = state_dir
        .join("lint-cache")
        .join(format!("{}.json", &sha256_hex(key.as_bytes())[..24]));
    if !is_regular_non_symlink(&path) {
        return None;
    }
    let raw = fs::read_to_string(&path).ok()?;
    let rec: CachedLintReceipt = serde_json::from_str(&raw).ok()?;
    if rec.key != key {
        return None;
    }
    if now_epoch_secs().saturating_sub(rec.cached_at_secs) > LINT_CACHE_MAX_AGE_SECS {
        return None;
    }
    Some(rec)
}

pub fn write_cached_lint(state_dir: &Path, rec: &CachedLintReceipt) {
    let dir = state_dir.join("lint-cache");
    if fs::create_dir_all(&dir).is_err() {
        return;
    }
    let path = dir.join(format!("{}.json", &sha256_hex(rec.key.as_bytes())[..24]));
    if let Ok(json) = serde_json::to_string_pretty(rec) {
        let _ = write_atomic(&path, json.as_bytes());
    }
}

pub fn build_door_record_path(state_dir: &Path, session_id: &str) -> PathBuf {
    state_dir
        .join("tries")
        .join(format!("{session_id}.door.json"))
}

pub fn save_door_record(
    state_dir: &Path,
    session_id: &str,
    descriptor: &Map<String, Value>,
) -> Result<PathBuf, String> {
    let dir = state_dir.join("tries");
    fs::create_dir_all(&dir).map_err(|e| format!("mkdir tries dir: {e}"))?;
    let path = build_door_record_path(state_dir, session_id);
    let json = serde_json::to_string_pretty(&Value::Object(descriptor.clone()))
        .map_err(|e| e.to_string())?;
    write_atomic(&path, format!("{json}\n").as_bytes())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&path, fs::Permissions::from_mode(0o600));
    }
    Ok(path)
}
