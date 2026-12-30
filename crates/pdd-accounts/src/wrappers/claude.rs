// Prompt: prompts/cli/pdd-claude.prompt.md

//! Dedicated PDD Claude launcher (`pdd-claude`).
//!
//! Keeps `~/.claude/settings.json` and `CLAUDE_CONFIG_DIR` untouched, passes PDD Cloud gateway
//! auth via a per-session `0600` `--settings` file, shares one PID-refcounted cloud lease
//! across concurrent windows, and unlinks + revokes cleanly on exit.

use super::claude_args::{
    extract_and_parse_user_claude_settings, inject_claude_settings_arg, inspect_claude_invocation,
    parse_claude_args, ExtractedClaudeSettings,
};
use super::session::{
    assert_safe_runtime_dir, is_auto_fail_open_lease_error, is_safe_readable_dir, metadata_uid,
    read_safe_json_regular_file, spawn_wrapped_binary, spawn_wrapped_binary_with_stdout,
    strip_pdd_env, write_misplaced_wrapper_flag_hint, HeartbeatConfig, HeartbeatHandle,
    WrapperInvocation, WrapperSignalGuard, DEFAULT_HEARTBEAT_INTERVAL_MS,
    MIN_REUSABLE_LEASE_REMAINING_MS,
};
use crate::cloud::classify::{is_local_reauth_unresolved, is_reauth_required_account};
use crate::cloud::client::release_cloud_lease;
use crate::cloud::state::{is_cloud_accounts_active, read_cloud_accounts_state};
use crate::config::claude_gateway::{
    build_claude_gateway_settings_overlay_with_options, is_stripped_claude_env_key,
    restore_local_claude_gateway_config,
};
use crate::config::wrapper_native_parity::{resolve_claude_launch_policy, ClaudeLaunchPolicyInput};
use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
use crate::core::types::{
    iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError,
};
use crate::leases::{
    extract_preferred_unavailable_fallback, format_paid_credits_launch_notice,
    format_preferred_unavailable_fallback_notice, is_paid_credits_lease_reply, lease_cloud_account,
    LeaseRequest, PreferredUnavailableFallback,
};
use crate::wrappers::session::signal_to_exit_code;
use pdd_infra::fs_safe::{
    create_private_dir_atomic, current_uid, open_options_nofollow, resolve_absolute,
    resolve_pdd_state_base, unlink_quiet, write_atomic_private,
};
use pdd_infra::redact::{redact_secrets, remember_secret};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{Read, Seek, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use uuid::Uuid;

pub(crate) const SHARED_CLAUDE_RUNTIME_VERSION: &str = "v2";
pub const CLAUDE_PRINT_IDLE_LEASE_GRACE_MS: i64 = 120_000;

pub const PDD_CLAUDE_HELP_TEXT: &str = "\
pdd claude — Launch Claude Code through your PDD Cloud account pool.

Usage:
  pdd claude [CLAUDE_ARGS...]
  pdd claude --account <label> [CLAUDE_ARGS...]
  pdd claude logout
  pdd claude --pdd-help

Behavior:
  - Leaves your personal ~/.claude login and stock `claude` untouched.
  - Keeps your chats, plugins, skills, hooks, CLAUDE.md, and MCP servers.
  - Injects a private 0600 temporary --settings file per session and deletes it on exit.
  - Shares one PDD Cloud lease across windows and auto-rotates on quota or auth limits
    (unless --account is set).
  - Stock --output-format json passes through byte-for-byte by default (set
    PDD_CLAUDE_INJECT_EFFORT_JSON=1 on -p/--print runs to opt into effort provenance).

Enroll with: pdd accounts add --provider claude  (alias: pdd-claude --account <label>)
";

pub fn build_pdd_claude_child_env(base_env: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    strip_pdd_env(base_env)
        .into_iter()
        .filter(|(key, _)| !is_stripped_claude_env_key(key))
        .collect()
}

pub fn resolve_claude_runtime_root(env: &BTreeMap<String, String>) -> PathBuf {
    if let Some(ov) = env
        .get("PDD_CLAUDE_RUNTIME_ROOT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return resolve_absolute(Path::new(ov));
    }
    resolve_pdd_state_base(env).join("claude-runtime")
}

pub fn shared_claude_runtime_dir(env: &BTreeMap<String, String>, uid: Option<u32>) -> PathBuf {
    let eff_uid = uid.unwrap_or_else(current_uid);
    resolve_claude_runtime_root(env).join(format!("pdd-claude-{eff_uid}"))
}

pub fn with_claude_runtime_lock<T, F>(runtime_dir: &Path, f: F) -> Result<T, CloudAccountsError>
where
    F: FnOnce() -> Result<T, CloudAccountsError>,
{
    assert_safe_runtime_dir(runtime_dir, true, None, "pdd-claude runtime")?;
    let opts =
        DirectoryLockOptions::standard(".lock", "runtime_lock_timeout", "pdd-claude runtime");
    with_directory_lock(runtime_dir, &opts, f)
}

fn check_shared_lease_file(path: &Path) -> Result<bool, CloudAccountsError> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => Err(CloudAccountsError::new(
            "Refusing symlink at the shared Claude lease path.",
            "symlink_refused",
        )),
        Ok(meta) if meta.is_file() && metadata_uid(&meta) == current_uid() => Ok(true),
        Ok(_) => Err(CloudAccountsError::new(
            "Refusing an unsafe shared Claude lease file.",
            "unsafe_runtime_dir",
        )),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(err) => Err(CloudAccountsError::new(err.to_string(), "io_error")),
    }
}

fn unlink_shared_lease(path: &Path) -> Result<(), CloudAccountsError> {
    if check_shared_lease_file(path)? {
        fs::remove_file(path)
            .map_err(|err| CloudAccountsError::new(err.to_string(), "io_error"))?;
    }
    Ok(())
}

fn existing_runtime_dir(path: &Path) -> Result<bool, CloudAccountsError> {
    match fs::symlink_metadata(path) {
        Ok(_) => assert_safe_runtime_dir(path, true, None, "pdd-claude runtime").map(|_| true),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(err) => Err(CloudAccountsError::new(err.to_string(), "io_error")),
    }
}

pub(crate) fn invalidate_shared_claude_lease(
    env: &BTreeMap<String, String>,
) -> Result<(), CloudAccountsError> {
    let shared = shared_claude_runtime_dir(env, None);
    if !existing_runtime_dir(&resolve_claude_runtime_root(env))? || !existing_runtime_dir(&shared)?
    {
        return Ok(());
    }
    with_claude_runtime_lock(&shared, || {
        let current = shared.join(SHARED_CLAUDE_RUNTIME_VERSION);
        let legacy_result = unlink_shared_lease(&shared.join("lease.json"));
        let current_result = existing_runtime_dir(&current).and_then(|exists| {
            if exists {
                unlink_shared_lease(&current.join("lease.json"))
            } else {
                Ok(())
            }
        });
        legacy_result.and(current_result)
    })
}

fn open_holder_lock(path: &Path) -> std::io::Result<File> {
    let mut options = OpenOptions::new();
    options.read(true).write(true);
    open_options_nofollow(&mut options).open(path)
}

fn holder_lock_is_held(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .is_ok_and(|meta| meta.is_file() && metadata_uid(&meta) == current_uid())
        && open_holder_lock(path)
            .is_ok_and(|file| matches!(file.try_lock(), Err(TryLockError::WouldBlock)))
}

pub(crate) fn live_claude_holders(
    pids_dir: &Path,
    sweep: bool,
) -> BTreeMap<u32, Map<String, Value>> {
    let uid = Some(current_uid());
    if !is_safe_readable_dir(pids_dir, uid) {
        return BTreeMap::new();
    }
    let Ok(entries) = fs::read_dir(pids_dir) else {
        return BTreeMap::new();
    };
    let pids: BTreeSet<u32> = entries
        .flatten()
        .filter_map(|entry| {
            let name = entry.file_name();
            let name = name.to_str()?;
            let number = name.strip_suffix(".lock").unwrap_or(name);
            let pid = number.parse::<u32>().ok()?;
            (pid > 0 && pid.to_string() == number).then_some(pid)
        })
        .collect();
    let mut holders = BTreeMap::new();
    for pid in pids {
        let record = pids_dir.join(pid.to_string());
        let lock = record.with_extension("lock");
        if let Some(meta) =
            read_safe_json_regular_file(&record, uid).filter(|_| holder_lock_is_held(&lock))
        {
            holders.insert(pid, meta);
        } else if sweep {
            unlink_quiet(&record);
            unlink_quiet(&lock);
        }
    }
    holders
}

fn has_live_claude_holder(holders: &BTreeMap<u32, Map<String, Value>>, lease_id: &str) -> bool {
    holders
        .values()
        .any(|entry| entry.get("lease_id").and_then(Value::as_str) == Some(lease_id))
}

fn sweep_stale_session_files(sessions_dir: &Path, holders: &BTreeMap<u32, Map<String, Value>>) {
    let files: BTreeSet<_> = holders
        .values()
        .filter_map(|entry| entry.get("settings_file").and_then(Value::as_str))
        .collect();
    let Ok(entries) = fs::read_dir(sessions_dir) else {
        return;
    };
    for entry in entries.flatten() {
        if !entry
            .file_name()
            .to_str()
            .is_some_and(|name| files.contains(name))
        {
            unlink_quiet(&entry.path());
        }
    }
}

fn has_active_idle_grace(meta: &Map<String, Value>, now_ms: i64) -> bool {
    meta.get("idle_grace_until")
        .and_then(Value::as_str)
        .and_then(parse_iso_to_epoch_ms)
        .is_some_and(|until| until > now_ms)
}

/// Sweeps dead legacy v1 files under `pdd-claude-<uid>/{pids,sessions,lease.json}` alongside `v2/`,
/// while preserving any live legacy holder still running across an upgrade.
fn sweep_legacy_claude_runtime_root(shared: &Path) {
    let uid = Some(current_uid());
    let legacy_pids_dir = shared.join("pids");
    let legacy_sessions_dir = shared.join("sessions");
    let legacy_lease_path = shared.join("lease.json");

    let mut live_legacy_pids: BTreeSet<u32> = BTreeSet::new();
    let mut live_legacy_settings: BTreeSet<String> = BTreeSet::new();
    let mut dead_legacy_settings: BTreeSet<String> = BTreeSet::new();

    if is_safe_readable_dir(&legacy_pids_dir, uid) {
        if let Ok(entries) = fs::read_dir(&legacy_pids_dir) {
            let pids: BTreeSet<u32> = entries
                .flatten()
                .filter_map(|entry| {
                    let name = entry.file_name();
                    let name = name.to_str()?;
                    let number = name.strip_suffix(".lock").unwrap_or(name);
                    let pid = number.parse::<u32>().ok()?;
                    (pid > 0 && pid.to_string() == number).then_some(pid)
                })
                .collect();
            for pid in pids {
                let record = legacy_pids_dir.join(pid.to_string());
                let lock = record.with_extension("lock");
                let lock_exists = fs::symlink_metadata(&lock).is_ok();
                let alive = if lock_exists {
                    holder_lock_is_held(&lock)
                } else {
                    super::session::default_is_pid_alive(pid)
                };
                if alive {
                    live_legacy_pids.insert(pid);
                    if let Some(meta) = read_safe_json_regular_file(&record, uid) {
                        if let Some(sf) = meta.get("settings_file").and_then(Value::as_str) {
                            live_legacy_settings.insert(sf.to_string());
                        }
                    }
                } else {
                    if let Some(meta) = read_safe_json_regular_file(&record, uid) {
                        if let Some(sf) = meta.get("settings_file").and_then(Value::as_str) {
                            dead_legacy_settings.insert(sf.to_string());
                        }
                    }
                    unlink_quiet(&record);
                    unlink_quiet(&lock);
                }
            }
        }
    }

    if is_safe_readable_dir(&legacy_sessions_dir, uid) {
        if let Ok(entries) = fs::read_dir(&legacy_sessions_dir) {
            for entry in entries.flatten() {
                let name = entry.file_name().to_string_lossy().into_owned();
                if live_legacy_settings.contains(&name) {
                    continue;
                }
                let referenced_dead = dead_legacy_settings.contains(&name);
                let parsed_dead_pid = name
                    .strip_prefix("settings-")
                    .and_then(|rest| rest.split('-').next())
                    .and_then(|p| p.parse::<u32>().ok())
                    .is_some_and(|pid| {
                        pid > 0
                            && !live_legacy_pids.contains(&pid)
                            && !super::session::default_is_pid_alive(pid)
                    });
                if referenced_dead || parsed_dead_pid {
                    unlink_quiet(&entry.path());
                }
            }
        }
    }

    if live_legacy_pids.is_empty() {
        let _ = unlink_shared_lease(&legacy_lease_path);
    }
}

fn is_reusable_claude_lease(meta: &Map<String, Value>, now_ms: i64) -> bool {
    if meta.get("auto_rotate").and_then(Value::as_bool) != Some(true) {
        return false;
    }
    if !meta
        .get("lease_id")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
    {
        return false;
    }
    let token = meta
        .get("claude_oauth_token")
        .or_else(|| meta.get("gateway_bearer_token"))
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if token.is_empty() {
        return false;
    }
    let Some(exp_ms) = meta
        .get("expires_at")
        .and_then(Value::as_str)
        .and_then(parse_iso_to_epoch_ms)
    else {
        return false;
    };
    exp_ms - now_ms > MIN_REUSABLE_LEASE_REMAINING_MS
}

fn write_session_settings_file(
    sessions_dir: &Path,
    pid: u32,
    lease: &Value,
    env: &BTreeMap<String, String>,
    user_settings: Option<&Map<String, Value>>,
    has_bare_flag: bool,
    allow_herdr_resume: bool,
) -> Result<(PathBuf, BTreeMap<String, String>), CloudAccountsError> {
    assert_safe_runtime_dir(sessions_dir, false, None, "pdd-claude sessions")?;
    let built = build_claude_gateway_settings_overlay_with_options(
        lease,
        env,
        user_settings,
        has_bare_flag,
    )?;
    let unique = &Uuid::new_v4().simple().to_string()[..12];
    let mut settings = built.settings().clone();
    if allow_herdr_resume && super::herdr::Pane::from_env(env).is_some() {
        super::herdr_socket::append_hook(&mut settings, "claude");
    }
    let settings_path = sessions_dir.join(format!("settings-{pid}-{unique}.json"));
    let text = format!(
        "{}\n",
        serde_json::to_string_pretty(&settings).unwrap_or_else(|_| "{}".to_string())
    );
    write_atomic_private(&settings_path, text.as_bytes(), 0o700, 0o600)
        .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
    let mut bare_env = BTreeMap::new();
    if has_bare_flag {
        if let Some(env_obj) = built.settings().get("env").and_then(Value::as_object) {
            for (k, v) in env_obj {
                if let Some(val) = v.as_str() {
                    // Vars neutralized to "" in the JSON settings overlay are already scrubbed from
                    // child_env by build_pdd_claude_child_env; omit empty strings so process.env
                    // never gets e.g. CLAUDE_CODE_API_KEY_FILE_DESCRIPTOR="".
                    if !val.is_empty() {
                        bare_env.insert(k.clone(), val.to_string());
                    }
                }
            }
        }
    }
    Ok((settings_path, bare_env))
}

fn normalize_claude_lease_record(reply: &Value, now_ms: i64) -> Result<Value, CloudAccountsError> {
    let lease = reply.get("lease").unwrap_or(&Value::Null);
    let token = lease
        .get("claude_oauth_token")
        .or_else(|| lease.get("gateway_bearer_token"))
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("")
        .to_string();
    if token.is_empty() {
        return Err(CloudAccountsError::new(
            "PDD Cloud Claude lease did not include a gateway grant token.",
            "invalid_lease",
        ));
    }
    remember_secret(&token);
    let now_iso = iso_from_epoch_ms(now_ms);
    let mut rec = json!({
        "lease_id": lease.get("lease_id").and_then(Value::as_str),
        "account_id": reply.pointer("/account/account_id").and_then(Value::as_str),
        "label": reply.pointer("/account/label").and_then(Value::as_str),
        "delivery_mode": lease.get("delivery_mode").and_then(Value::as_str).unwrap_or("gateway_grant"),
        "anthropic_base_url": lease.get("anthropic_base_url").and_then(Value::as_str),
        "gateway_api_base_url": lease.get("gateway_api_base_url").and_then(Value::as_str),
        "gateway_gb_base_url": lease.get("gateway_gb_base_url").and_then(Value::as_str),
        "rate_limit_tier": lease
            .get("rate_limit_tier")
            .or_else(|| reply.pointer("/account/rate_limit_tier"))
            .and_then(Value::as_str),
        "is_owner": reply.pointer("/account/is_owner").and_then(Value::as_bool),
        "owner_login": reply.pointer("/account/owner_login").and_then(Value::as_str),
        "claude_oauth_token": token,
        "gateway_bearer_token": token,
        "expires_at": lease.get("expires_at").and_then(Value::as_str),
        "auto_rotate": lease.get("auto_rotate").and_then(Value::as_bool) != Some(false),
        "created_at": now_iso,
        "last_heartbeat_at": now_iso,
    });
    if is_paid_credits_lease_reply(reply) {
        if let Some(obj) = rec.as_object_mut() {
            obj.insert(
                "billing_mode".to_string(),
                Value::String("paid_credits".to_string()),
            );
        }
    }
    Ok(rec)
}

fn assert_claude_account_not_reauth(
    account: Option<&Value>,
    fallback_label: Option<&str>,
) -> Result<(), CloudAccountsError> {
    let Some(acc) = account else {
        return Ok(());
    };
    if !is_reauth_required_account(acc) {
        return Ok(());
    }
    let label = acc
        .get("label")
        .and_then(Value::as_str)
        .or(fallback_label)
        .unwrap_or("your Claude account");
    Err(CloudAccountsError::new(
        format!(
            "PDD Cloud Claude account \"{label}\" requires re-authentication. Run `pdd accounts add --provider claude --label {label}` or pick another account."
        ),
        "reauth_required",
    )
    .with_exit_code(1))
}

#[derive(Debug)]
struct ClaudeHolderLock(File);

impl Drop for ClaudeHolderLock {
    fn drop(&mut self) {
        // Unlock on an orderly drop even if a concurrent Unix fork briefly inherited the handle.
        let _ = self.0.unlock();
    }
}

#[derive(Debug, Clone)]
pub struct ClaudeRuntimeSession {
    pinned: bool,
    runtime_dir: PathBuf,
    lease_path: PathBuf,
    settings_path: PathBuf,
    pid: u32,
    reused: bool,
    lease_id: Option<String>,
    label: Option<String>,
    is_paid_credits: bool,
    preferred_unavailable_fallback: Option<PreferredUnavailableFallback>,
    bare_env: BTreeMap<String, String>,
    // The OS drops the lock even on SIGKILL. A reused PID cannot inherit it.
    holder_lock: Option<Arc<ClaudeHolderLock>>,
}

impl ClaudeRuntimeSession {
    pub fn pinned(&self) -> bool {
        self.pinned
    }

    pub fn runtime_dir(&self) -> &Path {
        &self.runtime_dir
    }

    pub fn settings_path(&self) -> &Path {
        &self.settings_path
    }

    pub fn reused(&self) -> bool {
        self.reused
    }

    pub fn lease_id(&self) -> Option<&str> {
        self.lease_id.as_deref()
    }

    pub fn label(&self) -> Option<&str> {
        self.label.as_deref()
    }

    pub fn is_paid_credits(&self) -> bool {
        self.is_paid_credits
    }

    pub fn preferred_unavailable_fallback(&self) -> Option<&PreferredUnavailableFallback> {
        self.preferred_unavailable_fallback.as_ref()
    }
}

pub fn acquire_shared_claude_session(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    pid: u32,
    user_settings: Option<&Map<String, Value>>,
) -> Result<ClaudeRuntimeSession, CloudAccountsError> {
    acquire_shared_claude_session_with_options(cwd, env, pid, user_settings, None, false, true)
}

fn acquire_shared_claude_session_with_options(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    pid: u32,
    user_settings: Option<&Map<String, Value>>,
    allow_paid_credits: Option<bool>,
    has_bare_flag: bool,
    allow_herdr_resume: bool,
) -> Result<ClaudeRuntimeSession, CloudAccountsError> {
    let now_ms = now_epoch_ms();
    let runtime_root = resolve_claude_runtime_root(env);
    assert_safe_runtime_dir(&runtime_root, true, None, "pdd-claude runtime")?;
    let shared = shared_claude_runtime_dir(env, None);
    let runtime_dir = shared.join(SHARED_CLAUDE_RUNTIME_VERSION);
    let pids_dir = runtime_dir.join("pids");
    let sessions_dir = runtime_dir.join("sessions");
    let lease_path = runtime_dir.join("lease.json");

    let _ = restore_local_claude_gateway_config(env, None, false);

    with_claude_runtime_lock(&shared, || {
        assert_safe_runtime_dir(&runtime_dir, false, None, "pdd-claude runtime")?;
        assert_safe_runtime_dir(&pids_dir, false, None, "pdd-claude pids")?;
        assert_safe_runtime_dir(&sessions_dir, false, None, "pdd-claude sessions")?;
        sweep_legacy_claude_runtime_root(&shared);
        let holders = live_claude_holders(&pids_dir, true);
        sweep_stale_session_files(&sessions_dir, &holders);

        let exists = check_shared_lease_file(&lease_path)?;
        let existing = read_safe_json_regular_file(&lease_path, Some(current_uid()));
        let saved = read_cloud_accounts_state(env);
        let selected = saved.active_for("claude");
        let selected_id = selected
            .and_then(|a| a.get("account_id"))
            .and_then(Value::as_str);
        let stale = existing.as_ref().is_none_or(|meta| {
            let Some(lease_id) = meta.get("lease_id").and_then(Value::as_str) else {
                return true;
            };
            let Some(account_id) = meta.get("account_id").and_then(Value::as_str) else {
                return true;
            };
            let selection_changed = selected_id.is_some()
                && meta
                    .get("selected_account_id")
                    .is_some_and(|previous| previous.as_str() != selected_id);
            let selected_seat_unusable = selected_id == Some(account_id)
                && selected.is_some_and(|seat| {
                    matches!(
                        seat.get("state").and_then(Value::as_str),
                        Some("paused" | "removed" | "revoked")
                    ) || is_reauth_required_account(&Value::Object(seat.clone()))
                });
            let refreshed_at = selected
                .filter(|_| selected_id == Some(account_id))
                .and_then(|seat| seat.get("last_refresh_at"))
                .and_then(Value::as_str);
            selection_changed
                || selected_seat_unusable
                || is_local_reauth_unresolved(Some(account_id), refreshed_at, Some(saved.reauth()))
                || !(has_live_claude_holder(&holders, lease_id)
                    || has_active_idle_grace(meta, now_ms))
        });
        if exists && stale {
            unlink_shared_lease(&lease_path)?;
        }
        let (lease_val, reused, preferred_unavailable_fallback) = match existing {
            Some(ref meta)
                if !stale
                    && is_reusable_claude_lease(meta, now_ms)
                    && !(allow_paid_credits == Some(false)
                        && meta.get("billing_mode").and_then(Value::as_str)
                            == Some("paid_credits")) =>
            {
                if let Some(t) = meta.get("claude_oauth_token").and_then(Value::as_str) {
                    remember_secret(t);
                }
                if let Some(t) = meta.get("gateway_bearer_token").and_then(Value::as_str) {
                    remember_secret(t);
                }
                let mut reused_meta = meta.clone();
                if reused_meta
                    .get("idle_grace_until")
                    .is_some_and(|v| !v.is_null())
                {
                    // Clear idle grace while held so an abrupt crash cannot reuse as clean grace.
                    reused_meta.insert("idle_grace_until".to_string(), Value::Null);
                    let meta_text = format!(
                        "{}\n",
                        serde_json::to_string_pretty(&Value::Object(reused_meta.clone()))
                            .unwrap_or_else(|_| "{}".to_string())
                    );
                    let _ = write_atomic_private(&lease_path, meta_text.as_bytes(), 0o700, 0o600);
                }
                (Value::Object(reused_meta), true, None)
            }
            _ => {
                let mut req = LeaseRequest::for_provider("claude");
                req.holder_id = "pdd-claude-shared-v2";
                req.auto_rotate = Some(true);
                req.allow_paid_credits = allow_paid_credits;
                req.update_state = false;
                req.now_ms = Some(now_ms);
                let reply = lease_cloud_account(&req, cwd, env)?;
                if reply.get("state").and_then(Value::as_str) == Some("reauth_required")
                    || reply.get("account").is_some_and(is_reauth_required_account)
                {
                    let fallback = json!({
                        "state": "reauth_required",
                        "label": reply.get("label").and_then(Value::as_str),
                    });
                    assert_claude_account_not_reauth(
                        reply.get("account").or(Some(&fallback)),
                        None,
                    )?;
                }
                if reply.get("state").and_then(Value::as_str) != Some("leased")
                    || reply.get("lease").is_none()
                {
                    let wake = reply
                        .get("wake_at")
                        .and_then(Value::as_str)
                        .map(|w| format!(" Next ready at {w}."))
                        .unwrap_or_default();
                    let st = reply
                        .get("state")
                        .and_then(Value::as_str)
                        .unwrap_or("unavailable");
                    return Err(CloudAccountsError::new(
                        format!(
                            "No ready PDD Cloud Claude account is available ({st}).{wake} Run `pdd accounts list` to inspect your pool."
                        ),
                        "no_ready_account",
                    )
                    .with_exit_code(1));
                }
                assert_claude_account_not_reauth(reply.get("account"), None)?;
                let mut meta_val = normalize_claude_lease_record(&reply, now_ms)?;
                meta_val["selected_account_id"] = json!(selected_id);
                build_claude_gateway_settings_overlay_with_options(
                    &meta_val,
                    env,
                    user_settings,
                    has_bare_flag,
                )?;
                let meta_text = format!(
                    "{}\n",
                    serde_json::to_string_pretty(&meta_val).unwrap_or_else(|_| "{}".to_string())
                );
                write_atomic_private(&lease_path, meta_text.as_bytes(), 0o700, 0o600)
                    .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
                let fallback = extract_preferred_unavailable_fallback(&reply);
                (meta_val, false, fallback)
            }
        };

        let (settings_path, bare_env) = write_session_settings_file(
            &sessions_dir,
            pid,
            &lease_val,
            env,
            user_settings,
            has_bare_flag,
            allow_herdr_resume,
        )?;
        let pid_path = pids_dir.join(pid.to_string());
        let lock_path = pid_path.with_extension("lock");
        let herdr_pane = allow_herdr_resume
            .then(|| {
                super::session::get_env_key(env, "HERDR_PANE_ID")
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
            })
            .flatten();
        let mut pid_rec = json!({
            "pid": pid,
            "startedAt": now_ms,
            "lease_id": lease_val["lease_id"],
            "settings_file": settings_path.file_name().and_then(|name| name.to_str()),
        });
        if let Some(pane_id) = herdr_pane {
            pid_rec["herdr_pane_id"] = Value::String(pane_id.to_string());
        }
        let pid_text = format!("{pid_rec}\n");
        let holder_lock = (|| {
            write_atomic_private(&lock_path, b"", 0o700, 0o600)
                .map_err(|err| CloudAccountsError::new(err, "io_error"))?;
            let lock = open_holder_lock(&lock_path)
                .and_then(|file| {
                    file.lock()?;
                    Ok(file)
                })
                .map_err(|err| CloudAccountsError::new(err.to_string(), "io_error"))?;
            write_atomic_private(&pid_path, pid_text.as_bytes(), 0o700, 0o600)
                .map_err(|err| CloudAccountsError::new(err, "io_error"))?;
            Ok::<_, CloudAccountsError>(lock)
        })()
        .inspect_err(|_| {
            unlink_quiet(&settings_path);
            unlink_quiet(&lock_path);
        })?;

        Ok(ClaudeRuntimeSession {
            pinned: false,
            runtime_dir: runtime_dir.clone(),
            lease_path: lease_path.clone(),
            settings_path,
            pid,
            reused,
            lease_id: lease_val
                .get("lease_id")
                .and_then(Value::as_str)
                .map(String::from),
            label: lease_val
                .get("label")
                .or_else(|| lease_val.get("account_id"))
                .and_then(Value::as_str)
                .map(String::from),
            is_paid_credits: lease_val.get("billing_mode").and_then(Value::as_str)
                == Some("paid_credits"),
            preferred_unavailable_fallback,
            bare_env,
            holder_lock: Some(Arc::new(ClaudeHolderLock(holder_lock))),
        })
    })
}

pub fn release_shared_claude_session(
    session: &ClaudeRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Option<String>, CloudAccountsError> {
    release_shared_claude_session_with_options(session, cwd, env, false)
}

pub fn release_shared_claude_session_with_options(
    session: &ClaudeRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    keep_idle_grace: bool,
) -> Result<Option<String>, CloudAccountsError> {
    // SEC-7: Always unlink the 0600 session settings token file FIRST before any directory check
    // or lock acquisition so a failed safety check can never leave token material on disk.
    unlink_quiet(&session.settings_path);
    let shared = session
        .runtime_dir
        .parent()
        .expect("shared Claude runtime parent");
    let root = shared.parent().expect("Claude runtime root");
    assert_safe_runtime_dir(root, true, None, "pdd-claude runtime")?;
    let pids_dir = session.runtime_dir.join("pids");
    let sessions_dir = session.runtime_dir.join("sessions");
    let lease_path = &session.lease_path;

    with_claude_runtime_lock(shared, || {
        assert_safe_runtime_dir(&session.runtime_dir, false, None, "pdd-claude runtime")?;
        assert_safe_runtime_dir(&pids_dir, false, None, "pdd-claude pids")?;
        assert_safe_runtime_dir(&sessions_dir, false, None, "pdd-claude sessions")?;
        let pid_path = pids_dir.join(session.pid.to_string());
        if read_safe_json_regular_file(&pid_path, Some(current_uid())).is_some_and(|entry| {
            entry.get("settings_file").and_then(Value::as_str)
                == session
                    .settings_path
                    .file_name()
                    .and_then(|name| name.to_str())
        }) {
            if let Some(lock) = &session.holder_lock {
                let _ = lock.0.unlock();
            }
            unlink_quiet(&pid_path);
            unlink_quiet(&pid_path.with_extension("lock"));
        }
        let remaining = live_claude_holders(&pids_dir, true);
        sweep_stale_session_files(&sessions_dir, &remaining);
        let Some(lease_id) = session.lease_id.as_deref() else {
            return Ok(None);
        };
        if has_live_claude_holder(&remaining, lease_id) {
            return Ok(None);
        }
        let now_ms = now_epoch_ms();
        let current_meta = read_safe_json_regular_file(lease_path, Some(current_uid()));
        if keep_idle_grace {
            if let Some(mut meta) = current_meta.clone().filter(|meta| {
                meta.get("lease_id").and_then(Value::as_str) == Some(lease_id)
                    && is_reusable_claude_lease(meta, now_ms)
            }) {
                meta.insert(
                    "idle_grace_until".to_string(),
                    Value::String(iso_from_epoch_ms(now_ms + CLAUDE_PRINT_IDLE_LEASE_GRACE_MS)),
                );
                let text = format!(
                    "{}\n",
                    serde_json::to_string_pretty(&Value::Object(meta))
                        .unwrap_or_else(|_| "{}".to_string())
                );
                write_atomic_private(lease_path, text.as_bytes(), 0o700, 0o600)
                    .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
                return Ok(None);
            }
        }
        if current_meta
            .is_some_and(|meta| meta.get("lease_id").and_then(Value::as_str) == Some(lease_id))
        {
            unlink_shared_lease(lease_path)?;
        }
        let _ = release_cloud_lease(lease_id, cwd, env, 2500);
        Ok(Some(lease_id.to_string()))
    })
}

pub fn acquire_pinned_claude_session(
    preferred_account: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    pid: u32,
    user_settings: Option<&Map<String, Value>>,
) -> Result<ClaudeRuntimeSession, CloudAccountsError> {
    acquire_pinned_claude_session_with_options(
        preferred_account,
        cwd,
        env,
        pid,
        user_settings,
        None,
        false,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
fn acquire_pinned_claude_session_with_options(
    preferred_account: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    pid: u32,
    user_settings: Option<&Map<String, Value>>,
    allow_paid_credits: Option<bool>,
    has_bare_flag: bool,
    allow_herdr_resume: bool,
) -> Result<ClaudeRuntimeSession, CloudAccountsError> {
    let now_ms = now_epoch_ms();
    let runtime_root = resolve_claude_runtime_root(env);
    assert_safe_runtime_dir(&runtime_root, true, None, "pdd-claude runtime")?;
    let unique = &Uuid::new_v4().simple().to_string()[..12];
    let runtime_dir = runtime_root.join(format!("pdd-claude-pin-{unique}"));
    create_private_dir_atomic(&runtime_dir, false).map_err(|e| {
        CloudAccountsError::new(format!("mkdir {}: {e}", runtime_dir.display()), "io_error")
    })?;

    let _ = restore_local_claude_gateway_config(env, None, false);

    let res = (|| -> Result<ClaudeRuntimeSession, CloudAccountsError> {
        let holder = format!("pdd-claude-pin-{pid}");
        let mut req = LeaseRequest::pinned("claude", preferred_account);
        req.holder_id = &holder;
        req.allow_paid_credits = allow_paid_credits;
        req.now_ms = Some(now_ms);
        let reply = lease_cloud_account(&req, cwd, env)?;

        if reply.get("state").and_then(Value::as_str) == Some("reauth_required")
            || reply.get("account").is_some_and(is_reauth_required_account)
        {
            let fallback = json!({ "state": "reauth_required", "label": preferred_account });
            assert_claude_account_not_reauth(
                reply.get("account").or(Some(&fallback)),
                Some(preferred_account),
            )?;
        }
        if reply.get("state").and_then(Value::as_str) != Some("leased")
            || reply.get("lease").is_none()
        {
            let wake = reply
                .get("wake_at")
                .and_then(Value::as_str)
                .map(|w| format!(" Next ready at {w}."))
                .unwrap_or_default();
            let st = reply
                .get("state")
                .and_then(Value::as_str)
                .unwrap_or("unavailable");
            return Err(CloudAccountsError::new(
                format!(
                    "Could not lease PDD Cloud Claude account \"{preferred_account}\" ({st}).{wake} Run `pdd accounts list` to inspect your pool."
                ),
                "no_ready_account",
            )
            .with_exit_code(1));
        }
        assert_claude_account_not_reauth(reply.get("account"), Some(preferred_account))?;
        let mut lease_meta = normalize_claude_lease_record(&reply, now_ms)?;
        if let Some(obj) = lease_meta.as_object_mut() {
            obj.insert("auto_rotate".to_string(), Value::Bool(false));
            // `pdd accounts` shows active status only while this process is alive.
            obj.insert("pid".to_string(), Value::from(pid));
            if allow_herdr_resume {
                if let Some(pane_id) = super::session::get_env_key(env, "HERDR_PANE_ID")
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    obj.insert(
                        "herdr_pane_id".to_string(),
                        Value::String(pane_id.to_string()),
                    );
                }
            }
        }
        let (settings_path, bare_env) = write_session_settings_file(
            &runtime_dir.join("sessions"),
            pid,
            &lease_meta,
            env,
            user_settings,
            has_bare_flag,
            allow_herdr_resume,
        )?;
        let lease_path = runtime_dir.join("lease.json");
        let meta_text = format!(
            "{}\n",
            serde_json::to_string_pretty(&lease_meta).unwrap_or_else(|_| "{}".to_string())
        );
        write_atomic_private(&lease_path, meta_text.as_bytes(), 0o700, 0o600)
            .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
        Ok(ClaudeRuntimeSession {
            pinned: true,
            runtime_dir: runtime_dir.clone(),
            lease_path,
            settings_path,
            pid,
            reused: false,
            lease_id: lease_meta
                .get("lease_id")
                .and_then(Value::as_str)
                .map(String::from),
            label: lease_meta
                .get("label")
                .or_else(|| lease_meta.get("account_id"))
                .and_then(Value::as_str)
                .map(String::from),
            is_paid_credits: lease_meta.get("billing_mode").and_then(Value::as_str)
                == Some("paid_credits"),
            preferred_unavailable_fallback: extract_preferred_unavailable_fallback(&reply),
            bare_env,
            holder_lock: None,
        })
    })();

    if res.is_err() {
        let _ = fs::remove_dir_all(&runtime_dir);
    }
    res
}

pub fn release_pinned_claude_session(
    session: &ClaudeRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    unlink_quiet(&session.settings_path);
    let _ = fs::remove_dir_all(&session.runtime_dir);
    let lease_id = session
        .lease_id
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from);
    if let Some(ref lid) = lease_id {
        let _ = release_cloud_lease(lid, cwd, env, 2500);
    }
    lease_id
}

fn sweep_pinned_claude_runtime_dirs(
    runtime_root: &Path,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    revoked: &mut Vec<String>,
) -> bool {
    let uid = current_uid();
    let Ok(entries) = fs::read_dir(runtime_root) else {
        return false;
    };
    let mut cleared_any = false;
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        if !name_str.starts_with("pdd-claude-pin-") {
            continue;
        }
        let pin_dir = entry.path();
        let Ok(meta) = fs::symlink_metadata(&pin_dir) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.is_dir() || metadata_uid(&meta) != uid {
            continue;
        }

        let lease_path = pin_dir.join("lease.json");
        let lease_id = read_safe_json_regular_file(&lease_path, Some(uid))
            .and_then(|m| {
                m.get("lease_id")
                    .and_then(Value::as_str)
                    .map(|s| s.trim().to_owned())
            })
            .filter(|id| !id.is_empty());

        let sessions_dir = pin_dir.join("sessions");
        if let Ok(s_meta) = fs::symlink_metadata(&sessions_dir) {
            if !s_meta.file_type().is_symlink() && s_meta.is_dir() && metadata_uid(&s_meta) == uid {
                if let Ok(s_entries) = fs::read_dir(&sessions_dir) {
                    for s_ent in s_entries.flatten() {
                        let sp = s_ent.path();
                        if let Ok(f_meta) = fs::symlink_metadata(&sp) {
                            if !f_meta.file_type().is_symlink() && f_meta.is_file() {
                                unlink_quiet(&sp);
                            }
                        }
                    }
                }
                let _ = fs::remove_dir(&sessions_dir);
            }
        }

        if let Ok(l_meta) = fs::symlink_metadata(&lease_path) {
            if !l_meta.file_type().is_symlink() && l_meta.is_file() {
                unlink_quiet(&lease_path);
            }
        }

        if let Some(id) = lease_id {
            if !revoked.contains(&id) {
                let _ = release_cloud_lease(&id, cwd, env, 2500);
                revoked.push(id);
            }
        }

        let _ = fs::remove_dir(&pin_dir);
        cleared_any = true;
    }
    cleared_any
}

pub fn logout_shared_claude_runtime(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Option<String>, CloudAccountsError> {
    let runtime_root = resolve_claude_runtime_root(env);
    let shared = shared_claude_runtime_dir(env, None);
    let mut revoked = Vec::new();
    let mut cleared_pinned = false;
    if existing_runtime_dir(&runtime_root)? {
        if existing_runtime_dir(&shared)? {
            with_claude_runtime_lock(&shared, || {
                for dir in [shared.join(SHARED_CLAUDE_RUNTIME_VERSION), shared.clone()] {
                    if !existing_runtime_dir(&dir)? {
                        continue;
                    }
                    let lease_path = dir.join("lease.json");
                    let lease_id = read_safe_json_regular_file(&lease_path, Some(current_uid()))
                        .and_then(|meta| {
                            meta.get("lease_id")
                                .and_then(Value::as_str)
                                .map(str::to_owned)
                        })
                        .filter(|id| !id.is_empty() && !revoked.contains(id));
                    unlink_shared_lease(&lease_path)?;
                    if let Some(id) = lease_id {
                        // Release a cleared generation before inspecting the next generation.
                        let _ = release_cloud_lease(&id, cwd, env, 2500);
                        revoked.push(id);
                    }
                    let sessions = dir.join("sessions");
                    if existing_runtime_dir(&sessions)? {
                        if let Ok(entries) = fs::read_dir(sessions) {
                            for entry in entries.flatten() {
                                unlink_quiet(&entry.path());
                            }
                        }
                    }
                }
                Ok(())
            })?;
        }
        cleared_pinned = sweep_pinned_claude_runtime_dirs(&runtime_root, cwd, env, &mut revoked);
    }
    let _ = restore_local_claude_gateway_config(env, None, true);
    Ok(revoked
        .into_iter()
        .next()
        .or_else(|| cleared_pinned.then(|| "pinned".to_string())))
}

fn start_claude_heartbeat(
    session: &ClaudeRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> HeartbeatHandle {
    let Some(ref lease_id) = session.lease_id else {
        return HeartbeatHandle::noop();
    };
    let lease_ref = session.lease_path.clone();
    let lease_inv = session.lease_path.clone();
    let refresh_lease_id = lease_id.clone();
    let invalidate_lease_id = lease_id.clone();

    HeartbeatHandle::start_persistent_own_lease(
        HeartbeatConfig {
            initial_lease_id: lease_id.clone(),
            lease_path: session.lease_path.clone(),
            runtime_dir: if session.pinned {
                session.runtime_dir.clone()
            } else {
                session
                    .runtime_dir
                    .parent()
                    .expect("shared Claude runtime parent")
                    .to_path_buf()
            },
            shared: !session.pinned,
            lock_name: ".lock".to_string(),
            lock_label: "pdd-claude runtime".to_string(),
            timeout_code: "runtime_lock_timeout".to_string(),
            interval_ms: DEFAULT_HEARTBEAT_INTERVAL_MS,
            min_spacing_ratio: 0.6,
            jitter_cap_ms: 30_000,
            jitter_ratio: 0.15,
            heartbeat_timeout_ms: 5000,
            cwd: cwd.to_path_buf(),
            env: env.clone(),
        },
        move |target_id, beat| {
            apply_claude_heartbeat_refresh(
                &lease_ref,
                &refresh_lease_id,
                target_id,
                beat,
                now_epoch_ms(),
            );
        },
        move |failed_id| {
            if claude_heartbeat_record(&lease_inv, &invalidate_lease_id, failed_id).is_some() {
                unlink_quiet(&lease_inv);
            }
        },
    )
}

pub(super) fn apply_claude_heartbeat_refresh(
    path: &Path,
    holder_id: &str,
    target_id: &str,
    beat: &Value,
    now_ms: i64,
) {
    let Some(mut latest) = claude_heartbeat_record(path, holder_id, target_id) else {
        return;
    };
    if let Some(exp) = beat.get("expires_at").filter(|exp| !exp.is_null()) {
        latest.insert("expires_at".into(), exp.clone());
    }
    let updates = super::session::heartbeat_seat_updates(
        latest.get("account_id").and_then(Value::as_str),
        beat,
    );
    latest.extend(updates);
    latest.insert(
        "last_heartbeat_at".into(),
        Value::String(iso_from_epoch_ms(now_ms)),
    );
    let txt = format!(
        "{}\n",
        serde_json::to_string_pretty(&Value::Object(latest)).unwrap_or_else(|_| "{}".to_string())
    );
    let _ = write_atomic_private(path, txt.as_bytes(), 0o700, 0o600);
}

fn claude_heartbeat_record(
    path: &Path,
    holder_lease_id: &str,
    heartbeat_lease_id: &str,
) -> Option<Map<String, Value>> {
    if holder_lease_id != heartbeat_lease_id {
        return None;
    }
    read_safe_json_regular_file(path, Some(current_uid()))
        .filter(|latest| latest.get("lease_id").and_then(Value::as_str) == Some(holder_lease_id))
}

/// Main entrypoint for the `pdd-claude` native binary.
pub fn run_pdd_claude_cli<WOut: Write, WErr: Write>(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32 {
    run_claude(
        argv,
        cwd,
        env,
        stdout,
        stderr,
        WrapperInvocation::Standalone,
    )
}

pub fn run_pdd_claude_subcommand(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> i32 {
    run_claude(
        argv,
        cwd,
        env,
        stdout,
        stderr,
        WrapperInvocation::Subcommand,
    )
}

// Preserve the upstream payload and only insert our own member. In particular, do
// not serialize upstream numbers, reorder keys, or discard its trailing whitespace.
fn write_claude_effort_json(
    stdout: &mut dyn Write,
    output: &[u8],
    level: &str,
    source: &str,
) -> std::io::Result<()> {
    if let Ok(Value::Object(fields)) = serde_json::from_slice::<Value>(output) {
        if !fields.contains_key("pdd_effort") {
            if let Some(end) = output.iter().rposition(|byte| *byte == b'}') {
                let effort = json!({ "requested_effort": level, "source": source });
                stdout.write_all(&output[..end])?;
                if !fields.is_empty() {
                    stdout.write_all(b",")?;
                }
                write!(stdout, "\"pdd_effort\":{effort}")?;
                return stdout.write_all(&output[end..]);
            }
        }
    }
    stdout.write_all(output)
}

struct ClaudeLaunch {
    code: i32,
    output: Option<(fs::File, String, &'static str)>,
    misplaced_flag: Option<&'static str>,
}

impl ClaudeLaunch {
    fn finish(self, stdout: &mut impl Write, stderr: &mut impl Write) -> i32 {
        if let Some((mut file, level, source)) = self.output {
            let mut output = Vec::new();
            let result = (|| {
                let len = file.metadata()?.len();
                file.rewind()?;
                file.take(len).read_to_end(&mut output)?;
                write_claude_effort_json(stdout, &output, &level, source)
            })();
            if let Err(err) = result {
                if err.kind() != std::io::ErrorKind::BrokenPipe {
                    let _ = writeln!(stderr, "Could not relay Claude JSON output: {err}");
                }
            }
        }
        write_misplaced_wrapper_flag_hint(
            stderr,
            "claude",
            self.misplaced_flag,
            self.code,
            None,
            None,
        );
        self.code
    }
}

fn format_pdd_claude_auth_status(env: &BTreeMap<String, String>) -> String {
    let shared = shared_claude_runtime_dir(env, None);
    let lease_path = shared
        .join(SHARED_CLAUDE_RUNTIME_VERSION)
        .join("lease.json");
    if let Some(meta) = read_safe_json_regular_file(&lease_path, Some(current_uid())) {
        let label = meta
            .get("label")
            .or_else(|| meta.get("account_id"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or("unknown");
        let expires = meta
            .get("expires_at")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or("unknown");
        return format!(
            "PDD Cloud Claude auth status: active shared seat \"{label}\" (expires {expires}).\nRun `pdd accounts status` for full pool details. Your personal ~/.claude login is untouched.\n"
        );
    }
    let saved = read_cloud_accounts_state(env);
    if let Some(active) = saved.active_for("claude") {
        let label = active
            .get("label")
            .or_else(|| active.get("account_id"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or("unknown");
        return format!(
            "PDD Cloud Claude auth status: selected PDD Cloud seat \"{label}\" (no active shared lease).\nRun `pdd accounts status` for full pool details. Your personal ~/.claude login is untouched.\n"
        );
    }
    "PDD Cloud Claude auth status: no active PDD Cloud Claude lease.\nRun `pdd accounts status` or `pdd accounts add --provider claude`. Your personal ~/.claude login is untouched.\n"
        .to_string()
}
fn run_claude(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
    wrapper_invocation: WrapperInvocation,
) -> i32 {
    if super::herdr_socket::handle_hook(argv, env, "claude") {
        return 0;
    }
    let claude_bin = env
        .get("PDD_CLAUDE_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .unwrap_or("claude");

    let parsed = match parse_claude_args(argv, wrapper_invocation) {
        Ok(p) => p,
        Err(err) => {
            let _ = writeln!(stderr, "{}", err.redacted_message());
            return err.exit_code();
        }
    };

    if parsed.show_pdd_help() {
        let _ = write!(stdout, "{PDD_CLAUDE_HELP_TEXT}");
        return 0;
    }

    let sig_guard = WrapperSignalGuard::install();
    let auto_fail_open = env.get("PDD_CLAUDE_AUTO_FAIL_OPEN").map(String::as_str) == Some("1")
        && parsed.preferred_account().is_none();
    let inspection = inspect_claude_invocation(parsed.claude_args());
    let allow_herdr_resume = inspection.allows_herdr_resume_reporting();
    let mut passthrough_env = strip_pdd_env(env);
    if !allow_herdr_resume
        || inspection.mode() == "pass_through"
        || matches!(
            inspection.mode(),
            "logout" | "login_hint" | "auth_status_pdd"
        )
        || inspection.has_background_flag()
    {
        super::session::remove_herdr_reporting_env(&mut passthrough_env);
    }
    let inject_effort_opt_in = env.get("PDD_CLAUDE_INJECT_EFFORT_JSON").map(String::as_str)
        == Some("1")
        && env.get("PDD_CLAUDE_PRESERVE_JSON").map(String::as_str) != Some("1");
    let launch_policy = resolve_claude_launch_policy(&ClaudeLaunchPolicyInput {
        argv: parsed.claude_args().to_vec(),
        has_bare_flag: inspection.has_bare_flag(),
        has_print_flag: inspection.has_print_flag(),
        output_format: inspection.output_format().map(String::from),
        inject_effort_opt_in,
        env_keys: env.keys().cloned().collect(),
        gateway_origin: String::new(),
        pddg_grant: String::new(),
        rate_limit_tier: None,
        seat_label: None,
        owner_login: None,
        is_window_1_with_replaced_cache: false,
        is_owner: false,
        auto_rotate: true,
        lease_id: String::new(),
    });
    let wants_effort = launch_policy.mutate_json_stdout && !inspection.has_background_flag();
    let launch = |args: &[String],
                  child_env: &BTreeMap<String, String>,
                  extracted: Option<&ExtractedClaudeSettings>,
                  stderr: &mut dyn Write| {
        if let Some(sig) = sig_guard.received_signal_name() {
            return ClaudeLaunch {
                code: signal_to_exit_code(sig),
                output: None,
                misplaced_flag: None,
            };
        }
        let mut effort = None;
        if wants_effort {
            effort = inspection
                .effort()
                .filter(|level| !level.trim().is_empty())
                .map(|level| (level.to_string(), "flag"))
                .or_else(|| {
                    env.get("CLAUDE_CODE_EFFORT_LEVEL")
                        .filter(|level| !level.trim().is_empty())
                        .map(|level| (level.clone(), "environment"))
                })
                .or_else(|| {
                    // In fail-open, settings are forwarded verbatim and provenance is
                    // best-effort. Let stock Claude handle any settings read error.
                    let loaded;
                    let settings = match extracted {
                        Some(settings) => settings,
                        None => {
                            loaded =
                                extract_and_parse_user_claude_settings(parsed.claude_args(), cwd)
                                    .ok()?;
                            &loaded
                        }
                    };
                    settings
                        .user_settings()?
                        .get("effortLevel")?
                        .as_str()
                        .filter(|level| !level.trim().is_empty())
                        .map(|level| (level.to_string(), "settings"))
                });
        }
        // A private, unnamed file lets the child exit even when its stdout
        // consumer is slow, or a descendant keeps the output descriptor open.
        let capture = effort.and_then(|(level, source)| {
            match tempfile::tempfile().and_then(|file| Ok((file.try_clone()?, file))) {
                Ok((reader, writer)) => Some((reader, writer, level, source)),
                Err(err) => {
                    let _ = writeln!(stderr, "Could not capture Claude effort provenance: {err}");
                    None
                }
            }
        });
        let (result, output) = match capture {
            Some((reader, writer, level, source)) => (
                spawn_wrapped_binary_with_stdout(claude_bin, args, cwd, child_env, writer.into()),
                Some((reader, level, source)),
            ),
            None => (spawn_wrapped_binary(claude_bin, args, cwd, child_env), None),
        };
        if let Some(err) = result.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to launch \"{claude_bin}\": {}",
                redact_secrets(err, &[])
            );
        }
        let misplaced_flag =
            if result.spawn_error().is_none() && sig_guard.received_signal_name().is_none() {
                parsed.misplaced_wrapper_flag()
            } else {
                None
            };
        ClaudeLaunch {
            code: result.exit_code(),
            output,
            misplaced_flag,
        }
    };

    if auto_fail_open && matches!(inspection.mode(), "logout" | "login_hint") {
        return launch(parsed.claude_args(), &passthrough_env, None, stderr).finish(stdout, stderr);
    }

    if inspection.mode() == "logout" {
        return match logout_shared_claude_runtime(cwd, env) {
            Ok(Some(_)) => {
                let _ = writeln!(
                    stdout,
                    "Ended shared pdd-claude session and revoked its PDD Cloud lease. Your personal ~/.claude login was not modified."
                );
                0
            }
            Ok(None) => {
                let _ = writeln!(
                    stdout,
                    "No active shared pdd-claude session found. Your personal ~/.claude login was not modified."
                );
                0
            }
            Err(err) => {
                let _ = writeln!(stderr, "{}", err.redacted_message());
                err.exit_code()
            }
        };
    }

    if inspection.mode() == "auth_status_pdd" {
        if auto_fail_open && !is_cloud_accounts_active(env, None, Some("claude")) {
            return launch(parsed.claude_args(), &passthrough_env, None, stderr)
                .finish(stdout, stderr);
        }
        let status_text = format_pdd_claude_auth_status(env);
        let _ = write!(stdout, "{}", redact_secrets(&status_text, &[]));
        return 0;
    }

    if inspection.mode() == "login_hint" {
        let _ = write!(
            stdout,
            "pdd-claude uses your PDD Cloud shared account pool and never modifies your personal Claude login.\n\
  - Enroll a Claude account into PDD Cloud: pdd accounts add --provider claude\n\
  - End the shared pdd-claude session:      pdd-claude logout\n\
  - Manage your personal Claude login:      command claude auth login / command claude auth logout\n"
        );
        return 0;
    }

    if inspection.mode() == "pass_through"
        || (auto_fail_open && !is_cloud_accounts_active(env, None, Some("claude")))
    {
        return launch(parsed.claude_args(), &passthrough_env, None, stderr).finish(stdout, stderr);
    }

    if inspection.has_background_flag() {
        if auto_fail_open {
            return launch(parsed.claude_args(), &passthrough_env, None, stderr)
                .finish(stdout, stderr);
        }
        let _ = writeln!(
            stderr,
            "pdd-claude does not support `--bg` / `--background` because detached Claude exits immediately and revokes its leased session. Run without `--bg` or use `command claude`."
        );
        return 2;
    }

    let extracted = match extract_and_parse_user_claude_settings(parsed.claude_args(), cwd) {
        Ok(e) => e,
        Err(err) => {
            let _ = writeln!(stderr, "{}", err.redacted_message());
            return err.exit_code();
        }
    };

    let pid = std::process::id();
    let allow_paid_credits = parsed.allow_paid_credits();
    let has_bare_flag = inspection.has_bare_flag();
    let pinned_label =
        super::session::resolve_launch_pin("claude", parsed.preferred_account(), env);
    let session_res = match pinned_label.as_deref() {
        Some(label) => acquire_pinned_claude_session_with_options(
            label,
            cwd,
            env,
            pid,
            extracted.user_settings(),
            allow_paid_credits,
            has_bare_flag,
            allow_herdr_resume,
        ),
        None => acquire_shared_claude_session_with_options(
            cwd,
            env,
            pid,
            extracted.user_settings(),
            allow_paid_credits,
            has_bare_flag,
            allow_herdr_resume,
        ),
    };

    let session = match session_res {
        Ok(s) => s,
        Err(err) => {
            if let Some(sig) = sig_guard.received_signal_name() {
                return signal_to_exit_code(sig);
            }
            if auto_fail_open && is_auto_fail_open_lease_error(&err) {
                return launch(
                    parsed.claude_args(),
                    &passthrough_env,
                    Some(&extracted),
                    stderr,
                )
                .finish(stdout, stderr);
            }
            let _ = writeln!(stderr, "{}", err.redacted_message());
            return err.exit_code();
        }
    };

    if let Some(fallback) = session.preferred_unavailable_fallback() {
        let notice = format_preferred_unavailable_fallback_notice(fallback, session.label());
        let _ = writeln!(stderr, "{notice}");
        let _ = stderr.flush();
    }
    if session.is_paid_credits() {
        let notice = format_paid_credits_launch_notice(session.label());
        let _ = writeln!(stderr, "{notice}");
        let _ = stderr.flush();
    }

    let result = if let Some(sig) = sig_guard.received_signal_name() {
        ClaudeLaunch {
            code: signal_to_exit_code(sig),
            output: None,
            misplaced_flag: None,
        }
    } else {
        let mut hb = start_claude_heartbeat(&session, cwd, env);
        let final_args =
            inject_claude_settings_arg(extracted.stripped_args(), &session.settings_path);
        let mut child_env = build_pdd_claude_child_env(env);
        if has_bare_flag {
            for (k, v) in &session.bare_env {
                child_env.insert(k.clone(), v.clone());
            }
            child_env.remove("CLAUDE_CODE_OAUTH_TOKEN");
        }
        if !allow_herdr_resume {
            super::session::remove_herdr_reporting_env(&mut child_env);
        } else if super::herdr::Pane::from_env(env).is_some() {
            child_env.insert("HERDR_PDD_WRAPPER".into(), "claude".into());
            if let Some(id) = inspection.resume_id.as_deref() {
                super::herdr_socket::report_resume(env, "claude", id);
            }
        }
        let res = launch(&final_args, &child_env, Some(&extracted), stderr);
        // SEC-7: Always unlink the 0600 settings token file immediately before any release work.
        unlink_quiet(&session.settings_path);
        hb.stop();
        res
    };

    // SEC-7: Also ensure unlinked if signaled before spawn.
    unlink_quiet(&session.settings_path);
    if session.pinned {
        let _ = release_pinned_claude_session(&session, cwd, env);
    } else {
        let keep_idle_grace =
            inspection.has_print_flag() && sig_guard.received_signal_name().is_none();
        let _ = release_shared_claude_session_with_options(&session, cwd, env, keep_idle_grace);
    }
    result.finish(stdout, stderr)
}

#[cfg(test)]
mod tests {
    use super::{
        claude_heartbeat_record, has_live_claude_holder, live_claude_holders, open_holder_lock,
        write_claude_effort_json,
    };
    use serde_json::{json, Value};

    #[test]
    fn claude_holder_record_stays_readable_while_the_sibling_lock_is_held() {
        let pids = tempfile::tempdir().unwrap();
        let record = pids.path().join("42");
        let lock_path = record.with_extension("lock");
        std::fs::write(&record, r#"{"pid":42,"lease_id":"fixture-live"}"#).unwrap();
        std::fs::write(&lock_path, "").unwrap();
        let lock = open_holder_lock(&lock_path).unwrap();
        lock.lock().unwrap();

        let holders = live_claude_holders(pids.path(), true);
        assert!(has_live_claude_holder(&holders, "fixture-live"));
        assert_eq!(holders[&42]["pid"], 42);
        assert!(std::fs::read_to_string(&record)
            .unwrap()
            .contains("fixture-live"));

        // A sibling fork can retain the open file description past drop.
        lock.unlock().unwrap();
        drop(lock);
        assert!(live_claude_holders(pids.path(), true).is_empty());
        assert!(!record.exists());
        assert!(!lock_path.exists());
    }

    #[test]
    fn claude_late_heartbeat_cannot_refresh_or_invalidate_a_replacement() {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("lease.json");
        std::fs::write(&path, r#"{"lease_id":"fixture-new"}"#).unwrap();
        assert!(claude_heartbeat_record(&path, "fixture-old", "fixture-old").is_none());
        assert!(claude_heartbeat_record(&path, "fixture-old", "fixture-new").is_none());
        assert!(claude_heartbeat_record(&path, "fixture-new", "fixture-new").is_some());
    }

    fn rewrite(input: &str, level: &str, source: &str) -> Vec<u8> {
        let mut out = Vec::new();
        write_claude_effort_json(&mut out, input.as_bytes(), level, source).unwrap();
        out
    }

    #[test]
    fn write_claude_effort_json_inserts_member_while_preserving_upstream_bytes() {
        let input = "{ \"result\":\"ok\", \"count\":9007199254740993 }\n";
        let out = rewrite(input, "max", "flag");
        assert!(
            out.starts_with(b"{ \"result\":\"ok\", \"count\":9007199254740993 ,\"pdd_effort\":")
        );
        assert!(out.ends_with(b"}\n"));
        let mut parsed: Value = serde_json::from_slice(&out).unwrap();
        assert_eq!(
            parsed.as_object_mut().unwrap().remove("pdd_effort"),
            Some(json!({ "requested_effort": "max", "source": "flag" }))
        );
        assert_eq!(parsed, serde_json::from_str::<Value>(input).unwrap());

        let empty_obj = rewrite("{ }\n", "high", "environment");
        let parsed_empty: Value = serde_json::from_slice(&empty_obj).unwrap();
        assert_eq!(
            parsed_empty,
            json!({ "pdd_effort": { "requested_effort": "high", "source": "environment" } })
        );

        let pretty = "{\n  \"nested\": {\n    \"ok\": true\n  }\n}\n";
        let parsed_pretty: Value =
            serde_json::from_slice(&rewrite(pretty, "medium", "settings")).unwrap();
        assert_eq!(
            parsed_pretty["pdd_effort"],
            json!({ "requested_effort": "medium", "source": "settings" })
        );
        assert_eq!(parsed_pretty["nested"]["ok"], json!(true));
    }

    #[test]
    fn write_claude_effort_json_leaves_non_objects_invalid_or_existing_member_untouched() {
        for raw in [
            "",
            "[1,2]\n",
            "\"hello\"\n",
            "plain text\n",
            "{} {}\n",
            "{\"pdd_effort\":null}\n",
            "{\"result\":\"ok\",\"pdd_effort\":{\"requested_effort\":\"low\"}}\n",
        ] {
            assert_eq!(rewrite(raw, "max", "flag"), raw.as_bytes(), "raw={raw:?}");
        }
    }

    #[test]
    fn bare_settings_env_omits_empty_neutralization_entries() {
        use super::write_session_settings_file;
        use std::collections::BTreeMap;
        use std::fs;
        let tmp = tempfile::tempdir().unwrap();
        let sessions_dir = tmp.path().join("sessions");
        fs::create_dir_all(&sessions_dir).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&sessions_dir, fs::Permissions::from_mode(0o700)).unwrap();
        }
        let lease = json!({
            "delivery_mode": "gateway_grant",
            "claude_oauth_token": "pddg_bare_test_tok",
            "gateway_api_base_url": "https://gw.example.invalid",
        });
        let env = BTreeMap::new();
        let (_path, bare_env) = write_session_settings_file(
            &sessions_dir,
            std::process::id(),
            &lease,
            &env,
            None,
            true,
            false,
        )
        .unwrap();
        assert_eq!(
            bare_env.get("ANTHROPIC_API_KEY").map(String::as_str),
            Some("pddg_bare_test_tok")
        );
        assert_eq!(
            bare_env.get("CLAUDE_CODE_USE_MANTLE").map(String::as_str),
            Some("0")
        );
        for empty_key in [
            "ANTHROPIC_AUTH_TOKEN",
            "ANTHROPIC_UNIX_SOCKET",
            "ANTHROPIC_CUSTOM_HEADERS",
            "CLAUDE_CODE_OAUTH_REFRESH_TOKEN",
            "CLAUDE_CODE_OAUTH_TOKEN_FILE_DESCRIPTOR",
            "CLAUDE_CODE_API_KEY_FILE_DESCRIPTOR",
            "CLAUDE_CODE_HOST_CREDS_FILE",
        ] {
            assert!(
                !bare_env.contains_key(empty_key),
                "empty neutralization entry {empty_key} must be omitted from --bare child_env"
            );
        }
    }
}
