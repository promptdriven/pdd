// Prompt: prompts/cli/pdd-codex.prompt.md

//! Shared runtime-session engine for `pdd-codex` and `pdd-claude`:
//! ancestor-safe private dirs, unified leading arg parsing, PID sweeping,
//! guarded lease heartbeat thread, signal-forwarding inherited process spawning,
//! and fail-open/fail-closed error classification.

use crate::cloud::classify::{CodexExecFailureMatch, CodexExecStderr};
use crate::cloud::client::heartbeat_cloud_lease;
use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
use crate::core::types::{now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError};
use pdd_infra::fs_safe::open_options_nofollow;
use pdd_infra::fs_safe::{
    assert_safe_private_dir, create_private_dir_atomic, current_uid, read_json_object_quiet,
    resolve_absolute, resolve_pdd_state_base, unlink_quiet,
};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;
use uuid::Uuid;

pub const DEFAULT_HEARTBEAT_INTERVAL_MS: u64 = 10 * 60 * 1000;

pub(super) fn pinned_cooling_label_from_active(
    active: Option<&Map<String, Value>>,
) -> Option<String> {
    let active = active?;
    let is_cooling = active.get("state").and_then(Value::as_str) == Some("cooling");
    let no_auto = active.get("auto_rotate").and_then(Value::as_bool) == Some(false);
    // `auto_rotate: false` is also what a legacy seat selected while ready
    // leaves behind when it later cools. Only an explicit cooling pin from
    // `pdd accounts use <cooling seat>` or `--pin` may divert a plain launch
    // away from ready-account selection. A missing, false, null, or non-boolean
    // marker is never a pin.
    let explicitly_pinned =
        active.get("pinned_while_cooling").and_then(Value::as_bool) == Some(true);
    if is_cooling && no_auto && explicitly_pinned {
        active
            .get("label")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
    } else {
        None
    }
}

/// The seat a launch pins to: an explicit `--account` always wins, otherwise
/// only a deliberately recorded cooling pin diverts a plain launch.
pub(super) fn launch_pin_label(
    preferred_account: Option<&str>,
    active: Option<&Map<String, Value>>,
) -> Option<String> {
    preferred_account
        .map(str::to_string)
        .or_else(|| pinned_cooling_label_from_active(active))
}

pub(super) fn resolve_launch_pin(
    provider: &str,
    preferred_account: Option<&str>,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    if preferred_account.is_some() {
        return launch_pin_label(preferred_account, None);
    }
    let saved = crate::cloud::state::read_saved_active_entry(env, provider);
    launch_pin_label(None, saved.as_ref())
}

/// Only fields supplied by the heartbeat change unless the lease switched seats.
pub(super) fn heartbeat_seat_updates(
    previous_id: Option<&str>,
    reply: &Value,
) -> Map<String, Value> {
    let seat = reply
        .get("account")
        .filter(|value| value.is_object())
        .unwrap_or(reply);
    fn nonblank_in<'a>(obj: &'a Value, key: &str) -> Option<&'a str> {
        obj.get(key)
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
    }
    let nonblank = |key| nonblank_in(seat, key).or_else(|| nonblank_in(reply, key));
    let next_id = nonblank("account_id");
    let previous_id = previous_id.map(str::trim).filter(|s| !s.is_empty());
    let switched = matches!((next_id, previous_id), (Some(next), Some(prev)) if next != prev);
    let mut updates = Map::new();
    if let Some(id) = next_id {
        updates.insert("account_id".into(), Value::String(id.into()));
    }
    let owner_in = |obj: &Value| {
        obj.get("is_owner").and_then(Value::as_bool).or_else(|| {
            obj.get("shared")
                .and_then(Value::as_bool)
                .map(|shared| !shared)
        })
    };
    let owner = owner_in(seat).or_else(|| owner_in(reply));
    let label = nonblank("label").or_else(|| nonblank("account_label"));
    for (key, value) in [
        ("label", label.map(|label| Value::String(label.into()))),
        ("is_owner", owner.map(Value::Bool)),
        (
            "owner_login",
            nonblank("owner_login").map(|login| Value::String(login.into())),
        ),
    ] {
        if let Some(value) = value.or_else(|| switched.then_some(Value::Null)) {
            updates.insert(key.into(), value);
        }
    }
    updates
}

pub(crate) fn signal_to_exit_code(signal: &str) -> i32 {
    match signal {
        "SIGINT" => 130,
        "SIGTERM" => 143,
        "SIGHUP" => 129,
        _ => 1,
    }
}

pub(crate) use crate::core::lock::default_is_pid_alive;

pub const MIN_REUSABLE_LEASE_REMAINING_MS: i64 = 5 * 60 * 1000;

const AUTO_FAIL_CLOSED_CODES: &[&str] = &[
    "unsafe_runtime_dir",
    "symlink_refused",
    "invalid_settings",
    "invalid_lease",
    "invalid_direct_upstream",
    "invalid_codex_config",
    "reauth_required",
    "unsafe_path",
    "invalid_args",
    "unsupported_delivery_mode",
    "lock_timeout",
    "runtime_lock_timeout",
    "toml_parser_unregistered",
];

const AUTO_FAIL_OPEN_CODES: &[&str] = &[
    "timeout",
    "network_error",
    "missing_auth_token",
    "no_ready_account",
    "no_account_available",
    "all_cooling",
    "not_enrolled",
    "offline",
    "service_unavailable",
    "rate_limited",
    "lease_unavailable",
    "ECONNREFUSED",
    "ENOTFOUND",
    "ETIMEDOUT",
    "EAI_AGAIN",
    "ECONNRESET",
    "UND_ERR_CONNECT_TIMEOUT",
];

pub fn assert_safe_runtime_dir(
    dir_path: &Path,
    check_ancestors: bool,
    expected_uid: Option<u32>,
    label: &str,
) -> Result<PathBuf, CloudAccountsError> {
    assert_safe_private_dir(
        dir_path,
        check_ancestors,
        expected_uid.or_else(|| Some(current_uid())),
        label,
    )
    .map_err(|msg| CloudAccountsError::new(msg, "unsafe_runtime_dir"))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedLeadingArgs {
    preferred_account: Option<String>,
    allow_paid_credits: Option<bool>,
    show_pdd_help: bool,
    rest_args: Vec<String>,
    misplaced_wrapper_flag: Option<&'static str>,
}

impl ParsedLeadingArgs {
    pub fn preferred_account(&self) -> Option<&str> {
        self.preferred_account.as_deref()
    }

    pub fn allow_paid_credits(&self) -> Option<bool> {
        self.allow_paid_credits
    }

    pub fn show_pdd_help(&self) -> bool {
        self.show_pdd_help
    }

    pub fn rest_args(&self) -> &[String] {
        &self.rest_args
    }

    pub fn misplaced_wrapper_flag(&self) -> Option<&'static str> {
        self.misplaced_wrapper_flag
    }

    pub fn into_parts(self) -> (Option<String>, bool, Vec<String>) {
        (self.preferred_account, self.show_pdd_help, self.rest_args)
    }
}

/// Inspect forwarded arguments (before `--`) for the first PDD wrapper flag
/// that was passed after wrapped tool arguments. Returns a secret-safe display
/// token (`--account <label>` instead of echoing any supplied label/value).
pub fn detect_misplaced_wrapper_flag(args: &[String]) -> Option<&'static str> {
    for token in args {
        if token == "--" {
            break;
        }
        if token == "--account" || token.starts_with("--account=") {
            return Some("--account <label>");
        }
        if token == "--allow-credits" {
            return Some("--allow-credits");
        }
        if token == "--no-credits" {
            return Some("--no-credits");
        }
        if token == "--pdd-help" {
            return Some("--pdd-help");
        }
    }
    None
}

/// Format the 1-line flag-ordering hint for a wrapped CLI (`codex`, `claude`, `agy`).
pub fn format_wrapper_flag_hint(tool: &str, flag: &str) -> String {
    format!("Hint: put {flag} right after pdd {tool}, before {tool} flags.")
}

pub(crate) fn write_misplaced_wrapper_flag_hint(
    stderr: &mut dyn Write,
    tool: &str,
    misplaced_flag: Option<&str>,
    exit_code: i32,
    spawn_error: Option<&str>,
    received_signal: Option<&str>,
) {
    if exit_code != 0 && spawn_error.is_none() && received_signal.is_none() {
        if let Some(flag) = misplaced_flag {
            let _ = writeln!(stderr, "{}", format_wrapper_flag_hint(tool, flag));
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WrapperInvocation {
    Standalone,
    Subcommand,
}

pub fn parse_wrapper_leading_args<F>(
    argv: &[String],
    is_known_option: F,
    missing_message: &str,
    missing_eq_message: &str,
    missing_code: &str,
    exit_code: i32,
    invocation: WrapperInvocation,
) -> Result<ParsedLeadingArgs, CloudAccountsError>
where
    F: Fn(&str) -> bool,
{
    let mut preferred_account: Option<String> = None;
    let mut allow_paid_credits: Option<bool> = None;
    let mut show_pdd_help = false;
    let mut stopped_at_separator = false;
    let mut idx = 0usize;

    while idx < argv.len() {
        let token = &argv[idx];
        if token == "--" {
            stopped_at_separator = true;
            let next_is_dash_prompt = argv
                .get(idx + 1)
                .is_some_and(|n| n.starts_with('-') && !is_known_option(n));
            if invocation == WrapperInvocation::Standalone && idx > 0 && !next_is_dash_prompt {
                idx += 1;
            }
            break;
        }
        if token == "--pdd-help" {
            show_pdd_help = true;
            idx += 1;
            continue;
        }
        if token == "--allow-credits" {
            allow_paid_credits = Some(true);
            idx += 1;
            continue;
        }
        if token == "--no-credits" {
            allow_paid_credits = Some(false);
            idx += 1;
            continue;
        }
        if token == "--account" {
            let value = argv.get(idx + 1).map(|s| s.trim()).unwrap_or("");
            if value.is_empty() || value == "--" || value.starts_with('-') {
                return Err(CloudAccountsError::new(missing_message, missing_code)
                    .with_exit_code(exit_code));
            }
            preferred_account = Some(value.to_string());
            idx += 2;
            continue;
        }
        if let Some(raw_val) = token.strip_prefix("--account=") {
            let value = raw_val.trim();
            if value.is_empty() || value == "--" || value.starts_with('-') {
                return Err(CloudAccountsError::new(missing_eq_message, missing_code)
                    .with_exit_code(exit_code));
            }
            preferred_account = Some(value.to_string());
            idx += 1;
            continue;
        }
        break;
    }

    let rest_args = argv[idx..].to_vec();
    let misplaced_wrapper_flag = if stopped_at_separator {
        None
    } else {
        detect_misplaced_wrapper_flag(&rest_args)
    };

    Ok(ParsedLeadingArgs {
        preferred_account,
        allow_paid_credits,
        show_pdd_help,
        rest_args,
        misplaced_wrapper_flag,
    })
}

pub fn sweep_live_pids(
    pids_dir: &Path,
    create_dir: bool,
    is_pid_alive: &dyn Fn(u32) -> bool,
) -> Vec<u32> {
    if create_dir && !pids_dir.exists() {
        let _ = create_private_dir_atomic(pids_dir, true);
    }
    let mut live = Vec::new();
    let Ok(entries) = fs::read_dir(pids_dir) else {
        return live;
    };
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        let valid_digits = !name.is_empty() && name.bytes().all(|b| b.is_ascii_digit());
        let pid_opt = if valid_digits {
            name.parse::<u32>().ok().filter(|&p| p > 0)
        } else {
            None
        };
        let full = pids_dir.join(&name);
        match pid_opt {
            Some(pid) if is_pid_alive(pid) => live.push(pid),
            _ => unlink_quiet(&full),
        }
    }
    live
}

pub(crate) fn has_live_pids_readonly(
    pids_dir: &Path,
    is_pid_alive: &dyn Fn(u32) -> bool,
) -> io::Result<bool> {
    match fs::symlink_metadata(pids_dir) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "refusing symlink pids directory",
            ));
        }
        Ok(_) => {}
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(err) => return Err(err),
    }
    for ent in fs::read_dir(pids_dir)? {
        let ent = ent?;
        let name = ent.file_name().to_string_lossy().into_owned();
        if !name.is_empty() && name.bytes().all(|b| b.is_ascii_digit()) {
            if let Ok(pid) = name.parse::<u32>() {
                if pid > 0 && is_pid_alive(pid) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

pub(crate) fn purge_idle_lease_dirs_under(
    root: &Path,
    account_id: &str,
) -> Result<(), CloudAccountsError> {
    let entries =
        fs::read_dir(root).map_err(|err| CloudAccountsError::new(err.to_string(), "io_error"))?;
    let uid = Some(current_uid());
    let mut first_err: Option<CloudAccountsError> = None;
    for entry in entries {
        let entry = match entry {
            Ok(entry) => entry,
            Err(err) => {
                first_err
                    .get_or_insert_with(|| CloudAccountsError::new(err.to_string(), "io_error"));
                continue;
            }
        };
        if !entry.file_name().to_string_lossy().starts_with("lease-") {
            continue;
        }
        let dir = entry.path();
        let Ok(dir_meta) = fs::symlink_metadata(&dir) else {
            continue;
        };
        if dir_meta.file_type().is_symlink() || !dir_meta.file_type().is_dir() {
            continue;
        }
        if Some(metadata_uid(&dir_meta)) != uid {
            continue;
        }
        if !is_safe_readable_dir(&dir, uid) {
            first_err.get_or_insert_with(|| {
                CloudAccountsError::new("unreadable Antigravity lease dir", "io_error")
            });
            continue;
        }
        let lease_path = dir.join("lease.json");
        let meta = match read_safe_json_regular_file(&lease_path, uid) {
            Some(meta) => meta,
            None => {
                if let Ok(m) = fs::symlink_metadata(&lease_path) {
                    if !m.file_type().is_symlink() && m.file_type().is_file() {
                        first_err.get_or_insert_with(|| {
                            CloudAccountsError::new("unreadable Antigravity lease", "io_error")
                        });
                    }
                }
                continue;
            }
        };
        if meta
            .get("account_id")
            .and_then(Value::as_str)
            .map(str::trim)
            != Some(account_id)
        {
            continue;
        }
        match has_live_pids_readonly(&dir.join("pids"), &default_is_pid_alive) {
            Ok(false) => {
                if let Err(err) = fs::remove_dir_all(&dir) {
                    if err.kind() != io::ErrorKind::NotFound {
                        first_err.get_or_insert_with(|| {
                            CloudAccountsError::new(err.to_string(), "io_error")
                        });
                    }
                }
            }
            Ok(true) => {}
            Err(err) => {
                first_err
                    .get_or_insert_with(|| CloudAccountsError::new(err.to_string(), "io_error"));
            }
        }
    }
    match first_err {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

pub fn remove_env_key_for_platform(
    env: &mut BTreeMap<String, String>,
    key: &str,
    is_windows: bool,
) {
    if is_windows {
        env.retain(|name, _| !name.eq_ignore_ascii_case(key));
    } else {
        env.remove(key);
    }
}

pub fn remove_herdr_pdd_wrapper(env: &mut BTreeMap<String, String>) {
    remove_env_key_for_platform(env, "HERDR_PDD_WRAPPER", cfg!(windows));
}

pub fn strip_pdd_env_for_platform(
    env: &BTreeMap<String, String>,
    is_windows: bool,
) -> BTreeMap<String, String> {
    env.iter()
        .filter(|(k, _)| {
            if is_windows {
                !k.to_ascii_uppercase().starts_with("PDD_")
                    && !k.eq_ignore_ascii_case("HERDR_PDD_WRAPPER")
            } else {
                !k.starts_with("PDD_") && k.as_str() != "HERDR_PDD_WRAPPER"
            }
        })
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

pub fn strip_pdd_env(env: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    strip_pdd_env_for_platform(env, cfg!(windows))
}

pub fn is_auto_fail_open_lease_error(err: &CloudAccountsError) -> bool {
    let code = err.code();
    if AUTO_FAIL_CLOSED_CODES.contains(&code) {
        return false;
    }
    if AUTO_FAIL_OPEN_CODES.contains(&code) {
        return true;
    }
    let status = err.status();
    status == 401 || status == 403 || status >= 500
}

pub struct HeartbeatConfig {
    pub initial_lease_id: String,
    pub lease_path: PathBuf,
    pub runtime_dir: PathBuf,
    pub shared: bool,
    pub lock_name: String,
    pub lock_label: String,
    pub timeout_code: String,
    pub interval_ms: u64,
    pub min_spacing_ratio: f64,
    pub jitter_cap_ms: u64,
    pub jitter_ratio: f64,
    pub heartbeat_timeout_ms: i64,
    pub cwd: PathBuf,
    pub env: BTreeMap<String, String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HeartbeatLeasePolicy {
    FollowReplacements,
    FixedStopOnChange,
    PersistentOwnLease,
}

/// Background heartbeat worker that cleanly wakes and exits when `stop()` / `Drop` is called.
pub struct HeartbeatHandle {
    stopped: Arc<AtomicBool>,
    wake: Arc<(Mutex<bool>, Condvar)>,
    thread: Option<JoinHandle<()>>,
}

impl HeartbeatHandle {
    pub fn noop() -> Self {
        Self {
            stopped: Arc::new(AtomicBool::new(true)),
            wake: Arc::new((Mutex::new(true), Condvar::new())),
            thread: None,
        }
    }

    pub fn start<FRef, FInv>(cfg: HeartbeatConfig, on_refresh: FRef, on_invalidated: FInv) -> Self
    where
        FRef: Fn(&str, &Value) + Send + 'static,
        FInv: Fn(&str) + Send + 'static,
    {
        Self::start_inner(
            cfg,
            HeartbeatLeasePolicy::FollowReplacements,
            on_refresh,
            on_invalidated,
        )
    }

    pub(crate) fn start_for_current_lease<FRef, FInv>(
        cfg: HeartbeatConfig,
        on_refresh: FRef,
        on_invalidated: FInv,
    ) -> Self
    where
        FRef: Fn(&str, &Value) + Send + 'static,
        FInv: Fn(&str) + Send + 'static,
    {
        Self::start_inner(
            cfg,
            HeartbeatLeasePolicy::FixedStopOnChange,
            on_refresh,
            on_invalidated,
        )
    }

    /// Keep heartbeating `cfg.initial_lease_id` even if another window replaces `lease_path`.
    pub fn start_persistent_own_lease<FRef, FInv>(
        cfg: HeartbeatConfig,
        on_refresh: FRef,
        on_invalidated: FInv,
    ) -> Self
    where
        FRef: Fn(&str, &Value) + Send + 'static,
        FInv: Fn(&str) + Send + 'static,
    {
        Self::start_inner(
            cfg,
            HeartbeatLeasePolicy::PersistentOwnLease,
            on_refresh,
            on_invalidated,
        )
    }

    fn start_inner<FRef, FInv>(
        cfg: HeartbeatConfig,
        policy: HeartbeatLeasePolicy,
        on_refresh: FRef,
        on_invalidated: FInv,
    ) -> Self
    where
        FRef: Fn(&str, &Value) + Send + 'static,
        FInv: Fn(&str) + Send + 'static,
    {
        if cfg.initial_lease_id.is_empty() || cfg.interval_ms == 0 {
            return Self::noop();
        }
        let stopped = Arc::new(AtomicBool::new(false));
        let wake = Arc::new((Mutex::new(false), Condvar::new()));
        let stopped_bg = Arc::clone(&stopped);
        let wake_bg = Arc::clone(&wake);

        let handle = thread::spawn(move || {
            let min_spacing_ms = if cfg.interval_ms >= 1000 {
                ((cfg.interval_ms as f64) * cfg.min_spacing_ratio)
                    .floor()
                    .max(1000.0) as i64
            } else {
                ((cfg.interval_ms as f64) * cfg.min_spacing_ratio).floor() as i64
            };

            loop {
                let jitter = if cfg.interval_ms >= 1000 {
                    let cap = cfg
                        .jitter_cap_ms
                        .min(((cfg.interval_ms as f64) * cfg.jitter_ratio).floor() as u64);
                    if cap > 0 {
                        (u64::from(Uuid::new_v4().as_bytes()[0]) * cap) / 256
                    } else {
                        0
                    }
                } else {
                    0
                };
                let wait_dur = Duration::from_millis(cfg.interval_ms + jitter);
                {
                    let (lock, cvar) = &*wake_bg;
                    let guard = lock.lock().unwrap_or_else(|e| e.into_inner());
                    if *guard || stopped_bg.load(Ordering::SeqCst) {
                        break;
                    }
                    let _ = cvar.wait_timeout(guard, wait_dur);
                }
                if stopped_bg.load(Ordering::SeqCst) {
                    break;
                }

                let mut target_lease_id = cfg.initial_lease_id.clone();
                if let Some(meta) = read_json_object_quiet(&cfg.lease_path) {
                    if let Some(lid) = meta
                        .get("lease_id")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                    {
                        match policy {
                            HeartbeatLeasePolicy::FollowReplacements => {
                                target_lease_id = lid.to_string();
                                if let Some(last_beat_ms) = meta
                                    .get("last_heartbeat_at")
                                    .and_then(Value::as_str)
                                    .and_then(parse_iso_to_epoch_ms)
                                {
                                    if now_epoch_ms() - last_beat_ms < min_spacing_ms {
                                        continue;
                                    }
                                }
                            }
                            HeartbeatLeasePolicy::FixedStopOnChange => {
                                if lid != cfg.initial_lease_id {
                                    break;
                                }
                                target_lease_id = lid.to_string();
                                if let Some(last_beat_ms) = meta
                                    .get("last_heartbeat_at")
                                    .and_then(Value::as_str)
                                    .and_then(parse_iso_to_epoch_ms)
                                {
                                    if now_epoch_ms() - last_beat_ms < min_spacing_ms {
                                        continue;
                                    }
                                }
                            }
                            HeartbeatLeasePolicy::PersistentOwnLease => {
                                if lid == cfg.initial_lease_id {
                                    if let Some(last_beat_ms) = meta
                                        .get("last_heartbeat_at")
                                        .and_then(Value::as_str)
                                        .and_then(parse_iso_to_epoch_ms)
                                    {
                                        if now_epoch_ms() - last_beat_ms < min_spacing_ms {
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                    } else if cfg.shared && policy != HeartbeatLeasePolicy::PersistentOwnLease {
                        break;
                    }
                } else if cfg.shared && policy != HeartbeatLeasePolicy::PersistentOwnLease {
                    break;
                }

                match heartbeat_cloud_lease(
                    &target_lease_id,
                    &cfg.cwd,
                    &cfg.env,
                    cfg.heartbeat_timeout_ms,
                ) {
                    Ok(Some(beat)) => {
                        if stopped_bg.load(Ordering::SeqCst) {
                            break;
                        }
                        if cfg.shared {
                            let lock_opts = DirectoryLockOptions::standard(
                                &cfg.lock_name,
                                &cfg.timeout_code,
                                &cfg.lock_label,
                            );
                            let _ = with_directory_lock(&cfg.runtime_dir, &lock_opts, || {
                                if !stopped_bg.load(Ordering::SeqCst) {
                                    on_refresh(&target_lease_id, &beat);
                                }
                                Ok(())
                            });
                        } else if !stopped_bg.load(Ordering::SeqCst) {
                            on_refresh(&target_lease_id, &beat);
                        }
                    }
                    Ok(None) => {}
                    Err(err) => {
                        let status = err.status();
                        if matches!(status, 401 | 403 | 404) {
                            if !stopped_bg.load(Ordering::SeqCst) {
                                if cfg.shared {
                                    let lock_opts = DirectoryLockOptions::standard(
                                        &cfg.lock_name,
                                        &cfg.timeout_code,
                                        &cfg.lock_label,
                                    );
                                    let _ =
                                        with_directory_lock(&cfg.runtime_dir, &lock_opts, || {
                                            if !stopped_bg.load(Ordering::SeqCst) {
                                                on_invalidated(&target_lease_id);
                                            }
                                            Ok(())
                                        });
                                } else {
                                    on_invalidated(&target_lease_id);
                                }
                            }
                            break;
                        }
                    }
                }
            }
        });

        Self {
            stopped,
            wake,
            thread: Some(handle),
        }
    }

    pub fn stop(&mut self) {
        self.stopped.store(true, Ordering::SeqCst);
        let (lock, cvar) = &*self.wake;
        if let Ok(mut guard) = lock.lock() {
            *guard = true;
            cvar.notify_all();
        }
        if let Some(handle) = self.thread.take() {
            let _ = handle.join();
        }
    }
}

impl Drop for HeartbeatHandle {
    fn drop(&mut self) {
        self.stop();
    }
}

static ACTIVE_WRAPPED_CHILD_PID: AtomicI32 = AtomicI32::new(0);
static RECEIVED_WRAPPER_SIGNAL: AtomicI32 = AtomicI32::new(0);
static WRAPPER_SIGNAL_GUARD_DEPTH: AtomicI32 = AtomicI32::new(0);

#[cfg(unix)]
fn forward_signal_to_child_pid(pid: libc::pid_t, sig: libc::c_int) {
    if pid > 0 {
        unsafe {
            if libc::kill(-pid, sig) != 0 {
                libc::kill(pid, sig);
            }
        }
    }
}

#[cfg(unix)]
extern "C" fn forward_wrapper_signal(sig: libc::c_int) {
    RECEIVED_WRAPPER_SIGNAL.store(sig, Ordering::SeqCst);
    let pid = ACTIVE_WRAPPED_CHILD_PID.load(Ordering::SeqCst);
    forward_signal_to_child_pid(pid, sig);
}

#[cfg(unix)]
pub struct WrapperSignalGuard {
    prev_int: libc::sigaction,
    prev_term: libc::sigaction,
    prev_hup: libc::sigaction,
}

#[cfg(not(unix))]
pub struct WrapperSignalGuard;

impl WrapperSignalGuard {
    pub fn install() -> Self {
        let prev_depth = WRAPPER_SIGNAL_GUARD_DEPTH.fetch_add(1, Ordering::SeqCst);
        if prev_depth == 0 {
            RECEIVED_WRAPPER_SIGNAL.store(0, Ordering::SeqCst);
        }
        #[cfg(unix)]
        {
            let mut sa: libc::sigaction = unsafe { std::mem::zeroed() };
            sa.sa_sigaction = forward_wrapper_signal as *const () as usize;
            sa.sa_flags = libc::SA_RESTART;
            unsafe { libc::sigemptyset(&mut sa.sa_mask) };

            let mut prev_int: libc::sigaction = unsafe { std::mem::zeroed() };
            let mut prev_term: libc::sigaction = unsafe { std::mem::zeroed() };
            let mut prev_hup: libc::sigaction = unsafe { std::mem::zeroed() };
            unsafe {
                libc::sigaction(libc::SIGINT, &sa, &mut prev_int);
                libc::sigaction(libc::SIGTERM, &sa, &mut prev_term);
                libc::sigaction(libc::SIGHUP, &sa, &mut prev_hup);
            }
            Self {
                prev_int,
                prev_term,
                prev_hup,
            }
        }
        #[cfg(not(unix))]
        {
            Self
        }
    }

    pub fn received_signal_name(&self) -> Option<&'static str> {
        #[cfg(unix)]
        {
            match RECEIVED_WRAPPER_SIGNAL.load(Ordering::SeqCst) {
                libc::SIGINT => Some("SIGINT"),
                libc::SIGTERM => Some("SIGTERM"),
                libc::SIGHUP => Some("SIGHUP"),
                _ => None,
            }
        }
        #[cfg(not(unix))]
        {
            None
        }
    }
}

impl Drop for WrapperSignalGuard {
    fn drop(&mut self) {
        let remaining = WRAPPER_SIGNAL_GUARD_DEPTH.fetch_sub(1, Ordering::SeqCst) - 1;
        if remaining <= 0 {
            ACTIVE_WRAPPED_CHILD_PID.store(0, Ordering::SeqCst);
        }
        #[cfg(unix)]
        unsafe {
            libc::sigaction(libc::SIGINT, &self.prev_int, std::ptr::null_mut());
            libc::sigaction(libc::SIGTERM, &self.prev_term, std::ptr::null_mut());
            libc::sigaction(libc::SIGHUP, &self.prev_hup, std::ptr::null_mut());
        }
    }
}

#[derive(Debug, Clone)]
pub struct SpawnWrappedResult {
    exit_code: i32,
    spawn_error: Option<String>,
}

impl SpawnWrappedResult {
    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub fn spawn_error(&self) -> Option<&str> {
        self.spawn_error.as_deref()
    }
}

/// Spawn a wrapped CLI binary (`codex` or `claude`) with inherited stdio (preserving real TTY,
/// `SIGWINCH`, colors, and interactive prompts), forwarding `SIGINT`/`SIGTERM`/`SIGHUP`, and
/// mapping `ENOENT -> 127` and signal termination via `signal_to_exit_code`.
pub fn spawn_wrapped_binary(
    command: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> SpawnWrappedResult {
    spawn_binary(command, args, cwd, env, false, None, None)
}

pub(super) fn spawn_wrapped_binary_with_stdout(
    command: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: Stdio,
) -> SpawnWrappedResult {
    spawn_binary(command, args, cwd, env, false, Some(stdout), None)
}

pub(crate) fn spawn_session_binary(
    command: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> SpawnWrappedResult {
    spawn_binary(command, args, cwd, env, true, None, None)
}

fn spawn_binary(
    command: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stop_on_parent_death: bool,
    stdout: Option<Stdio>,
    on_spawn: Option<&dyn Fn(u32)>,
) -> SpawnWrappedResult {
    let _auto_guard =
        (WRAPPER_SIGNAL_GUARD_DEPTH.load(Ordering::SeqCst) <= 0).then(WrapperSignalGuard::install);
    let prev_sig = RECEIVED_WRAPPER_SIGNAL.load(Ordering::SeqCst);
    if prev_sig != 0 {
        return SpawnWrappedResult {
            exit_code: 128 + prev_sig,
            spawn_error: None,
        };
    }

    let mut cmd = Command::new(command);
    cmd.args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .stdin(Stdio::inherit())
        .stdout(stdout.unwrap_or_else(Stdio::inherit))
        .stderr(Stdio::inherit());

    #[cfg(target_os = "linux")]
    if stop_on_parent_death {
        use std::os::unix::process::CommandExt;
        let parent_pid = std::process::id() as libc::pid_t;
        // Check parent identity after arming the signal to close the fork/prctl race.
        unsafe {
            cmd.pre_exec(move || {
                if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL, 0, 0, 0) != 0 {
                    return Err(io::Error::last_os_error());
                }
                if libc::getppid() != parent_pid {
                    return Err(io::Error::from_raw_os_error(libc::ESRCH));
                }
                Ok(())
            });
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = stop_on_parent_death;

    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(err) => {
            let code = if err.kind() == io::ErrorKind::NotFound {
                127
            } else {
                1
            };
            let msg = if err.kind() == io::ErrorKind::NotFound {
                format!("spawn {command} ENOENT: {err}")
            } else {
                err.to_string()
            };
            return SpawnWrappedResult {
                exit_code: code,
                spawn_error: Some(msg),
            };
        }
    };

    #[cfg(unix)]
    {
        let child_pid = child.id() as libc::pid_t;
        ACTIVE_WRAPPED_CHILD_PID.store(child_pid, Ordering::SeqCst);
        let now_sig = RECEIVED_WRAPPER_SIGNAL.load(Ordering::SeqCst);
        if now_sig != 0 {
            forward_signal_to_child_pid(child_pid, now_sig);
        }
    }
    if let Some(on_spawn) = on_spawn {
        on_spawn(child.id());
    }
    let status = loop {
        match child.wait() {
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            other => break other,
        }
    };
    ACTIVE_WRAPPED_CHILD_PID.store(0, Ordering::SeqCst);

    match status {
        Ok(st) => {
            let code = exit_status_to_code(st);
            SpawnWrappedResult {
                exit_code: code,
                spawn_error: None,
            }
        }
        Err(err) => SpawnWrappedResult {
            exit_code: 1,
            spawn_error: Some(err.to_string()),
        },
    }
}

fn exit_status_to_code(st: std::process::ExitStatus) -> i32 {
    if let Some(c) = st.code() {
        c
    } else {
        #[cfg(unix)]
        {
            if let Some(sig) = st.signal() {
                let name = match sig {
                    libc::SIGINT => "SIGINT",
                    libc::SIGTERM => "SIGTERM",
                    libc::SIGHUP => "SIGHUP",
                    _ => "",
                };
                if name.is_empty() {
                    1
                } else {
                    signal_to_exit_code(name)
                }
            } else {
                1
            }
        }
        #[cfg(not(unix))]
        {
            1
        }
    }
}

pub(super) const MAX_CAPTURED_STDIN_BYTES: usize = 4 * 1024 * 1024;
const MAX_STDERR_SCAN_LINE_BYTES: usize = 8 * 1024;

#[derive(Debug, Default)]
pub(super) struct CapturedStdinState {
    pub bytes: Vec<u8>,
    pub eof: bool,
    pub overflow: bool,
}

pub(super) enum TeeStdinMode {
    Inherit,
    CaptureAndForward(Arc<(Mutex<CapturedStdinState>, Condvar)>),
    Replay(Vec<u8>),
    Null,
}

const MAX_STDOUT_JSON_LINE_BYTES: usize = 64 * 1024;

pub(crate) fn is_codex_json_preamble_line(line: &str) -> bool {
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return true;
    }
    let Ok(val) = serde_json::from_str::<Value>(trimmed) else {
        return false;
    };
    val.as_object()
        .and_then(|o| o.get("type"))
        .and_then(Value::as_str)
        .is_some_and(|t| {
            matches!(
                t,
                "thread.started" | "turn.started" | "turn.failed" | "error"
            )
        })
}

#[derive(Debug, Clone)]
pub(super) struct SpawnWrappedTeeResult {
    exit_code: i32,
    spawn_error: Option<String>,
    stdout_bytes: u64,
    has_non_preamble_json_output: bool,
    classified_failure: Option<CodexExecFailureMatch>,
}

impl SpawnWrappedTeeResult {
    pub(super) fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub(super) fn spawn_error(&self) -> Option<&str> {
        self.spawn_error.as_deref()
    }

    pub(super) fn stdout_bytes(&self) -> u64 {
        self.stdout_bytes
    }

    pub(super) fn has_non_preamble_json_output(&self) -> bool {
        self.has_non_preamble_json_output
    }

    pub(super) fn classified_failure(&self) -> Option<&CodexExecFailureMatch> {
        self.classified_failure.as_ref()
    }
}

/// Spawn a non-interactive wrapped binary (e.g. `codex exec`), streaming `stdout` and `stderr`
/// directly to the parent streams in real time while counting `stdout` bytes, scanning `stderr`
/// lines for seat/credit/quota failures, and optionally capturing/replaying piped `stdin`.
pub(super) fn spawn_wrapped_binary_tee(
    command: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_mode: TeeStdinMode,
) -> SpawnWrappedTeeResult {
    let _auto_guard =
        (WRAPPER_SIGNAL_GUARD_DEPTH.load(Ordering::SeqCst) <= 0).then(WrapperSignalGuard::install);
    let prev_sig = RECEIVED_WRAPPER_SIGNAL.load(Ordering::SeqCst);
    if prev_sig != 0 {
        return SpawnWrappedTeeResult {
            exit_code: 128 + prev_sig,
            spawn_error: None,
            stdout_bytes: 0,
            has_non_preamble_json_output: false,
            classified_failure: None,
        };
    }

    let stdin_stdio = match stdin_mode {
        TeeStdinMode::Inherit => Stdio::inherit(),
        TeeStdinMode::Null => Stdio::null(),
        TeeStdinMode::CaptureAndForward(_) | TeeStdinMode::Replay(_) => Stdio::piped(),
    };

    let mut cmd = Command::new(command);
    cmd.args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .stdin(stdin_stdio)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(err) => {
            let code = if err.kind() == io::ErrorKind::NotFound {
                127
            } else {
                1
            };
            let msg = if err.kind() == io::ErrorKind::NotFound {
                format!("spawn {command} ENOENT: {err}")
            } else {
                err.to_string()
            };
            return SpawnWrappedTeeResult {
                exit_code: code,
                spawn_error: Some(msg),
                stdout_bytes: 0,
                has_non_preamble_json_output: false,
                classified_failure: None,
            };
        }
    };

    #[cfg(unix)]
    {
        let child_pid = child.id() as libc::pid_t;
        ACTIVE_WRAPPED_CHILD_PID.store(child_pid, Ordering::SeqCst);
        let now_sig = RECEIVED_WRAPPER_SIGNAL.load(Ordering::SeqCst);
        if now_sig != 0 {
            forward_signal_to_child_pid(child_pid, now_sig);
        }
    }

    let replay_stdin_handle = match stdin_mode {
        TeeStdinMode::CaptureAndForward(shared_state) => {
            let mut child_stdin = child.stdin.take();
            let _ = thread::spawn(move || {
                let mut parent_stdin = io::stdin();
                let mut buf = [0u8; 8192];
                loop {
                    match parent_stdin.read(&mut buf) {
                        Ok(0) => {
                            drop(child_stdin);
                            let (lock, cvar) = &*shared_state;
                            if let Ok(mut guard) = lock.lock() {
                                guard.eof = true;
                                cvar.notify_all();
                            }
                            break;
                        }
                        Ok(n) => {
                            let slice = &buf[..n];
                            if let Some(ref mut w) = child_stdin {
                                if w.write_all(slice).is_err() || w.flush().is_err() {
                                    child_stdin = None;
                                }
                            }
                            let (lock, _) = &*shared_state;
                            if let Ok(mut guard) = lock.lock() {
                                if !guard.overflow {
                                    if guard.bytes.len() + n <= MAX_CAPTURED_STDIN_BYTES {
                                        guard.bytes.extend_from_slice(slice);
                                    } else {
                                        guard.overflow = true;
                                        guard.bytes.clear();
                                    }
                                }
                            }
                        }
                        Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                        Err(_) => {
                            drop(child_stdin);
                            let (lock, cvar) = &*shared_state;
                            if let Ok(mut guard) = lock.lock() {
                                guard.eof = true;
                                cvar.notify_all();
                            }
                            break;
                        }
                    }
                }
            });
            None
        }
        TeeStdinMode::Replay(bytes) => {
            let child_stdin = child.stdin.take();
            Some(thread::spawn(move || {
                if let Some(mut w) = child_stdin {
                    let _ = w.write_all(&bytes);
                    let _ = w.flush();
                }
            }))
        }
        TeeStdinMode::Inherit | TeeStdinMode::Null => None,
    };

    let stdout_handle = child.stdout.take().map(|mut reader| {
        thread::spawn(move || -> (u64, bool) {
            let mut out = io::stdout();
            let mut buf = [0u8; 8192];
            let mut total = 0u64;
            let mut has_non_preamble = false;
            let mut line_buf: Vec<u8> = Vec::new();
            let mut line_overflow = false;
            loop {
                match reader.read(&mut buf) {
                    Ok(0) => break,
                    Ok(n) => {
                        total = total.saturating_add(n as u64);
                        let _ = out.write_all(&buf[..n]);
                        let _ = out.flush();
                        if !has_non_preamble {
                            for &b in &buf[..n] {
                                if b == b'\n' {
                                    if line_overflow
                                        || !is_codex_json_preamble_line(&String::from_utf8_lossy(
                                            &line_buf,
                                        ))
                                    {
                                        has_non_preamble = true;
                                        line_buf.clear();
                                        break;
                                    }
                                    line_buf.clear();
                                    line_overflow = false;
                                } else if line_buf.len() < MAX_STDOUT_JSON_LINE_BYTES {
                                    line_buf.push(b);
                                } else {
                                    line_overflow = true;
                                }
                            }
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(_) => break,
                }
            }
            if !has_non_preamble
                && (line_overflow
                    || (!line_buf.is_empty()
                        && !is_codex_json_preamble_line(&String::from_utf8_lossy(&line_buf))))
            {
                has_non_preamble = true;
            }
            (total, has_non_preamble)
        })
    });

    let stderr_handle = child.stderr.take().map(|mut reader| {
        thread::spawn(move || -> Option<CodexExecFailureMatch> {
            let mut err_out = io::stderr();
            let mut buf = [0u8; 8192];
            let mut line_buf = Vec::new();
            let mut classifier = CodexExecStderr::default();
            loop {
                match reader.read(&mut buf) {
                    Ok(0) => break,
                    Ok(n) => {
                        let slice = &buf[..n];
                        let _ = err_out.write_all(slice);
                        let _ = err_out.flush();
                        for &b in slice {
                            if b == b'\n' || b == b'\r' {
                                if !line_buf.is_empty() {
                                    let line = String::from_utf8_lossy(&line_buf);
                                    classifier.push(&line);
                                    line_buf.clear();
                                }
                            } else if line_buf.len() < MAX_STDERR_SCAN_LINE_BYTES {
                                line_buf.push(b);
                            }
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(_) => break,
                }
            }
            if !line_buf.is_empty() {
                let line = String::from_utf8_lossy(&line_buf);
                classifier.push(&line);
            }
            classifier.finish()
        })
    });

    let status = loop {
        match child.wait() {
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            other => break other,
        }
    };
    ACTIVE_WRAPPED_CHILD_PID.store(0, Ordering::SeqCst);

    if let Some(h) = replay_stdin_handle {
        let _ = h.join();
    }
    let (stdout_bytes, has_non_preamble_json_output) = stdout_handle
        .and_then(|h| h.join().ok())
        .unwrap_or((0, false));
    let classified_failure = stderr_handle.and_then(|h| h.join().ok()).flatten();

    match status {
        Ok(st) => SpawnWrappedTeeResult {
            exit_code: exit_status_to_code(st),
            spawn_error: None,
            stdout_bytes,
            has_non_preamble_json_output,
            classified_failure,
        },
        Err(err) => SpawnWrappedTeeResult {
            exit_code: 1,
            spawn_error: Some(err.to_string()),
            stdout_bytes,
            has_non_preamble_json_output,
            classified_failure,
        },
    }
}

pub fn pid_is_alive_default(pid: u32) -> bool {
    default_is_pid_alive(pid)
}

/// Resolve the Codex runtime root directory (`PDD_CODEX_RUNTIME_ROOT` or `<state>/codex-runtime`).
pub fn resolve_codex_runtime_root(
    env: &BTreeMap<String, String>,
    tmp_root: Option<&Path>,
) -> PathBuf {
    if let Some(tr) = tmp_root {
        return tr.to_path_buf();
    }
    if let Some(ov) = env
        .get("PDD_CODEX_RUNTIME_ROOT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(ov);
    }
    resolve_pdd_state_base(env).join("codex-runtime")
}

/// Resolve the per-user shared machine runtime directory (`<runtimeRoot>/pdd-codex-<uid>`).
pub fn shared_codex_runtime_dir_path(
    env: &BTreeMap<String, String>,
    tmp_root: Option<&Path>,
    uid: Option<u32>,
) -> PathBuf {
    let root = resolve_absolute(&resolve_codex_runtime_root(env, tmp_root));
    let eff_uid = uid.unwrap_or_else(current_uid);
    root.join(format!("pdd-codex-{eff_uid}"))
}

pub(crate) fn is_safe_readable_dir(dir_path: &Path, expected_uid: Option<u32>) -> bool {
    let Ok(st) = fs::symlink_metadata(dir_path) else {
        return false;
    };
    if st.file_type().is_symlink() || !st.file_type().is_dir() {
        return false;
    }
    if let Some(uid) = expected_uid {
        if metadata_uid(&st) != uid {
            return false;
        }
    }
    true
}

pub(crate) fn read_safe_json_regular_file(
    file_path: &Path,
    expected_uid: Option<u32>,
) -> Option<Map<String, Value>> {
    let st = fs::symlink_metadata(file_path).ok()?;
    if st.file_type().is_symlink() || !st.file_type().is_file() {
        return None;
    }
    if let Some(uid) = expected_uid {
        if metadata_uid(&st) != uid {
            return None;
        }
    }
    let mut ropts = OpenOptions::new();
    ropts.read(true);
    open_options_nofollow(&mut ropts);
    let mut file = ropts.open(file_path).ok()?;
    let fst = file.metadata().ok()?;
    if !fst.file_type().is_file() {
        return None;
    }
    if let Some(uid) = expected_uid {
        if metadata_uid(&fst) != uid {
            return None;
        }
    }
    let mut content = String::new();
    file.read_to_string(&mut content).ok()?;
    serde_json::from_str::<Value>(&content)
        .ok()?
        .as_object()
        .cloned()
}

fn list_live_pids_read_only(
    pids_dir: &Path,
    is_pid_alive: &dyn Fn(u32) -> bool,
    expected_uid: Option<u32>,
) -> Vec<u32> {
    if !is_safe_readable_dir(pids_dir, expected_uid) {
        return Vec::new();
    }
    let Ok(entries) = fs::read_dir(pids_dir) else {
        return Vec::new();
    };
    let mut seen = BTreeSet::new();
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        if name.is_empty() || !name.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        let Ok(pid_num) = name.parse::<u32>() else {
            continue;
        };
        if pid_num == 0 {
            continue;
        }
        if is_pid_alive(pid_num) {
            seen.insert(pid_num);
        }
    }
    seen.into_iter().collect()
}

pub(crate) fn build_runtime_lease_snapshot(
    meta: &Map<String, Value>,
    mode: &str,
    pinned: bool,
    live_sessions: usize,
) -> Value {
    json!({
        "mode": mode,
        "pinned": pinned,
        "lease_id": meta.get("lease_id").and_then(Value::as_str),
        "account_id": meta.get("account_id").and_then(Value::as_str),
        "label": meta.get("label").and_then(Value::as_str),
        "is_owner": meta.get("is_owner").and_then(Value::as_bool),
        "shared": meta.get("shared").and_then(Value::as_bool),
        "owner_login": meta.get("owner_login").and_then(Value::as_str),
        "auto_rotate": meta.get("auto_rotate").and_then(Value::as_bool).unwrap_or(!pinned),
        "expires_at": meta.get("expires_at").and_then(Value::as_str),
        "live_sessions": live_sessions as u64,
    })
}

/// Optional overrides for `read_live_codex_runtime_leases_with_options`.
pub struct ReadLiveCodexLeasesOptions<'a> {
    pub env: &'a BTreeMap<String, String>,
    pub tmp_root: Option<&'a Path>,
    pub uid: Option<u32>,
    pub expected_uid: Option<Option<u32>>,
    pub is_pid_alive: Option<&'a dyn Fn(u32) -> bool>,
}

/// Strictly read-only inspection of live `pdd-codex` runtime leases (shared + pinned).
/// Never creates directories, acquires locks, mutates PID files, follows symlinks,
/// reads foreign-owned entries, or opens `auth.json`.
pub fn read_live_codex_runtime_leases_with_options(
    opts: &ReadLiveCodexLeasesOptions<'_>,
) -> Vec<Value> {
    let expected_uid = match opts.expected_uid {
        Some(explicit) => explicit,
        None => Some(current_uid()),
    };
    let is_pid_alive: &dyn Fn(u32) -> bool = opts.is_pid_alive.unwrap_or(&default_is_pid_alive);

    let root = resolve_absolute(&resolve_codex_runtime_root(opts.env, opts.tmp_root));
    let shared_dir = shared_codex_runtime_dir_path(opts.env, opts.tmp_root, opts.uid);
    read_live_runtime_leases_in(
        &root,
        &shared_dir,
        "pdd-codex-pin-",
        expected_uid,
        is_pid_alive,
        false,
    )
}

fn settings_file_pid_alive(
    sessions_dir: &Path,
    is_pid_alive: &dyn Fn(u32) -> bool,
    expected_uid: Option<u32>,
) -> bool {
    if !is_safe_readable_dir(sessions_dir, expected_uid) {
        return false;
    }
    let Ok(entries) = fs::read_dir(sessions_dir) else {
        return false;
    };
    entries.flatten().any(|ent| {
        let name = ent.file_name().to_string_lossy().into_owned();
        name.strip_prefix("settings-")
            .and_then(|rest| rest.split('-').next())
            .and_then(|pid| pid.parse::<u32>().ok())
            .is_some_and(|pid| pid > 0 && is_pid_alive(pid))
    })
}

/// Read-only scan of one wrapper runtime root: the shared session dir plus pinned
/// `<pin_prefix>*` dirs. With `settings_pid_fallback`, a pinned dir whose lease has
/// no `pid` (older `pdd-claude`) is live when a `sessions/settings-<pid>-*.json`
/// names a live PID.
pub(crate) fn read_live_runtime_leases_in(
    root: &Path,
    shared_dir: &Path,
    pin_prefix: &str,
    expected_uid: Option<u32>,
    is_pid_alive: &dyn Fn(u32) -> bool,
    settings_pid_fallback: bool,
) -> Vec<Value> {
    if !is_safe_readable_dir(root, expected_uid) {
        return Vec::new();
    }

    let mut results = Vec::new();
    if is_safe_readable_dir(shared_dir, expected_uid) {
        if let Some(meta) =
            read_safe_json_regular_file(&shared_dir.join("lease.json"), expected_uid)
        {
            if meta.get("invalidated").and_then(Value::as_bool) != Some(true) {
                let pids_dir = shared_dir.join("pids");
                let lease_id = meta
                    .get("lease_id")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty());
                let live_pids: Vec<u32> =
                    list_live_pids_read_only(&pids_dir, is_pid_alive, expected_uid)
                        .into_iter()
                        .filter(|&pid| match lease_id {
                            Some(lid) => read_safe_json_regular_file(
                                &pids_dir.join(pid.to_string()),
                                expected_uid,
                            )
                            .and_then(|entry| {
                                entry
                                    .get("lease_id")
                                    .and_then(Value::as_str)
                                    .map(str::trim)
                                    .filter(|s| !s.is_empty())
                                    .map(str::to_owned)
                            })
                            .is_none_or(|holder_lid| holder_lid == lid),
                            None => true,
                        })
                        .collect();
                if !live_pids.is_empty() {
                    results.push(build_runtime_lease_snapshot(
                        &meta,
                        "shared",
                        false,
                        live_pids.len(),
                    ));
                }
            }
        }
    }

    if let Ok(entries) = fs::read_dir(root) {
        for ent in entries.flatten() {
            let name = ent.file_name().to_string_lossy().into_owned();
            if !name.starts_with(pin_prefix) {
                continue;
            }
            let pin_dir = root.join(&name);
            if !is_safe_readable_dir(&pin_dir, expected_uid) {
                continue;
            }
            let Some(meta) = read_safe_json_regular_file(&pin_dir.join("lease.json"), expected_uid)
            else {
                continue;
            };
            let pids_from_dir =
                list_live_pids_read_only(&pin_dir.join("pids"), is_pid_alive, expected_uid);
            let mut live_sessions = pids_from_dir.len();
            if live_sessions == 0 {
                if let Some(pid_u64) = meta.get("pid").and_then(Value::as_u64) {
                    if pid_u64 > 0 && pid_u64 <= u64::from(u32::MAX) && is_pid_alive(pid_u64 as u32)
                    {
                        live_sessions = 1;
                    }
                } else if settings_pid_fallback
                    && settings_file_pid_alive(
                        &pin_dir.join("sessions"),
                        is_pid_alive,
                        expected_uid,
                    )
                {
                    live_sessions = 1;
                }
            }
            if live_sessions > 0 {
                results.push(build_runtime_lease_snapshot(
                    &meta,
                    "pinned",
                    true,
                    live_sessions,
                ));
            }
        }
    }

    results
}

/// Strictly read-only scan of live `pdd-agy` lease groups (`agy-runtime/lease-*/lease.json`).
/// Never follows symlinks, mutates files, or counts invalidated/dead lease groups.
pub(crate) fn read_live_agy_runtime_leases_in(
    root: &Path,
    expected_uid: Option<u32>,
    is_pid_alive: &dyn Fn(u32) -> bool,
) -> Vec<Value> {
    if !is_safe_readable_dir(root, expected_uid) {
        return Vec::new();
    }
    let Ok(entries) = fs::read_dir(root) else {
        return Vec::new();
    };
    let mut results = Vec::new();
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        if !name.starts_with("lease-") {
            continue;
        }
        let dir = root.join(&name);
        if !is_safe_readable_dir(&dir, expected_uid) {
            continue;
        }
        let Some(meta) = read_safe_json_regular_file(&dir.join("lease.json"), expected_uid) else {
            continue;
        };
        if meta.get("invalidated").and_then(Value::as_bool) == Some(true) {
            continue;
        }
        let live_pids = list_live_pids_read_only(&dir.join("pids"), is_pid_alive, expected_uid);
        if !live_pids.is_empty() {
            results.push(build_runtime_lease_snapshot(
                &meta,
                "agy",
                false,
                live_pids.len(),
            ));
        }
    }
    results
}

/// Strictly read-only inspection of live `pdd-codex` runtime leases with default host UID/PID checks.
pub fn read_live_codex_runtime_leases(
    env: &BTreeMap<String, String>,
    tmp_root: Option<&Path>,
    uid: Option<u32>,
) -> Vec<Value> {
    read_live_codex_runtime_leases_with_options(&ReadLiveCodexLeasesOptions {
        env,
        tmp_root,
        uid,
        expected_uid: None,
        is_pid_alive: None,
    })
}

pub(crate) fn metadata_uid(meta: &std::fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        meta.uid()
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0
    }
}

#[cfg(test)]
mod heartbeat_tests {
    use super::{HeartbeatConfig, HeartbeatHandle};
    use std::collections::BTreeMap;
    use std::fs;
    use std::thread;
    use std::time::{Duration, Instant};

    #[test]
    fn fixed_heartbeat_stops_when_the_shared_lease_changes() {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("lease.json");
        fs::write(&path, r#"{"lease_id":"fixture-replacement"}"#).unwrap();
        let worker = HeartbeatHandle::start_for_current_lease(
            HeartbeatConfig {
                initial_lease_id: "fixture-original".to_string(),
                lease_path: path,
                runtime_dir: temp.path().to_owned(),
                shared: true,
                lock_name: ".lock".to_string(),
                lock_label: "fixture".to_string(),
                timeout_code: "runtime_lock_timeout".to_string(),
                interval_ms: 10,
                min_spacing_ratio: 0.0,
                jitter_cap_ms: 0,
                jitter_ratio: 0.0,
                heartbeat_timeout_ms: 100,
                cwd: temp.path().to_owned(),
                env: BTreeMap::from([("PDD_ACCOUNTS_URL".to_string(), "invalid-url".to_string())]),
            },
            |_, _| {},
            |_| {},
        );
        let thread = worker.thread.as_ref().unwrap();
        let deadline = Instant::now() + Duration::from_secs(2);
        while !thread.is_finished() && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(10));
        }
        assert!(
            thread.is_finished(),
            "older holder kept heartbeating the shared runtime"
        );
    }

    #[test]
    fn misplaced_wrapper_flag_detection_and_formatting() {
        use super::{
            detect_misplaced_wrapper_flag, format_wrapper_flag_hint, parse_wrapper_leading_args,
            write_misplaced_wrapper_flag_hint, WrapperInvocation,
        };

        let s = |xs: &[&str]| xs.iter().map(|v| (*v).to_string()).collect::<Vec<_>>();

        assert_eq!(
            detect_misplaced_wrapper_flag(&s(&["--full-auto", "--account", "team-a"])),
            Some("--account <label>")
        );
        assert_eq!(
            detect_misplaced_wrapper_flag(&s(&["--full-auto", "--account=secret-123"])),
            Some("--account <label>")
        );
        assert_eq!(
            detect_misplaced_wrapper_flag(&s(&["--print", "--no-credits"])),
            Some("--no-credits")
        );
        assert_eq!(
            detect_misplaced_wrapper_flag(&s(&["--model", "opus", "--allow-credits"])),
            Some("--allow-credits")
        );
        assert_eq!(
            detect_misplaced_wrapper_flag(&s(&["--conversation", "c-1", "--pdd-help"])),
            Some("--pdd-help")
        );
        assert_eq!(
            detect_misplaced_wrapper_flag(&s(&["--full-auto", "--", "--account", "team-a"])),
            None
        );
        assert_eq!(
            detect_misplaced_wrapper_flag(&s(&["--", "--no-credits"])),
            None
        );
        assert_eq!(
            detect_misplaced_wrapper_flag(&s(&["--print", "--account-id", "123"])),
            None
        );

        assert_eq!(
            format_wrapper_flag_hint("codex", "--account <label>"),
            "Hint: put --account <label> right after pdd codex, before codex flags."
        );
        assert_eq!(
            format_wrapper_flag_hint("claude", "--no-credits"),
            "Hint: put --no-credits right after pdd claude, before claude flags."
        );
        assert_eq!(
            format_wrapper_flag_hint("agy", "--pdd-help"),
            "Hint: put --pdd-help right after pdd agy, before agy flags."
        );

        // Standalone mode consumes `--` after leading flags when followed by a known option;
        // tokens after that consumed separator must NOT be treated as misplaced flags.
        let standalone_sep = parse_wrapper_leading_args(
            &s(&["--no-credits", "--", "--account", "team-a"]),
            |tok| tok == "--account",
            "missing",
            "missing",
            "invalid_args",
            2,
            WrapperInvocation::Standalone,
        )
        .unwrap();
        assert_eq!(standalone_sep.rest_args(), &s(&["--account", "team-a"]));
        assert_eq!(standalone_sep.misplaced_wrapper_flag(), None);

        // Leading flag followed by tool flags with no misplaced wrapper flag produces None.
        let leading_only = parse_wrapper_leading_args(
            &s(&["--account", "team-a", "--full-auto"]),
            |_| false,
            "missing",
            "missing",
            "invalid_args",
            2,
            WrapperInvocation::Subcommand,
        )
        .unwrap();
        assert_eq!(leading_only.misplaced_wrapper_flag(), None);

        // Leading flag followed by tool flags AND another wrapper flag detects the misplaced one.
        let mixed = parse_wrapper_leading_args(
            &s(&["--no-credits", "--full-auto", "--account=secret"]),
            |_| false,
            "missing",
            "missing",
            "invalid_args",
            2,
            WrapperInvocation::Subcommand,
        )
        .unwrap();
        assert_eq!(mixed.misplaced_wrapper_flag(), Some("--account <label>"));

        let mut buf = Vec::new();
        write_misplaced_wrapper_flag_hint(
            &mut buf,
            "codex",
            Some("--account <label>"),
            0,
            None,
            None,
        );
        assert!(buf.is_empty(), "exit 0 must not print hint");

        write_misplaced_wrapper_flag_hint(
            &mut buf,
            "codex",
            Some("--account <label>"),
            127,
            Some("ENOENT"),
            None,
        );
        assert!(buf.is_empty(), "spawn error must not print hint");

        write_misplaced_wrapper_flag_hint(
            &mut buf,
            "codex",
            Some("--account <label>"),
            130,
            None,
            Some("SIGINT"),
        );
        assert!(buf.is_empty(), "signal exit must not print hint");

        write_misplaced_wrapper_flag_hint(
            &mut buf,
            "codex",
            Some("--account <label>"),
            2,
            None,
            None,
        );
        assert_eq!(
            String::from_utf8(buf).unwrap(),
            "Hint: put --account <label> right after pdd codex, before codex flags.\n"
        );
    }

    #[test]
    fn heartbeat_seat_updates_handles_both_nested_and_top_level_account_id() {
        use super::heartbeat_seat_updates;
        use serde_json::{json, Value};
        // Shape A: nested account.account_id alongside seat metadata
        let nested_reply = json!({
            "lease_id": "lse_1",
            "account": {
                "account_id": "acc_nested_2",
                "label": "seat-b",
                "is_owner": false,
                "owner_login": "teammate-b"
            }
        });
        let nested_updates = heartbeat_seat_updates(Some("acc_1"), &nested_reply);
        assert_eq!(nested_updates["account_id"], "acc_nested_2");
        assert_eq!(nested_updates["label"], "seat-b");
        assert_eq!(nested_updates["is_owner"], false);
        assert_eq!(nested_updates["owner_login"], "teammate-b");

        // Shape B: top-level account_id with nested account metadata object (live gateway wire shape)
        let split_reply = json!({
            "lease_id": "lse_1",
            "account_id": "acc_split_2",
            "account": {
                "label": "seat-owner",
                "is_owner": true,
                "owner_login": null
            }
        });
        let split_updates = heartbeat_seat_updates(Some("acc_1"), &split_reply);
        assert_eq!(split_updates["account_id"], "acc_split_2");
        assert_eq!(split_updates["label"], "seat-owner");
        assert_eq!(split_updates["is_owner"], true);
        assert_eq!(split_updates["owner_login"], Value::Null);
    }

    #[test]
    fn strip_pdd_env_and_herdr_wrapper_are_case_insensitive_on_windows() {
        let mut env = BTreeMap::from([
            ("Herdr_Pdd_Wrapper".to_string(), "agy".to_string()),
            ("pdd_token".to_string(), "secret".to_string()),
            ("PATH".to_string(), "/usr/bin".to_string()),
        ]);
        let stripped = crate::wrappers::session::strip_pdd_env_for_platform(&env, true);
        assert_eq!(
            stripped,
            BTreeMap::from([("PATH".to_string(), "/usr/bin".to_string())])
        );
        crate::wrappers::session::remove_env_key_for_platform(&mut env, "HERDR_PDD_WRAPPER", true);
        assert!(!env.contains_key("Herdr_Pdd_Wrapper"));
        assert!(env.contains_key("PATH"));
    }
}
