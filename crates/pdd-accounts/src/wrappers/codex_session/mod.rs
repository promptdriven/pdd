// Prompt: prompts/cli/pdd-codex.prompt.md

//! Dedicated PDD Codex launcher (`pdd-codex`).
//!
//! Shares one `~/.codex` home + one PID-refcounted runtime dir per machine, passes gateway
//! routing via `-c` flags, and cleans up `auth.json` + lease on last exit without touching
//! personal `~/.codex/auth.json`.

use super::session::{
    assert_safe_runtime_dir, metadata_uid, parse_wrapper_leading_args, read_safe_json_regular_file,
    strip_pdd_env, sweep_live_pids, HeartbeatConfig, HeartbeatHandle, WrapperInvocation,
    DEFAULT_HEARTBEAT_INTERVAL_MS, MIN_REUSABLE_LEASE_REMAINING_MS,
};
pub use super::session::{resolve_codex_runtime_root, shared_codex_runtime_dir_path};
use crate::cloud::classify::{is_local_reauth_unresolved, is_reauth_required_account};
use crate::cloud::client::release_cloud_lease;
use crate::cloud::state::{
    local_codex_home, read_cloud_accounts_state, write_cloud_accounts_state, StateUpdate,
};
use crate::codex_proxy::{purge_all_codex_catalog_cache, purge_codex_catalog_cache_for_account};
use crate::config::codex_gateway::{
    build_gateway_auth_json_for_seat, codex_runtime_auth_matches_lease,
    codex_seat_scoped_ids_enabled, resolve_codex_gateway_endpoints, stop_codex_app_server_daemon,
    stop_codex_app_server_daemon_if_running, sync_managed_codex_home_links,
    validate_codex_config_overrides,
};
use crate::config::codex_mirror::{
    ensure_user_codex_home_baseline, needs_codex_config_writeback_normalization,
    normalize_codex_config_writeback, write_back_new_codex_runtime_entries,
    STABLE_HERDR_HOOK_MARKER_FILE,
};
use crate::config::codex_rollout_repair::{
    pane_process_is_alive, sweep_orphaned_codex_pane_dirs_with, CodexHistory,
};
use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
use crate::core::types::{
    iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError,
};
use crate::leases::{
    extract_preferred_unavailable_fallback, is_paid_credits_lease_reply, lease_cloud_account,
    LeaseRequest, PreferredUnavailableFallback,
};
use crate::wrappers::session::default_is_pid_alive;
use pdd_infra::fs_safe::{
    create_private_dir_atomic, current_uid, resolve_absolute, unlink_quiet, write_atomic_private,
};
use pdd_infra::redact::remember_secret;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::UNIX_EPOCH;
use uuid::Uuid;

mod hygiene;
#[cfg(test)]
mod tests;

pub(in crate::wrappers) use hygiene::{
    activate_stable_herdr_hooks, deactivate_stable_herdr_hooks, record_codex_herdr_pane,
};
pub use hygiene::{
    gc_abandoned_codex_runtime_dirs, plan_codex_runtime_home_hygiene, AbandonedDirSnapshot,
    PlanCodexRuntimeHomeHygieneInput, PlanCodexRuntimeHomeHygieneOutput, RuntimeEntrySnapshot,
};
use hygiene::{has_live_herdr_holder, restore_hooks_symlink_unlocked, stable_pinned_slot_dir};

pub const DEFAULT_CODEX_WARM_LEASE_GRACE_SECS: u64 = 120;
const MAX_CODEX_WARM_LEASE_GRACE_SECS: u64 = 600;
const ABANDONED_LOGIN_GC_AGE_SECS: i64 = 1800;

const NO_LEASE_TOP_FLAGS: &[&str] = &["--version", "-V", "--help", "-h"];
pub(crate) const NO_LEASE_SUBCOMMANDS: &[&str] = &[
    "help",
    "completion",
    "update",
    "sandbox",
    "app",
    "doctor",
    "debug",
];
pub(crate) const LOCAL_MCP_SUBCOMMANDS: &[&str] = &["add", "remove", "list", "get"];
pub(crate) const LOCAL_OFFLINE_SUBCOMMANDS: &[&str] = &[
    "features",
    "apply",
    "a",
    "archive",
    "unarchive",
    "delete",
    "migrate-rollouts",
    "migrate-nfs-db",
    "queue",
];
const CODEX_GLOBAL_VALUE_FLAGS: &[&str] = &[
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
    "--env",
    "--color",
];
const CODEX_GLOBAL_BOOL_FLAGS: &[&str] = &[
    "--strict-config",
    "--oss",
    "--approve-for-me",
    "--dangerously-bypass-approvals-and-sandbox",
    "--dangerously-bypass-hook-trust",
    "--worktree",
    "--search",
    "--no-alt-screen",
    "--no-daemon",
    "--full-auto",
    "--cloud",
];

pub const PDD_CODEX_HELP_TEXT: &str = "\
pdd codex — Launch Codex through your PDD Cloud account pool.

Usage:
  pdd codex [CODEX_ARGS...]
  pdd codex --account <label> [CODEX_ARGS...]
  pdd codex logout
  pdd codex --pdd-help

Behavior:
  - Leaves your personal ~/.codex/auth.json and stock `codex` untouched.
  - Keeps your ~/.codex/config.toml, chats, skills, plugins, and MCP servers.
  - Shares one temporary runtime folder and PDD Cloud lease across sessions,
    and auto-rotates on quota limits (unless --account is set).
  - Removes temporary runtime auth and revokes the lease on last session exit.

Enroll with: pdd accounts add --provider codex  (alias: pdd-codex --account <label>)
";

fn is_known_codex_or_wrapper_option(token: &str) -> bool {
    if token.is_empty() {
        return false;
    }
    if token == "--"
        || token == "--account"
        || token.starts_with("--account=")
        || token == "--allow-credits"
        || token == "--no-credits"
        || token == "--pdd-help"
    {
        return true;
    }
    let flag_name = if token.starts_with('-') {
        token.split('=').next().unwrap_or(token)
    } else {
        token
    };
    NO_LEASE_TOP_FLAGS.contains(&flag_name)
        || CODEX_GLOBAL_VALUE_FLAGS.contains(&flag_name)
        || CODEX_GLOBAL_BOOL_FLAGS.contains(&flag_name)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedCodexArgs {
    preferred_account: Option<String>,
    allow_paid_credits: Option<bool>,
    show_pdd_help: bool,
    codex_args: Vec<String>,
    misplaced_wrapper_flag: Option<&'static str>,
}

impl ParsedCodexArgs {
    pub fn preferred_account(&self) -> Option<&str> {
        self.preferred_account.as_deref()
    }

    pub fn allow_paid_credits(&self) -> Option<bool> {
        self.allow_paid_credits
    }

    pub fn show_pdd_help(&self) -> bool {
        self.show_pdd_help
    }

    pub fn codex_args(&self) -> &[String] {
        &self.codex_args
    }

    pub fn misplaced_wrapper_flag(&self) -> Option<&'static str> {
        self.misplaced_wrapper_flag
    }
}

pub fn parse_pdd_codex_args(argv: &[String]) -> Result<ParsedCodexArgs, CloudAccountsError> {
    parse_codex_args(argv, WrapperInvocation::Standalone)
}

pub(crate) fn parse_codex_args(
    argv: &[String],
    invocation: WrapperInvocation,
) -> Result<ParsedCodexArgs, CloudAccountsError> {
    let parsed = parse_wrapper_leading_args(
        argv,
        is_known_codex_or_wrapper_option,
        "Missing account label after --account.",
        "Missing account label after --account=.",
        "invalid_argument",
        2,
        invocation,
    )?;
    let allow_paid_credits = parsed.allow_paid_credits();
    let misplaced_wrapper_flag = parsed.misplaced_wrapper_flag();
    let (preferred_account, show_pdd_help, codex_args) = parsed.into_parts();
    if !show_pdd_help {
        validate_codex_config_overrides(&codex_args)?;
    }
    Ok(ParsedCodexArgs {
        preferred_account,
        allow_paid_credits,
        show_pdd_help,
        codex_args,
        misplaced_wrapper_flag,
    })
}

pub(crate) struct CodexInvocation {
    subcommand: String,
    sub_args: Vec<String>,
    has_help_or_version: bool,
}

impl CodexInvocation {
    pub(crate) fn subcommand(&self) -> &str {
        &self.subcommand
    }

    pub(crate) fn sub_args(&self) -> &[String] {
        &self.sub_args
    }

    pub(super) fn resume_id(&self) -> Option<&str> {
        if !matches!(self.subcommand.as_str(), "resume" | "fork") {
            return None;
        }
        let mut args = self.sub_args.iter();
        while let Some(arg) = args.next() {
            let flag = arg.split_once('=').map_or(arg.as_str(), |(name, _)| name);
            if CODEX_GLOBAL_VALUE_FLAGS.contains(&flag) {
                if flag == arg {
                    args.next()?;
                }
            } else if !CODEX_GLOBAL_BOOL_FLAGS.contains(&flag) && flag != "--all" {
                // A picker, --last or an unknown option may be followed by a
                // prompt or option value. Never report it as a conversation.
                return (!arg.starts_with('-')).then_some(arg);
            }
        }
        None
    }

    pub(crate) fn has_help_or_version(&self) -> bool {
        self.has_help_or_version
    }
}

pub(crate) fn inspect_codex_invocation(codex_args: &[String]) -> CodexInvocation {
    let mut i = 0;
    let mut has_help_or_version = false;
    let mut subcommand = String::new();
    let mut sub_args = Vec::new();

    while i < codex_args.len() {
        let token = &codex_args[i];
        if token == "--" {
            break;
        }
        if NO_LEASE_TOP_FLAGS.contains(&token.as_str()) {
            has_help_or_version = true;
            i += 1;
            continue;
        }
        if CODEX_GLOBAL_VALUE_FLAGS.contains(&token.as_str()) {
            i += 2;
            continue;
        }
        if token.starts_with('-') && token.contains('=') {
            let flag_name = token.split('=').next().unwrap_or(token);
            if CODEX_GLOBAL_VALUE_FLAGS.contains(&flag_name) {
                i += 1;
                continue;
            }
        }
        if CODEX_GLOBAL_BOOL_FLAGS.contains(&token.as_str()) {
            i += 1;
            continue;
        }
        if token.starts_with('-') {
            i += 1;
            continue;
        }
        subcommand = token.clone();
        sub_args = codex_args[i + 1..].to_vec();
        break;
    }

    for token in &sub_args {
        if token == "--" {
            break;
        }
        if token == "--help" || token == "-h" {
            has_help_or_version = true;
            break;
        }
    }

    CodexInvocation {
        subcommand,
        sub_args,
        has_help_or_version,
    }
}

pub fn resolve_codex_warm_lease_grace_secs(env: &BTreeMap<String, String>) -> u64 {
    let Some(raw) = env.get("PDD_CODEX_WARM_LEASE_GRACE_SECONDS") else {
        return DEFAULT_CODEX_WARM_LEASE_GRACE_SECS;
    };
    match raw.trim().parse::<u64>() {
        Ok(secs) => secs.min(MAX_CODEX_WARM_LEASE_GRACE_SECS),
        Err(_) => DEFAULT_CODEX_WARM_LEASE_GRACE_SECS,
    }
}

fn with_codex_runtime_lock<T, F>(runtime_dir: &Path, f: F) -> Result<T, CloudAccountsError>
where
    F: FnOnce() -> Result<T, CloudAccountsError>,
{
    let opts = DirectoryLockOptions::standard("lock", "lock_timeout", "PDD Codex runtime");
    with_directory_lock(runtime_dir, &opts, f)
}

fn check_shared_codex_file(path: &Path, uid: u32) -> Result<bool, CloudAccountsError> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => Err(CloudAccountsError::new(
            "Refusing symlink in the shared Codex runtime folder.",
            "symlink_refused",
        )),
        Ok(meta) if meta.is_file() && metadata_uid(&meta) == uid => Ok(true),
        Ok(_) => Err(CloudAccountsError::new(
            "Refusing an unsafe file in the shared Codex runtime folder.",
            "unsafe_runtime_dir",
        )),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(err) => Err(CloudAccountsError::new(err.to_string(), "io_error")),
    }
}

fn unlink_shared_codex_file(path: &Path, uid: u32) -> Result<(), CloudAccountsError> {
    if check_shared_codex_file(path, uid)? {
        fs::remove_file(path)
            .map_err(|err| CloudAccountsError::new(err.to_string(), "io_error"))?;
    }
    Ok(())
}

fn existing_codex_runtime_dir(
    path: &Path,
    check_ancestors: bool,
    uid: u32,
    label: &str,
) -> Result<bool, CloudAccountsError> {
    match fs::symlink_metadata(path) {
        Ok(_) => assert_safe_runtime_dir(path, check_ancestors, Some(uid), label).map(|_| true),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(err) => Err(CloudAccountsError::new(err.to_string(), "io_error")),
    }
}

pub(crate) fn invalidate_shared_codex_lease(
    env: &BTreeMap<String, String>,
) -> Result<(), CloudAccountsError> {
    let uid = current_uid();
    let root = resolve_absolute(&resolve_codex_runtime_root(env, None));
    let shared = shared_codex_runtime_dir_path(env, None, Some(uid));
    if !existing_codex_runtime_dir(&root, true, uid, "PDD Codex runtime root")?
        || !existing_codex_runtime_dir(&shared, true, uid, "PDD Codex runtime")?
    {
        return Ok(());
    }
    with_codex_runtime_lock(&shared, || {
        let existing_account_id =
            read_safe_json_regular_file(&shared.join("lease.json"), Some(uid))
                .and_then(|m| {
                    m.get("account_id")
                        .and_then(Value::as_str)
                        .map(|s| s.trim().to_string())
                })
                .filter(|s| !s.is_empty());
        unlink_shared_codex_file(&shared.join("lease.json"), uid)?;
        if let Some(ref aid) = existing_account_id {
            purge_codex_catalog_cache_for_account(env, aid);
        }
        let pids_dir = shared.join("pids");
        let live_pids = if existing_codex_runtime_dir(&pids_dir, false, uid, "PDD Codex pids")? {
            sweep_live_pids(&pids_dir, false, &default_is_pid_alive)
        } else {
            Vec::new()
        };
        if live_pids.is_empty() {
            unlink_shared_codex_file(&shared.join("auth.json"), uid)?;
        }
        Ok(())
    })
}

fn codex_pid_matches_lease(pids_dir: &Path, pid: u32, lease_id: &str, uid: Option<u32>) -> bool {
    let path = pids_dir.join(pid.to_string());
    match read_safe_json_regular_file(&path, uid) {
        Some(meta) => match meta
            .get("lease_id")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            Some(holder_lease_id) => holder_lease_id == lease_id,
            None => true,
        },
        None => fs::symlink_metadata(&path)
            .is_ok_and(|st| st.file_type().is_file() && uid.is_none_or(|u| metadata_uid(&st) == u)),
    }
}

fn has_live_codex_holder_for_lease(
    pids_dir: &Path,
    live_pids: &[u32],
    exclude_pid: Option<u32>,
    lease_id: &str,
    uid: Option<u32>,
) -> bool {
    live_pids
        .iter()
        .any(|&p| exclude_pid != Some(p) && codex_pid_matches_lease(pids_dir, p, lease_id, uid))
}

fn write_codex_pid_record(
    pids_dir: &Path,
    pid: u32,
    now_ms: i64,
    lease_id: Option<&str>,
) -> Result<(), CloudAccountsError> {
    write_codex_pid_record_with_herdr(pids_dir, pid, now_ms, lease_id, false, None)
}

fn write_codex_pid_record_with_herdr(
    pids_dir: &Path,
    pid: u32,
    now_ms: i64,
    lease_id: Option<&str>,
    herdr: bool,
    herdr_pane_id: Option<&str>,
) -> Result<(), CloudAccountsError> {
    let mut payload = json!({
        "pid": pid,
        "started_at": iso_from_epoch_ms(now_ms),
    });
    if let Some(lid) = lease_id.map(str::trim).filter(|s| !s.is_empty()) {
        payload["lease_id"] = Value::String(lid.to_string());
    }
    if herdr {
        payload["herdr"] = Value::Bool(true);
    }
    if let Some(pane) = herdr_pane_id.map(str::trim).filter(|s| !s.is_empty()) {
        payload["herdr_pane_id"] = Value::String(pane.to_string());
    }
    write_atomic_private(
        &pids_dir.join(pid.to_string()),
        payload.to_string().as_bytes(),
        0o700,
        0o600,
    )
    .map_err(|e| CloudAccountsError::new(e, "io_error"))
}

fn ensure_config_symlink_atomic(
    user_config_path: &Path,
    runtime_config_path: &Path,
) -> Result<(), CloudAccountsError> {
    if let Ok(existing) = fs::symlink_metadata(runtime_config_path) {
        if existing.file_type().is_symlink()
            && fs::read_link(runtime_config_path).ok().as_deref() == Some(user_config_path)
        {
            return Ok(());
        }
        if existing.file_type().is_dir() && !existing.file_type().is_symlink() {
            let _ = fs::remove_dir_all(runtime_config_path);
            symlink(user_config_path, runtime_config_path).map_err(|e| {
                CloudAccountsError::new(format!("symlink config.toml: {e}"), "io_error")
            })?;
            return Ok(());
        }
        let unique = &Uuid::new_v4().simple().to_string()[..8];
        let tmp_link = PathBuf::from(format!(
            "{}.link-{}-{unique}",
            runtime_config_path.display(),
            std::process::id()
        ));
        if symlink(user_config_path, &tmp_link).is_ok() {
            if fs::rename(&tmp_link, runtime_config_path).is_ok() {
                return Ok(());
            }
            unlink_quiet(&tmp_link);
        }
        let _ = fs::remove_file(runtime_config_path);
        let _ = fs::remove_dir_all(runtime_config_path);
    }
    symlink(user_config_path, runtime_config_path)
        .map_err(|e| CloudAccountsError::new(format!("symlink config.toml: {e}"), "io_error"))
}

fn assert_codex_home_not_inside_runtime_dir(
    user_codex_home: &Path,
    runtime_dir: &Path,
) -> Result<(PathBuf, PathBuf), CloudAccountsError> {
    let resolved_user = resolve_absolute(user_codex_home);
    let resolved_rt = resolve_absolute(runtime_dir);
    let real_user = fs::canonicalize(&resolved_user).unwrap_or_else(|_| resolved_user.clone());
    let real_rt = fs::canonicalize(&resolved_rt).unwrap_or_else(|_| resolved_rt.clone());
    if resolved_user == resolved_rt
        || resolved_user.starts_with(&resolved_rt)
        || real_user == real_rt
        || real_user.starts_with(&real_rt)
    {
        return Err(CloudAccountsError::new(
            format!(
                "Refusing to mirror Codex home inside runtime folder ({}).",
                resolved_rt.display()
            ),
            "unsafe_runtime_dir",
        ));
    }
    Ok((resolved_user, resolved_rt))
}

pub fn prepare_runtime_codex_home(
    user_codex_home: &Path,
    runtime_dir: &Path,
) -> Result<(PathBuf, PathBuf), CloudAccountsError> {
    let (resolved_user, resolved_rt) =
        assert_codex_home_not_inside_runtime_dir(user_codex_home, runtime_dir)?;
    let user_config_path = ensure_user_codex_home_baseline(&resolved_user)?;
    let mut preserve = BTreeSet::new();
    preserve.insert("config.toml".to_string());
    sync_managed_codex_home_links(&resolved_user, &resolved_rt, &[], &preserve);
    ensure_config_symlink_atomic(&user_config_path, &resolved_rt.join("config.toml"))?;
    Ok((resolved_user, user_config_path))
}

#[derive(Debug, Clone)]
struct RuntimeLeaseInfo {
    lease_id: Option<String>,
    account_id: Option<String>,
    label: Option<String>,
    plan_type: Option<String>,
    is_owner: Option<bool>,
    owner_login: Option<String>,
    auto_rotate: bool,
    backend_api_url: String,
    native_backend_api: bool,
    expires_at: Option<String>,
    grant_token: String,
    is_paid_credits: bool,
    preferred_unavailable_fallback: Option<PreferredUnavailableFallback>,
    seat_scoped_ids: bool,
}

fn resolve_owner_metadata(
    source: Option<&Map<String, Value>>,
    fallback_account: Option<&Map<String, Value>>,
) -> (Option<bool>, Option<String>) {
    let Some(src) = source else {
        return (None, None);
    };
    let is_owner = if let Some(v) = src.get("is_owner").and_then(Value::as_bool) {
        Some(v)
    } else if let Some(v) = src.get("shared").and_then(Value::as_bool) {
        Some(!v)
    } else if let (Some(fb), Some(src_id)) = (
        fallback_account,
        src.get("account_id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty()),
    ) {
        if fb.get("account_id").and_then(Value::as_str) == Some(src_id) {
            fb.get("is_owner").and_then(Value::as_bool)
        } else {
            None
        }
    } else {
        None
    };
    let owner_login = src
        .get("owner_login")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from);
    (is_owner, owner_login)
}

fn read_reusable_runtime_lease(
    runtime_dir: &Path,
    now_ms: i64,
    fallback_account: Option<&Map<String, Value>>,
    expected_uid: Option<u32>,
) -> Option<RuntimeLeaseInfo> {
    let meta = read_safe_json_regular_file(&runtime_dir.join("lease.json"), expected_uid)?;
    let auth = read_safe_json_regular_file(&runtime_dir.join("auth.json"), expected_uid)?;
    if meta.get("invalidated").and_then(Value::as_bool) == Some(true) {
        return None;
    }
    if meta.get("auto_rotate").and_then(Value::as_bool) != Some(true) {
        return None;
    }
    if !codex_runtime_auth_matches_lease(&meta, &auth) {
        return None;
    }
    let lease_id = meta
        .get("lease_id")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())?
        .to_string();
    let backend_api_url = meta
        .get("backend_api_url")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())?
        .to_string();
    let grant_token = auth
        .get("tokens")
        .and_then(|t| t.get("access_token"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| s.starts_with("pddg_"))?
        .to_string();
    let expires_str = meta
        .get("expires_at")
        .and_then(Value::as_str)
        .map(String::from)?;
    let expires_ms = parse_iso_to_epoch_ms(&expires_str)?;
    if expires_ms <= now_ms + MIN_REUSABLE_LEASE_REMAINING_MS {
        return None;
    }
    remember_secret(&grant_token);
    let (is_owner, owner_login) = resolve_owner_metadata(Some(&meta), fallback_account);
    let is_paid_credits = meta.get("billing_mode").and_then(Value::as_str) == Some("paid_credits");
    Some(RuntimeLeaseInfo {
        lease_id: Some(lease_id),
        account_id: meta
            .get("account_id")
            .and_then(Value::as_str)
            .map(String::from),
        label: meta.get("label").and_then(Value::as_str).map(String::from),
        plan_type: meta
            .get("plan_type")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from),
        is_owner,
        owner_login,
        auto_rotate: true,
        backend_api_url,
        native_backend_api: meta.get("native_backend_api").and_then(Value::as_bool) != Some(false),
        expires_at: Some(expires_str),
        grant_token,
        is_paid_credits,
        preferred_unavailable_fallback: None,
        seat_scoped_ids: false,
    })
}

fn write_codex_lease_files(
    runtime_dir: &Path,
    lease_reply: &Value,
    auto_rotate: bool,
    now_ms: i64,
    pid: Option<u32>,
    fallback_account: Option<&Map<String, Value>>,
    selected_account_id: Option<Option<&str>>,
) -> Result<RuntimeLeaseInfo, CloudAccountsError> {
    let lease = lease_reply.get("lease").ok_or_else(|| {
        CloudAccountsError::new(
            "PDD Cloud returned a non-gateway Codex lease; upgrade PDD Cloud gateway support before running pdd-codex.",
            "invalid_lease",
        )
    })?;
    if lease.get("delivery_mode").and_then(Value::as_str) != Some("gateway_grant") {
        return Err(CloudAccountsError::new(
            "PDD Cloud returned a non-gateway Codex lease; upgrade PDD Cloud gateway support before running pdd-codex.",
            "invalid_lease",
        ));
    }
    let account = lease_reply.get("account").unwrap_or(&Value::Null);
    let ep = resolve_codex_gateway_endpoints(lease, None, false)?;
    let Some(backend_api_url) = ep.backend_api_url().map(String::from) else {
        return Err(CloudAccountsError::new(
            "PDD Cloud lease did not include a Codex gateway URL.",
            "invalid_lease",
        ));
    };
    let now_iso = iso_from_epoch_ms(now_ms);
    let plan_type = lease
        .get("plan_type")
        .or_else(|| account.get("plan_type"))
        .or_else(|| account.get("plan"))
        .and_then(Value::as_str);
    let (is_owner, owner_login) = resolve_owner_metadata(account.as_object(), fallback_account);
    let lease_id = lease
        .get("lease_id")
        .and_then(Value::as_str)
        .map(String::from);
    let account_id = account
        .get("account_id")
        .and_then(Value::as_str)
        .map(String::from);
    let label = account
        .get("label")
        .and_then(Value::as_str)
        .map(String::from);
    let seat_scoped_ids = !auto_rotate && codex_seat_scoped_ids_enabled(lease_reply);
    let auth_payload = build_gateway_auth_json_for_seat(
        ep.grant_token(),
        plan_type,
        account_id.as_deref(),
        label.as_deref(),
        seat_scoped_ids,
        Some(now_ms),
    );
    let expires_at = lease
        .get("expires_at")
        .and_then(Value::as_str)
        .map(String::from);
    let is_paid_credits = is_paid_credits_lease_reply(lease_reply);
    let preferred_unavailable_fallback = extract_preferred_unavailable_fallback(lease_reply);
    let mut meta_payload = json!({
        "lease_id": lease_id,
        "account_id": account_id,
        "label": label,
        "is_owner": is_owner,
        "owner_login": owner_login,
        "backend_api_url": backend_api_url,
        "native_backend_api": ep.native_backend_api(),
        "expires_at": expires_at,
        "delivery_mode": "gateway_grant",
        "plan_type": plan_type,
        "auto_rotate": auto_rotate,
        "codex_seat_scoped_ids": seat_scoped_ids,
        "obtained_at": now_iso,
        "last_heartbeat_at": now_iso,
    });
    if is_paid_credits {
        if let Some(obj) = meta_payload.as_object_mut() {
            obj.insert(
                "billing_mode".to_string(),
                Value::String("paid_credits".to_string()),
            );
        }
    }
    if let Some(p) = pid.filter(|&p| p > 0) {
        if let Some(obj) = meta_payload.as_object_mut() {
            obj.insert("pid".to_string(), Value::from(p));
        }
    }
    if let Some(selected) = selected_account_id {
        if let Some(obj) = meta_payload.as_object_mut() {
            obj.insert("selected_account_id".to_string(), json!(selected));
        }
    }
    let auth_text = format!(
        "{}\n",
        serde_json::to_string_pretty(&auth_payload).unwrap_or_else(|_| "{}".to_string())
    );
    let meta_text = format!(
        "{}\n",
        serde_json::to_string_pretty(&meta_payload).unwrap_or_else(|_| "{}".to_string())
    );
    write_atomic_private(
        &runtime_dir.join("auth.json"),
        auth_text.as_bytes(),
        0o700,
        0o600,
    )
    .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
    write_atomic_private(
        &runtime_dir.join("lease.json"),
        meta_text.as_bytes(),
        0o700,
        0o600,
    )
    .map_err(|e| CloudAccountsError::new(e, "io_error"))?;

    Ok(RuntimeLeaseInfo {
        lease_id,
        account_id,
        label,
        plan_type: plan_type
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from),
        is_owner,
        owner_login,
        auto_rotate,
        backend_api_url,
        native_backend_api: ep.native_backend_api(),
        expires_at,
        grant_token: ep.grant_token().to_string(),
        is_paid_credits,
        preferred_unavailable_fallback,
        seat_scoped_ids,
    })
}

fn assert_codex_account_not_reauth(
    reply: &Value,
    fallback_label: Option<&str>,
) -> Result<(), CloudAccountsError> {
    let account = reply.get("account");
    if reply.get("state").and_then(Value::as_str) != Some("reauth_required")
        && !account.is_some_and(is_reauth_required_account)
    {
        return Ok(());
    }
    let label = account
        .and_then(|a| a.get("label"))
        .and_then(Value::as_str)
        .or(fallback_label)
        .unwrap_or("your Codex account");
    Err(CloudAccountsError::new(
        format!(
            "PDD Cloud Codex account \"{label}\" requires re-authentication. Run `pdd accounts add --provider codex --label {label}` or pick another account."
        ),
        "reauth_required",
    )
    .with_exit_code(1))
}

#[derive(Debug, Clone)]
pub struct CodexRuntimeSession {
    reused: bool,
    pinned: bool,
    pid: u32,
    runtime_dir: PathBuf,
    user_codex_home: PathBuf,
    user_config_path: PathBuf,
    lease_id: Option<String>,
    account_id: Option<String>,
    label: Option<String>,
    plan_type: Option<String>,
    is_owner: Option<bool>,
    owner_login: Option<String>,
    auto_rotate: bool,
    backend_api_url: String,
    native_backend_api: bool,
    expires_at: Option<String>,
    grant_token: String,
    is_paid_credits: bool,
    preferred_unavailable_fallback: Option<PreferredUnavailableFallback>,
    seat_scoped_ids: bool,
}

impl CodexRuntimeSession {
    pub fn reused(&self) -> bool {
        self.reused
    }

    pub fn pinned(&self) -> bool {
        self.pinned
    }

    pub fn runtime_dir(&self) -> &Path {
        &self.runtime_dir
    }

    pub fn lease_id(&self) -> Option<&str> {
        self.lease_id.as_deref()
    }

    pub fn account_id(&self) -> Option<&str> {
        self.account_id.as_deref()
    }

    pub fn label(&self) -> Option<&str> {
        self.label.as_deref()
    }

    pub fn plan_type(&self) -> Option<&str> {
        self.plan_type.as_deref()
    }

    /// Whether PDD Cloud advertised seat-scoped synthetic Codex identities for this lease.
    pub fn seat_scoped_ids(&self) -> bool {
        self.seat_scoped_ids
    }

    pub fn is_owner(&self) -> Option<bool> {
        self.is_owner
    }

    pub fn owner_login(&self) -> Option<&str> {
        self.owner_login.as_deref()
    }

    pub fn auto_rotate(&self) -> bool {
        self.auto_rotate
    }

    pub fn expires_at(&self) -> Option<&str> {
        self.expires_at.as_deref()
    }

    pub(super) fn pid(&self) -> u32 {
        self.pid
    }

    pub(super) fn user_codex_home(&self) -> &Path {
        &self.user_codex_home
    }

    pub(super) fn user_config_path(&self) -> &Path {
        &self.user_config_path
    }

    pub(super) fn backend_api_url(&self) -> &str {
        &self.backend_api_url
    }

    pub(super) fn gateway_base_url(&self) -> String {
        let trimmed = self.backend_api_url.trim().trim_end_matches('/');
        if trimmed.len() >= "/backend-api".len()
            && trimmed[trimmed.len() - "/backend-api".len()..].eq_ignore_ascii_case("/backend-api")
        {
            trimmed[..trimmed.len() - "/backend-api".len()].to_string()
        } else {
            trimmed.to_string()
        }
    }

    pub(super) fn native_backend_api(&self) -> bool {
        self.native_backend_api
    }

    pub fn is_paid_credits(&self) -> bool {
        self.is_paid_credits
    }

    pub fn preferred_unavailable_fallback(&self) -> Option<&PreferredUnavailableFallback> {
        self.preferred_unavailable_fallback.as_ref()
    }

    pub(super) fn grant_token(&self) -> &str {
        &self.grant_token
    }
}

pub fn acquire_shared_codex_session(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: Option<&str>,
) -> Result<CodexRuntimeSession, CloudAccountsError> {
    acquire_shared_codex_session_with_options(cwd, env, codex_bin, &[], false, None)
}

pub(super) fn acquire_shared_codex_session_with_options(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: Option<&str>,
    skip_account_ids: &[String],
    force_fresh: bool,
    allow_paid_credits: Option<bool>,
) -> Result<CodexRuntimeSession, CloudAccountsError> {
    let now_ms = now_epoch_ms();
    let my_pid = std::process::id();
    let uid = current_uid();
    let runtime_dir = shared_codex_runtime_dir_path(env, None, Some(uid));
    let user_codex_home = local_codex_home(env);

    if let Some(parent) = runtime_dir.parent() {
        assert_safe_runtime_dir(parent, true, Some(uid), "PDD Codex runtime root")?;
        let _ = gc_abandoned_codex_runtime_dirs(parent, uid, now_ms / 1000);
    }
    assert_safe_runtime_dir(&runtime_dir, true, Some(uid), "PDD Codex runtime")?;
    assert_codex_home_not_inside_runtime_dir(&user_codex_home, &runtime_dir)?;

    let grace_secs = resolve_codex_warm_lease_grace_secs(env);
    let max_grace_ms = (grace_secs.max(DEFAULT_CODEX_WARM_LEASE_GRACE_SECS) as i64) * 1000;

    with_codex_runtime_lock(&runtime_dir, || {
        let pids_dir = runtime_dir.join("pids");
        existing_codex_runtime_dir(&pids_dir, false, uid, "PDD Codex pids")?;
        let existing_live = sweep_live_pids(&pids_dir, true, &default_is_pid_alive);
        let other_live_exists = existing_live.iter().any(|&p| p != my_pid);
        let lease_path = runtime_dir.join("lease.json");
        let auth_path = runtime_dir.join("auth.json");
        let lease_exists = check_shared_codex_file(&lease_path, uid)?;
        let _auth_exists = check_shared_codex_file(&auth_path, uid)?;

        let saved_state = read_cloud_accounts_state(env);
        let saved_active = saved_state.active_for("codex");
        let selected_id = saved_active
            .and_then(|a| a.get("account_id"))
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty());
        let saved_active_id = saved_active
            .filter(|a| a.get("state").and_then(Value::as_str) != Some("reauth_required"))
            .and_then(|a| a.get("account_id"))
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty());

        let existing_meta = read_safe_json_regular_file(&lease_path, Some(uid));
        let existing_auth = read_safe_json_regular_file(&auth_path, Some(uid));
        let mut claimed_warm_grace = false;
        let stale = force_fresh
            || existing_meta.as_ref().is_none_or(|meta| {
                if meta.get("invalidated").and_then(Value::as_bool) == Some(true) {
                    return true;
                }
                if existing_auth
                    .as_ref()
                    .is_none_or(|auth| !codex_runtime_auth_matches_lease(meta, auth))
                {
                    return true;
                }
                let Some(lease_id) = meta
                    .get("lease_id")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                else {
                    return true;
                };
                let Some(account_id) = meta
                    .get("account_id")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                else {
                    return true;
                };
                let skipped = skip_account_ids.iter().any(|s| s == account_id);
                let selection_changed = selected_id.is_some()
                    && meta
                        .get("selected_account_id")
                        .is_some_and(|previous| previous.as_str() != selected_id);
                let selected_seat_unusable = selected_id == Some(account_id)
                    && saved_active.is_some_and(|seat| {
                        matches!(
                            seat.get("state").and_then(Value::as_str),
                            Some("paused" | "removed" | "revoked")
                        ) || is_reauth_required_account(&Value::Object(seat.clone()))
                    });
                let refreshed_at = saved_active
                    .filter(|_| selected_id == Some(account_id))
                    .and_then(|seat| seat.get("last_refresh_at"))
                    .and_then(Value::as_str);
                let locally_reauth = is_local_reauth_unresolved(
                    Some(account_id),
                    refreshed_at,
                    Some(saved_state.reauth()),
                );
                let has_live_holder = has_live_codex_holder_for_lease(
                    &pids_dir,
                    &existing_live,
                    Some(my_pid),
                    lease_id,
                    Some(uid),
                );
                let warm_grace_active = !other_live_exists
                    && grace_secs > 0
                    && meta
                        .get("warm_grace_until")
                        .and_then(Value::as_str)
                        .and_then(parse_iso_to_epoch_ms)
                        .is_some_and(|until_ms| {
                            until_ms > now_ms && until_ms <= now_ms.saturating_add(max_grace_ms)
                        });
                if !has_live_holder && warm_grace_active {
                    claimed_warm_grace = true;
                }
                skipped
                    || selection_changed
                    || selected_seat_unusable
                    || locally_reauth
                    || (!has_live_holder && !warm_grace_active)
            });

        if lease_exists && stale {
            unlink_shared_codex_file(&lease_path, uid)?;
            if !other_live_exists || force_fresh {
                unlink_shared_codex_file(&auth_path, uid)?;
                stop_codex_app_server_daemon_if_running(&runtime_dir, env, codex_bin);
            }
        }

        let existing = if stale {
            None
        } else {
            read_reusable_runtime_lease(&runtime_dir, now_ms, saved_active, Some(uid)).filter(
                |ex| {
                    let paid_vetoed = allow_paid_credits == Some(false) && ex.is_paid_credits;
                    !paid_vetoed
                },
            )
        };

        if let Some(ex) = existing {
            if claimed_warm_grace {
                if let Some(mut meta) = existing_meta.clone() {
                    if meta.remove("warm_grace_until").is_some() {
                        let txt = format!(
                            "{}\n",
                            serde_json::to_string_pretty(&Value::Object(meta))
                                .unwrap_or_else(|_| "{}".to_string())
                        );
                        let _ = write_atomic_private(&lease_path, txt.as_bytes(), 0o700, 0o600);
                    }
                }
            }
            if !has_live_herdr_holder(&pids_dir, &existing_live, Some(my_pid), Some(uid)) {
                restore_hooks_symlink_unlocked(&user_codex_home, &runtime_dir);
            }
            let (u_home, u_cfg) = prepare_runtime_codex_home(&user_codex_home, &runtime_dir)?;
            write_codex_pid_record(&pids_dir, my_pid, now_ms, ex.lease_id.as_deref())?;
            return Ok(CodexRuntimeSession {
                reused: true,
                pinned: false,
                pid: my_pid,
                runtime_dir: runtime_dir.clone(),
                user_codex_home: u_home,
                user_config_path: u_cfg,
                lease_id: ex.lease_id,
                account_id: ex.account_id,
                label: ex.label,
                plan_type: ex.plan_type,
                is_owner: ex.is_owner,
                owner_login: ex.owner_login,
                auto_rotate: ex.auto_rotate,
                backend_api_url: ex.backend_api_url,
                native_backend_api: ex.native_backend_api,
                expires_at: ex.expires_at,
                grant_token: ex.grant_token,
                is_paid_credits: ex.is_paid_credits,
                preferred_unavailable_fallback: None,
                seat_scoped_ids: ex.seat_scoped_ids,
            });
        }

        let mut req = LeaseRequest::for_provider("codex");
        if force_fresh {
            req.current_account_id = Some(None);
        } else if let Some(sid) =
            saved_active_id.filter(|id| !skip_account_ids.iter().any(|s| s == id))
        {
            req.current_account_id = Some(Some(sid));
        }
        req.skip_account_ids = skip_account_ids;
        req.holder_id = "pdd-codex";
        req.update_state = false;
        req.auto_rotate = Some(true);
        req.allow_paid_credits = allow_paid_credits;
        req.now_ms = Some(now_ms);
        let lease_reply = lease_cloud_account(&req, cwd, env)?;

        if lease_reply.get("state").and_then(Value::as_str) == Some("all_cooling") {
            if !other_live_exists || force_fresh {
                unlink_quiet(&auth_path);
                unlink_quiet(&lease_path);
                stop_codex_app_server_daemon_if_running(&runtime_dir, env, codex_bin);
            }
            let wake_at = lease_reply
                .get("wake_at")
                .and_then(Value::as_str)
                .map(String::from);
            if saved_state.enrolled() && saved_state.providers().iter().any(|p| p == "codex") {
                let mut next_cooling = saved_state.cooling().clone();
                next_cooling.insert("codex".to_string(), json!({ "wake_at": wake_at }));
                let _ = write_cloud_accounts_state(
                    &StateUpdate {
                        enrolled: saved_state.enrolled(),
                        providers: saved_state.providers().to_vec(),
                        active: saved_state.active().clone(),
                        cooling: next_cooling,
                        reauth: Some(saved_state.reauth().clone()),
                        managed_claude_token_hashes: Some(
                            saved_state.managed_claude_token_hashes().to_vec(),
                        ),
                    },
                    env,
                    Some(now_ms),
                );
            }
            let wake = wake_at
                .as_deref()
                .map(|w| format!(" until {w}"))
                .unwrap_or_default();
            return Err(CloudAccountsError::new(
                format!("All shared Codex accounts are cooling{wake}."),
                "all_cooling",
            ));
        }
        if let Err(err) = assert_codex_account_not_reauth(&lease_reply, None) {
            if !other_live_exists || force_fresh {
                unlink_quiet(&auth_path);
                unlink_quiet(&lease_path);
                stop_codex_app_server_daemon_if_running(&runtime_dir, env, codex_bin);
            }
            return Err(err);
        }
        if lease_reply.get("state").and_then(Value::as_str) != Some("leased") {
            if !other_live_exists || force_fresh {
                unlink_quiet(&auth_path);
                unlink_quiet(&lease_path);
                stop_codex_app_server_daemon_if_running(&runtime_dir, env, codex_bin);
            }
            return Err(CloudAccountsError::new(
                "No ready Codex account is available in PDD Cloud. Run `gh auth login`, `pdd accounts add --provider codex`, or run stock `codex` for your personal account.",
                "no_account_available",
            ));
        }

        let lease_info = write_codex_lease_files(
            &runtime_dir,
            &lease_reply,
            true,
            now_ms,
            None,
            saved_active,
            Some(selected_id),
        )?;
        if !has_live_herdr_holder(&pids_dir, &existing_live, Some(my_pid), Some(uid)) {
            restore_hooks_symlink_unlocked(&user_codex_home, &runtime_dir);
        }
        let (u_home, u_cfg) = prepare_runtime_codex_home(&user_codex_home, &runtime_dir)?;
        stop_codex_app_server_daemon_if_running(&runtime_dir, env, codex_bin);
        write_codex_pid_record(&pids_dir, my_pid, now_ms, lease_info.lease_id.as_deref())?;
        Ok(CodexRuntimeSession {
            reused: false,
            pinned: false,
            pid: my_pid,
            runtime_dir: runtime_dir.clone(),
            user_codex_home: u_home,
            user_config_path: u_cfg,
            lease_id: lease_info.lease_id,
            account_id: lease_info.account_id,
            label: lease_info.label,
            plan_type: lease_info.plan_type,
            is_owner: lease_info.is_owner,
            owner_login: lease_info.owner_login,
            auto_rotate: lease_info.auto_rotate,
            backend_api_url: lease_info.backend_api_url,
            native_backend_api: lease_info.native_backend_api,
            expires_at: lease_info.expires_at,
            grant_token: lease_info.grant_token,
            is_paid_credits: lease_info.is_paid_credits,
            preferred_unavailable_fallback: lease_info.preferred_unavailable_fallback,
            seat_scoped_ids: lease_info.seat_scoped_ids,
        })
    })
}

pub(super) fn evict_shared_codex_lease(
    session: &CodexRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: Option<&str>,
) {
    let runtime_dir = &session.runtime_dir;
    let target_lease_id = session.lease_id.as_deref();
    let target_account_id = session.account_id.as_deref();
    let evicted_lease_id = with_codex_runtime_lock(runtime_dir, || {
        let cur = read_safe_json_regular_file(&runtime_dir.join("lease.json"), Some(current_uid()));
        let matches_lease = cur.as_ref().is_some_and(|m| {
            let lid_match = target_lease_id.is_some()
                && m.get("lease_id").and_then(Value::as_str) == target_lease_id;
            let aid_match = target_account_id.is_some()
                && m.get("account_id").and_then(Value::as_str) == target_account_id;
            lid_match || aid_match
        });
        if matches_lease {
            unlink_quiet(&runtime_dir.join("auth.json"));
            unlink_quiet(&runtime_dir.join("lease.json"));
            stop_codex_app_server_daemon_if_running(runtime_dir, env, codex_bin);
        }
        Ok(target_lease_id.map(String::from))
    });
    if let Some(aid) = target_account_id {
        purge_codex_catalog_cache_for_account(env, aid);
    }
    let lid_to_release = evicted_lease_id
        .ok()
        .flatten()
        .or_else(|| session.lease_id.clone());
    if let Some(ref lid) = lid_to_release {
        let _ = release_cloud_lease(lid, cwd, env, 2500);
    }
}

pub(super) fn release_shared_codex_session_pid(
    runtime_dir: &Path,
    user_codex_home: Option<&Path>,
    pid: u32,
) {
    let locked = with_codex_runtime_lock(runtime_dir, || {
        let pids_dir = runtime_dir.join("pids");
        unlink_quiet(&pids_dir.join(pid.to_string()));
        unlink_quiet(&pids_dir.join(format!("{pid}.herdr-owner")));
        let remaining = sweep_live_pids(&pids_dir, true, &default_is_pid_alive);
        if remaining.is_empty() {
            if let Some(user_home) = user_codex_home {
                let _ = write_back_new_codex_runtime_entries(user_home, runtime_dir);
            }
        }
        Ok(())
    });
    if locked.is_err() {
        unlink_quiet(&runtime_dir.join("pids").join(pid.to_string()));
    }
}

pub fn release_shared_codex_session(
    runtime_dir: &Path,
    pid: u32,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: Option<&str>,
) -> Option<String> {
    release_shared_codex_session_for_lease(runtime_dir, None, pid, None, cwd, env, codex_bin)
}

pub(super) fn release_shared_codex_session_for_lease(
    runtime_dir: &Path,
    user_codex_home: Option<&Path>,
    pid: u32,
    expected_lease_id: Option<&str>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: Option<&str>,
) -> Option<String> {
    let locked = with_codex_runtime_lock(runtime_dir, || {
        let uid = Some(current_uid());
        let pids_dir = runtime_dir.join("pids");
        let pid_path = pids_dir.join(pid.to_string());
        let holder_lease_id = expected_lease_id
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .or_else(|| {
                read_safe_json_regular_file(&pid_path, uid)
                    .and_then(|entry| {
                        entry
                            .get("lease_id")
                            .and_then(Value::as_str)
                            .map(|s| s.trim().to_string())
                    })
                    .filter(|s| !s.is_empty())
            });
        unlink_quiet(&pid_path);
        let remaining = sweep_live_pids(&pids_dir, true, &default_is_pid_alive);
        let current_meta = read_safe_json_regular_file(&runtime_dir.join("lease.json"), uid);
        let current_lease_id = current_meta
            .as_ref()
            .and_then(|m| {
                m.get("lease_id")
                    .and_then(Value::as_str)
                    .map(|s| s.trim().to_string())
            })
            .filter(|s| !s.is_empty());

        let target_lease_id = holder_lease_id.or_else(|| current_lease_id.clone());
        let Some(lid) = target_lease_id else {
            if remaining.is_empty() {
                unlink_quiet(&runtime_dir.join("auth.json"));
                unlink_quiet(&runtime_dir.join("lease.json"));
                stop_codex_app_server_daemon_if_running(runtime_dir, env, codex_bin);
                if let Some(user_home) = user_codex_home {
                    let _ = write_back_new_codex_runtime_entries(user_home, runtime_dir);
                }
            }
            return Ok(None);
        };

        if has_live_codex_holder_for_lease(&pids_dir, &remaining, None, &lid, uid) {
            return Ok(None);
        }

        // Bounded clean-exit warm-lease grace window for sequential unpinned runs.
        let grace_secs = resolve_codex_warm_lease_grace_secs(env);
        if remaining.is_empty()
            && grace_secs > 0
            && current_lease_id.as_deref() == Some(lid.as_str())
        {
            if let Some(mut meta) = current_meta.clone() {
                let now_ms = now_epoch_ms();
                let auth_ok =
                    fs::symlink_metadata(runtime_dir.join("auth.json")).is_ok_and(|st| {
                        !st.file_type().is_symlink()
                            && st.file_type().is_file()
                            && uid.is_none_or(|u| metadata_uid(&st) == u)
                    }) && read_safe_json_regular_file(&runtime_dir.join("auth.json"), uid)
                        .is_some_and(|auth| codex_runtime_auth_matches_lease(&meta, &auth));
                let expires_ms = meta
                    .get("expires_at")
                    .and_then(Value::as_str)
                    .and_then(parse_iso_to_epoch_ms);
                let eligible_for_warm_grace = auth_ok
                    && meta.get("invalidated").and_then(Value::as_bool) != Some(true)
                    && meta.get("auto_rotate").and_then(Value::as_bool) == Some(true)
                    && expires_ms.is_some_and(|exp| exp > now_ms + MIN_REUSABLE_LEASE_REMAINING_MS);
                if eligible_for_warm_grace {
                    let max_until = expires_ms.unwrap() - MIN_REUSABLE_LEASE_REMAINING_MS;
                    let grace_until_ms = (now_ms + (grace_secs as i64) * 1000).min(max_until);
                    if grace_until_ms > now_ms {
                        meta.insert(
                            "warm_grace_until".to_string(),
                            Value::String(iso_from_epoch_ms(grace_until_ms)),
                        );
                        let txt = format!(
                            "{}\n",
                            serde_json::to_string_pretty(&Value::Object(meta))
                                .unwrap_or_else(|_| "{}".to_string())
                        );
                        if write_atomic_private(
                            &runtime_dir.join("lease.json"),
                            txt.as_bytes(),
                            0o700,
                            0o600,
                        )
                        .is_ok()
                        {
                            if let Some(user_home) = user_codex_home {
                                let _ =
                                    write_back_new_codex_runtime_entries(user_home, runtime_dir);
                            }
                            return Ok(None);
                        }
                    }
                }
            }
        }

        if current_lease_id.as_deref() == Some(lid.as_str()) {
            unlink_quiet(&runtime_dir.join("lease.json"));
        }
        if remaining.is_empty() {
            unlink_quiet(&runtime_dir.join("auth.json"));
            unlink_quiet(&runtime_dir.join("lease.json"));
            stop_codex_app_server_daemon_if_running(runtime_dir, env, codex_bin);
            if let Some(user_home) = user_codex_home {
                let _ = write_back_new_codex_runtime_entries(user_home, runtime_dir);
            }
        }
        Ok(Some(lid))
    });

    match locked {
        Ok(Some(lid)) => {
            let _ = release_cloud_lease(&lid, cwd, env, 2500);
            Some(lid)
        }
        Ok(None) => None,
        Err(_) => {
            unlink_quiet(&runtime_dir.join("pids").join(pid.to_string()));
            None
        }
    }
}

pub fn acquire_pinned_codex_session(
    preferred_label: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<CodexRuntimeSession, CloudAccountsError> {
    acquire_pinned_codex_session_with_options(preferred_label, cwd, env, None)
}

pub(super) fn acquire_pinned_codex_session_with_options(
    preferred_label: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    allow_paid_credits: Option<bool>,
) -> Result<CodexRuntimeSession, CloudAccountsError> {
    let now_ms = now_epoch_ms();
    let my_pid = std::process::id();
    let uid = current_uid();
    let root = resolve_absolute(&resolve_codex_runtime_root(env, None));
    assert_safe_runtime_dir(&root, true, Some(uid), "PDD Codex runtime root")?;
    let _ = gc_abandoned_codex_runtime_dirs(&root, uid, now_ms / 1000);
    let pin_dir = stable_pinned_slot_dir(&root, uid, preferred_label);
    if !pin_dir.exists() {
        create_private_dir_atomic(&pin_dir, false).map_err(|e| {
            CloudAccountsError::new(format!("mkdir {}: {e}", pin_dir.display()), "io_error")
        })?;
    }
    assert_safe_runtime_dir(&pin_dir, false, Some(uid), "PDD Codex pinned slot")?;

    let user_codex_home = local_codex_home(env);
    let res = with_codex_runtime_lock(
        &pin_dir,
        || -> Result<CodexRuntimeSession, CloudAccountsError> {
            assert_codex_home_not_inside_runtime_dir(&user_codex_home, &pin_dir)?;
            let mut req = LeaseRequest::pinned("codex", preferred_label);
            req.holder_id = "pdd-codex-pin";
            req.allow_paid_credits = allow_paid_credits;
            req.now_ms = Some(now_ms);
            let lease_reply = lease_cloud_account(&req, cwd, env)?;

            if lease_reply.get("state").and_then(Value::as_str) == Some("all_cooling") {
                let wake = lease_reply
                    .get("wake_at")
                    .and_then(Value::as_str)
                    .map(|w| format!(" until {w}"))
                    .unwrap_or_default();
                return Err(CloudAccountsError::new(
                    format!("Pinned Codex account \"{preferred_label}\" is cooling{wake}."),
                    "all_cooling",
                ));
            }
            assert_codex_account_not_reauth(&lease_reply, Some(preferred_label))?;
            if lease_reply.get("state").and_then(Value::as_str) != Some("leased") {
                return Err(CloudAccountsError::new(
                    format!("Codex account \"{preferred_label}\" is not available in PDD Cloud."),
                    "no_account_available",
                ));
            }
            let saved_state = read_cloud_accounts_state(env);
            let saved_active = saved_state.active_for("codex");
            let lease_info = write_codex_lease_files(
                &pin_dir,
                &lease_reply,
                false,
                now_ms,
                Some(my_pid),
                saved_active,
                None,
            )?;
            let pids_dir = pin_dir.join("pids");
            restore_hooks_symlink_unlocked(&user_codex_home, &pin_dir);
            let (u_home, u_cfg) = prepare_runtime_codex_home(&user_codex_home, &pin_dir)?;
            let _ =
                write_codex_pid_record(&pids_dir, my_pid, now_ms, lease_info.lease_id.as_deref());
            Ok(CodexRuntimeSession {
                reused: false,
                pinned: true,
                pid: my_pid,
                runtime_dir: pin_dir.clone(),
                user_codex_home: u_home,
                user_config_path: u_cfg,
                lease_id: lease_info.lease_id,
                account_id: lease_info.account_id,
                label: lease_info.label,
                plan_type: lease_info.plan_type,
                is_owner: lease_info.is_owner,
                owner_login: lease_info.owner_login,
                auto_rotate: lease_info.auto_rotate,
                backend_api_url: lease_info.backend_api_url,
                native_backend_api: lease_info.native_backend_api,
                expires_at: lease_info.expires_at,
                grant_token: lease_info.grant_token,
                is_paid_credits: lease_info.is_paid_credits,
                preferred_unavailable_fallback: lease_info.preferred_unavailable_fallback,
                seat_scoped_ids: lease_info.seat_scoped_ids,
            })
        },
    );

    if res.is_err() {
        unlink_quiet(&pin_dir.join("auth.json"));
        unlink_quiet(&pin_dir.join("lease.json"));
        unlink_quiet(&pin_dir.join("pids").join(my_pid.to_string()));
    }
    res
}

pub(super) fn release_pinned_codex_session(
    session: &CodexRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) {
    let _ = with_codex_runtime_lock(&session.runtime_dir, || {
        let _ =
            write_back_new_codex_runtime_entries(&session.user_codex_home, &session.runtime_dir);
        unlink_quiet(&session.runtime_dir.join("auth.json"));
        unlink_quiet(&session.runtime_dir.join("lease.json"));
        unlink_quiet(
            &session
                .runtime_dir
                .join("pids")
                .join(session.pid.to_string()),
        );
        Ok(())
    });
    if let Some(ref lid) = session.lease_id {
        let _ = release_cloud_lease(lid, cwd, env, 2500);
    }
}

pub fn build_clean_codex_child_env(
    base_env: &BTreeMap<String, String>,
    runtime_dir: &Path,
    grant_token: Option<&str>,
) -> BTreeMap<String, String> {
    let mut next = strip_pdd_env(base_env);
    // Codex ChatGPT OAuth mode ignores ambient OPENAI_API_KEY (verified empirically on codex 0.178.0),
    // so preserve user OPENAI_API_KEY for child tools while scrubbing all Codex/gateway override keys.
    for key in pdd_infra::redact::CODEX_CHILD_ENV_KEYS {
        if *key != "OPENAI_API_KEY" {
            next.remove(*key);
        }
    }
    next.insert(
        "CODEX_HOME".to_string(),
        runtime_dir.to_string_lossy().into_owned(),
    );
    if let Some(gt) = grant_token.filter(|s| s.starts_with("pddg_")) {
        next.insert("CODEX_CONNECTORS_TOKEN".to_string(), gt.to_string());
    }
    next
}

pub(crate) fn build_clean_codex_child_env_with_refresh(
    base_env: &BTreeMap<String, String>,
    runtime_dir: &Path,
    grant_token: Option<&str>,
    refresh_token_url_override: Option<&str>,
) -> BTreeMap<String, String> {
    let mut next = build_clean_codex_child_env(base_env, runtime_dir, grant_token);
    if let Some(url) = refresh_token_url_override
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        next.insert(
            "CODEX_REFRESH_TOKEN_URL_OVERRIDE".to_string(),
            url.to_string(),
        );
    } else {
        next.remove("CODEX_REFRESH_TOKEN_URL_OVERRIDE");
    }
    next
}

pub(super) fn repair_and_sweep_codex_panes(
    history: &CodexHistory<'_>,
    active_dirs: &[PathBuf],
    current_pane: Option<&Path>,
    env: &BTreeMap<String, String>,
    codex_bin: &str,
) {
    let Some(sqlite_home) = history.sqlite_home.as_deref() else {
        return;
    };
    let canonical_index = fs::canonicalize(sqlite_home).ok();
    let repair = || history.repair(active_dirs);
    let same_index = |recorded: &Path| {
        recorded == sqlite_home
            || canonical_index.as_ref().is_some_and(|index| {
                fs::canonicalize(recorded).is_ok_and(|recorded| &recorded == index)
            })
    };
    sweep_orphaned_codex_pane_dirs_with(
        history.runtime_root,
        current_pane,
        same_index,
        pane_process_is_alive,
        repair,
        |pane, has_daemon| {
            if has_daemon
                && (!stop_codex_app_server_daemon(pane, env, Some(codex_bin))
                    || !repair().can_remove_pane(pane))
            {
                return false;
            }

            let config_path = history.user_home.join("config.toml");
            let before = fs::read_to_string(&config_path).ok();
            normalize_writeback_under_lock(
                history.user_home,
                pane,
                &config_path,
                before.as_deref(),
                env,
            );
            true
        },
    );
}

pub(super) fn normalize_writeback_under_lock(
    user_codex_home: &Path,
    runtime_codex_home: &Path,
    user_config_path: &Path,
    before_content: Option<&str>,
    env: &BTreeMap<String, String>,
) -> bool {
    if !needs_codex_config_writeback_normalization(
        runtime_codex_home,
        user_config_path,
        before_content,
    ) {
        return false;
    }
    let uid = current_uid();
    let lock_rt = shared_codex_runtime_dir_path(env, None, Some(uid));
    if assert_safe_runtime_dir(&lock_rt, true, Some(uid), "PDD Codex runtime").is_ok() {
        if let Ok(done) = with_codex_runtime_lock(&lock_rt, || {
            Ok(normalize_codex_config_writeback(
                user_codex_home,
                runtime_codex_home,
                user_config_path,
                before_content,
                env,
            ))
        }) {
            return done;
        }
    }
    normalize_codex_config_writeback(
        user_codex_home,
        runtime_codex_home,
        user_config_path,
        before_content,
        env,
    )
}

pub(crate) fn run_pdd_codex_logout<WOut: Write>(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: &str,
    stdout: &mut WOut,
) -> Result<i32, CloudAccountsError> {
    let uid = current_uid();
    let runtime_dir = shared_codex_runtime_dir_path(env, None, Some(uid));
    let mut lease_id: Option<String> = None;
    let mut account_id: Option<String> = None;
    if runtime_dir.exists() {
        if let Some(parent) = runtime_dir.parent() {
            assert_safe_runtime_dir(parent, true, Some(uid), "PDD Codex runtime root")?;
        }
        assert_safe_runtime_dir(&runtime_dir, true, Some(uid), "PDD Codex runtime")?;
        if let Ok((lid, aid)) = with_codex_runtime_lock(&runtime_dir, || {
            let meta = read_safe_json_regular_file(&runtime_dir.join("lease.json"), Some(uid));
            let found_lid = meta
                .as_ref()
                .and_then(|m| {
                    m.get("lease_id")
                        .and_then(Value::as_str)
                        .map(|s| s.trim().to_string())
                })
                .filter(|s| !s.is_empty());
            let found_aid = meta
                .as_ref()
                .and_then(|m| {
                    m.get("account_id")
                        .and_then(Value::as_str)
                        .map(|s| s.trim().to_string())
                })
                .filter(|s| !s.is_empty());
            unlink_quiet(&runtime_dir.join("auth.json"));
            unlink_quiet(&runtime_dir.join("lease.json"));
            stop_codex_app_server_daemon_if_running(&runtime_dir, env, Some(codex_bin));
            Ok((found_lid, found_aid))
        }) {
            lease_id = lid;
            account_id = aid;
        }
    }
    let _ = account_id;
    purge_all_codex_catalog_cache(env);
    if let Some(ref lid) = lease_id {
        let _ = release_cloud_lease(lid, cwd, env, 2500);
    }
    let _ = writeln!(
        stdout,
        "Cleared PDD Codex session lease (your personal ~/.codex/auth.json was not touched)."
    );
    Ok(0)
}

/// Apply a heartbeat refresh reply onto `lease.json`, updating rotated seat metadata
/// (`account_id`, `label`, `is_owner`, `owner_login`) and clearing stale seat fields on switch.
pub fn apply_codex_heartbeat_refresh(
    meta_path: &Path,
    target_id: &str,
    reply: &Value,
    now_ms: i64,
) {
    let Some(exp) = reply.get("expires_at").and_then(Value::as_str) else {
        return;
    };
    let Some(mut cur) = read_safe_json_regular_file(meta_path, Some(current_uid())) else {
        return;
    };
    if cur.get("lease_id").and_then(Value::as_str) != Some(target_id) {
        return;
    }
    cur.insert("expires_at".to_string(), Value::String(exp.to_string()));
    cur.insert(
        "last_heartbeat_at".to_string(),
        Value::String(iso_from_epoch_ms(now_ms)),
    );
    let updates = super::session::heartbeat_seat_updates(
        cur.get("account_id").and_then(Value::as_str),
        reply,
    );
    cur.extend(updates);
    let txt = format!(
        "{}\n",
        serde_json::to_string_pretty(&Value::Object(cur)).unwrap_or_else(|_| "{}".to_string())
    );
    let _ = write_atomic_private(meta_path, txt.as_bytes(), 0o700, 0o600);
}

/// A pinned session keeps its seat, so the lease expiry and `last_heartbeat_at` move forward.
pub fn apply_pinned_codex_heartbeat_refresh(meta_path: &Path, target_id: &str, reply: &Value) {
    apply_pinned_codex_heartbeat_refresh_at(meta_path, target_id, reply, now_epoch_ms());
}

/// Deterministic timestamp variant of `apply_pinned_codex_heartbeat_refresh`.
pub fn apply_pinned_codex_heartbeat_refresh_at(
    meta_path: &Path,
    target_id: &str,
    reply: &Value,
    now_ms: i64,
) {
    let Some(exp) = reply.get("expires_at").and_then(Value::as_str) else {
        return;
    };
    let Some(mut cur) = read_safe_json_regular_file(meta_path, Some(current_uid())) else {
        return;
    };
    if cur.get("lease_id").and_then(Value::as_str) != Some(target_id) {
        return;
    }
    cur.insert("expires_at".to_string(), Value::String(exp.to_string()));
    cur.insert(
        "last_heartbeat_at".to_string(),
        Value::String(iso_from_epoch_ms(now_ms)),
    );
    let txt = format!(
        "{}\n",
        serde_json::to_string_pretty(&Value::Object(cur)).unwrap_or_else(|_| "{}".to_string())
    );
    let _ = write_atomic_private(meta_path, txt.as_bytes(), 0o700, 0o600);
}

fn codex_heartbeat_record(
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

pub(super) fn start_codex_heartbeat(
    session: &CodexRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: &str,
    on_invalidated: Option<Arc<dyn Fn() + Send + Sync>>,
) -> HeartbeatHandle {
    let Some(ref lease_id) = session.lease_id else {
        return HeartbeatHandle::noop();
    };
    let meta_path = session.runtime_dir.join("lease.json");
    let auth_path = session.runtime_dir.join("auth.json");
    let rt_dir = session.runtime_dir.clone();
    let pinned = session.pinned;
    let holder_pid = session.pid;
    let env_inv = env.clone();
    let bin_inv = codex_bin.to_string();
    let meta_ref = meta_path.clone();
    let meta_inv = meta_path.clone();
    let refresh_lease_id = lease_id.clone();
    let inv_lease_id = lease_id.clone();
    let inv_account_id = session.account_id.clone();

    HeartbeatHandle::start_for_current_lease(
        HeartbeatConfig {
            initial_lease_id: lease_id.clone(),
            lease_path: meta_path,
            runtime_dir: session.runtime_dir.clone(),
            shared: !pinned,
            lock_name: "lock".to_string(),
            lock_label: "PDD Codex runtime".to_string(),
            timeout_code: "lock_timeout".to_string(),
            interval_ms: DEFAULT_HEARTBEAT_INTERVAL_MS,
            min_spacing_ratio: 0.75,
            jitter_cap_ms: 30_000,
            jitter_ratio: 0.2,
            heartbeat_timeout_ms: 5000,
            cwd: cwd.to_path_buf(),
            env: env.clone(),
        },
        move |target_id, reply| {
            if target_id != refresh_lease_id {
                return;
            }
            if pinned {
                apply_pinned_codex_heartbeat_refresh(&meta_ref, target_id, reply);
                return;
            }
            apply_codex_heartbeat_refresh(&meta_ref, target_id, reply, now_epoch_ms());
        },
        move |target_id| {
            if codex_heartbeat_record(&meta_inv, &inv_lease_id, target_id).is_none() {
                return;
            }
            unlink_quiet(&meta_inv);
            if let Some(ref aid) = inv_account_id {
                purge_codex_catalog_cache_for_account(&env_inv, aid);
            }
            if let Some(ref hook) = on_invalidated {
                hook();
            }
            if pinned {
                return;
            }
            let pids_dir = rt_dir.join("pids");
            let remaining = sweep_live_pids(&pids_dir, false, &default_is_pid_alive);
            let other_live = remaining.iter().any(|&p| p != holder_pid);
            if !other_live {
                unlink_quiet(&auth_path);
                stop_codex_app_server_daemon_if_running(&rt_dir, &env_inv, Some(&bin_inv));
            }
        },
    )
}

fn symlink(src: &Path, dst: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(src, dst)
    }
    #[cfg(windows)]
    {
        if src.is_dir() {
            std::os::windows::fs::symlink_dir(src, dst)
        } else {
            std::os::windows::fs::symlink_file(src, dst)
        }
    }
}
