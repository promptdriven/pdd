//! Dedicated PDD Codex launcher (`pdd-codex`) matching `src/pdd-codex.mjs`.
//!
//! Shares one `~/.codex` home + one PID-refcounted runtime dir per machine, passes gateway
//! routing via `-c` flags, and cleans up `auth.json` + lease on last exit without touching
//! personal `~/.codex/auth.json`.

use super::codex_exec::{
    format_codex_lease_error, is_codex_exec_subcommand, run_codex_exec_with_failover,
    CodexExecRunContext,
};
use super::seat_visibility::{resolve_codex_seat_notice, CodexSeatMeta, CodexSeatNoticeInput};
use super::session::{
    assert_safe_runtime_dir, is_auto_fail_open_lease_error, parse_wrapper_leading_args,
    spawn_wrapped_binary, strip_pdd_env, sweep_live_pids, HeartbeatConfig, HeartbeatHandle,
    WrapperInvocation, WrapperSignalGuard, DEFAULT_HEARTBEAT_INTERVAL_MS,
    MIN_REUSABLE_LEASE_REMAINING_MS,
};
pub use super::session::{resolve_codex_runtime_root, shared_codex_runtime_dir_path};
use crate::cloud::classify::is_reauth_required_account;
use crate::cloud::client::release_cloud_lease;
use crate::cloud::state::{
    is_cloud_accounts_active, local_codex_home, read_cloud_accounts_state,
    write_cloud_accounts_state, StateUpdate,
};
use crate::config::codex_gateway::{
    build_codex_gateway_cli_args, build_gateway_auth_json, resolve_codex_gateway_endpoints,
    resolve_effective_sqlite_home, stop_codex_app_server_daemon, strip_codex_cli_env_exclude_args,
    sync_managed_codex_home_links, CodexGatewayCliArgsInput,
};
use crate::config::codex_mirror::{
    build_codex_home_mirror_cli_args, ensure_user_codex_home_baseline,
    needs_codex_config_writeback_normalization, normalize_codex_config_writeback,
};
use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
use crate::core::types::{
    iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError,
};
use crate::leases::{lease_cloud_account, LeaseRequest};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, current_uid, read_json_object_quiet, resolve_absolute, unlink_quiet,
    write_atomic_private,
};
use pdd_infra::redact::{redact_secrets, remember_secret};
use pdd_infra::subprocess::{default_is_pid_alive, signal_to_exit_code};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use uuid::Uuid;

const STRIPPED_PROVIDER_ENV_VARS: &[&str] = &[
    "OPENAI_API_KEY",
    "CODEX_API_KEY",
    "CODEX_ACCESS_TOKEN",
    "OPENAI_BASE_URL",
    "PDD_CODEX_GATEWAY_GRANT",
    "CODEX_CONNECTORS_TOKEN",
];

const NO_LEASE_TOP_FLAGS: &[&str] = &["--version", "-V", "--help", "-h"];
const NO_LEASE_SUBCOMMANDS: &[&str] = &["help", "completion"];
const LOCAL_MCP_SUBCOMMANDS: &[&str] = &["add", "remove", "list", "get"];
const LOCAL_OFFLINE_SUBCOMMANDS: &[&str] = &[
    "features",
    "apply",
    "a",
    "archive",
    "unarchive",
    "delete",
    "migrate-rollouts",
    "migrate-nfs-db",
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
];

pub const PDD_CODEX_HELP_TEXT: &str = "\
pdd-codex — Launch Codex through your PDD Cloud shared account pool.

Usage:
  pdd-codex [CODEX_ARGS...]
  pdd-codex --account <label> [CODEX_ARGS...]
  pdd-codex logout
  pdd-codex --pdd-help

Behavior:
  - Never touches your personal ~/.codex/auth.json or stock `codex` command.
  - Uses your real ~/.codex/config.toml, chats, skills, plugins, and MCP servers.
  - Shares one temporary runtime folder and one PDD Cloud lease across concurrent sessions.
  - Automatically rotates accounts server-side when quota is reached (unless --account is set).
  - Deletes the temporary runtime auth.json and revokes the lease when the last session exits.
";

fn is_known_codex_or_wrapper_option(token: &str) -> bool {
    if token.is_empty() {
        return false;
    }
    if token == "--"
        || token == "--account"
        || token.starts_with("--account=")
        || token == "--pdd-help"
    {
        return true;
    }
    let flag_name = if token.starts_with("--") {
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
    show_pdd_help: bool,
    codex_args: Vec<String>,
}

impl ParsedCodexArgs {
    pub fn preferred_account(&self) -> Option<&str> {
        self.preferred_account.as_deref()
    }

    pub fn show_pdd_help(&self) -> bool {
        self.show_pdd_help
    }

    pub fn codex_args(&self) -> &[String] {
        &self.codex_args
    }
}

pub fn parse_pdd_codex_args(argv: &[String]) -> Result<ParsedCodexArgs, CloudAccountsError> {
    parse_codex_args(argv, WrapperInvocation::Standalone)
}

fn parse_codex_args(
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
    let (preferred_account, show_pdd_help, codex_args) = parsed.into_parts();
    Ok(ParsedCodexArgs {
        preferred_account,
        show_pdd_help,
        codex_args,
    })
}

struct CodexInvocation {
    subcommand: String,
    sub_args: Vec<String>,
    has_help_or_version: bool,
}

fn inspect_codex_invocation(codex_args: &[String]) -> CodexInvocation {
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
        if token.starts_with("--") && token.contains('=') {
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

fn with_codex_runtime_lock<T, F>(runtime_dir: &Path, f: F) -> Result<T, CloudAccountsError>
where
    F: FnOnce() -> Result<T, CloudAccountsError>,
{
    let opts = DirectoryLockOptions::standard("lock", "lock_timeout", "PDD Codex runtime");
    with_directory_lock(runtime_dir, &opts, f)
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
    is_owner: Option<bool>,
    owner_login: Option<String>,
    auto_rotate: bool,
    backend_api_url: String,
    native_backend_api: bool,
    expires_at: Option<String>,
    grant_token: String,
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
) -> Option<RuntimeLeaseInfo> {
    let meta = read_json_object_quiet(&runtime_dir.join("lease.json"))?;
    let auth = read_json_object_quiet(&runtime_dir.join("auth.json"))?;
    if meta.get("invalidated").and_then(Value::as_bool) == Some(true) {
        return None;
    }
    if meta.get("auto_rotate").and_then(Value::as_bool) != Some(true) {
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
    Some(RuntimeLeaseInfo {
        lease_id: Some(lease_id),
        account_id: meta
            .get("account_id")
            .and_then(Value::as_str)
            .map(String::from),
        label: meta.get("label").and_then(Value::as_str).map(String::from),
        is_owner,
        owner_login,
        auto_rotate: true,
        backend_api_url,
        native_backend_api: meta.get("native_backend_api").and_then(Value::as_bool) != Some(false),
        expires_at: Some(expires_str),
        grant_token,
    })
}

fn write_codex_lease_files(
    runtime_dir: &Path,
    lease_reply: &Value,
    auto_rotate: bool,
    now_ms: i64,
    pid: Option<u32>,
    fallback_account: Option<&Map<String, Value>>,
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
    let auth_payload = build_gateway_auth_json(ep.grant_token(), plan_type, Some(now_ms));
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
    let expires_at = lease
        .get("expires_at")
        .and_then(Value::as_str)
        .map(String::from);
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
        "obtained_at": now_iso,
        "last_heartbeat_at": now_iso,
    });
    if let Some(p) = pid.filter(|&p| p > 0) {
        if let Some(obj) = meta_payload.as_object_mut() {
            obj.insert("pid".to_string(), Value::from(p));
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
        is_owner,
        owner_login,
        auto_rotate,
        backend_api_url,
        native_backend_api: ep.native_backend_api(),
        expires_at,
        grant_token: ep.grant_token().to_string(),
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
    is_owner: Option<bool>,
    owner_login: Option<String>,
    auto_rotate: bool,
    backend_api_url: String,
    native_backend_api: bool,
    expires_at: Option<String>,
    grant_token: String,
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

    pub(super) fn native_backend_api(&self) -> bool {
        self.native_backend_api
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
    acquire_shared_codex_session_with_options(cwd, env, codex_bin, &[], false)
}

pub(super) fn acquire_shared_codex_session_with_options(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: Option<&str>,
    skip_account_ids: &[String],
    force_fresh: bool,
) -> Result<CodexRuntimeSession, CloudAccountsError> {
    let now_ms = now_epoch_ms();
    let my_pid = std::process::id();
    let uid = current_uid();
    let runtime_dir = shared_codex_runtime_dir_path(env, None, Some(uid));
    let user_codex_home = local_codex_home(env);

    if let Some(parent) = runtime_dir.parent() {
        assert_safe_runtime_dir(parent, true, Some(uid), "PDD Codex runtime root")?;
    }
    assert_safe_runtime_dir(&runtime_dir, true, Some(uid), "PDD Codex runtime")?;
    assert_codex_home_not_inside_runtime_dir(&user_codex_home, &runtime_dir)?;

    with_codex_runtime_lock(&runtime_dir, || {
        let pids_dir = runtime_dir.join("pids");
        let existing_live = sweep_live_pids(&pids_dir, true, &default_is_pid_alive);
        let other_live_exists = existing_live.iter().any(|&p| p != my_pid);
        let my_pid_file = pids_dir.join(my_pid.to_string());
        let pid_body = json!({
            "pid": my_pid,
            "started_at": iso_from_epoch_ms(now_ms),
        })
        .to_string();
        write_atomic_private(&my_pid_file, pid_body.as_bytes(), 0o700, 0o600)
            .map_err(|e| CloudAccountsError::new(e, "io_error"))?;

        let acquire = (|| -> Result<CodexRuntimeSession, CloudAccountsError> {
            let saved_state = read_cloud_accounts_state(env);
            let saved_active = saved_state.active_for("codex");
            let saved_active_id = saved_active
                .filter(|a| a.get("state").and_then(Value::as_str) != Some("reauth_required"))
                .and_then(|a| a.get("account_id"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty());

            let existing = if force_fresh || !other_live_exists {
                None
            } else {
                read_reusable_runtime_lease(&runtime_dir, now_ms, saved_active).filter(|ex| {
                    let skipped = ex
                        .account_id
                        .as_deref()
                        .is_some_and(|aid| skip_account_ids.iter().any(|s| s == aid));
                    let locally_reauth = ex
                        .account_id
                        .as_deref()
                        .is_some_and(|aid| saved_state.reauth().contains_key(aid));
                    !skipped && !locally_reauth
                })
            };

            if let Some(ex) = existing {
                let (u_home, u_cfg) = prepare_runtime_codex_home(&user_codex_home, &runtime_dir)?;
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
                    is_owner: ex.is_owner,
                    owner_login: ex.owner_login,
                    auto_rotate: ex.auto_rotate,
                    backend_api_url: ex.backend_api_url,
                    native_backend_api: ex.native_backend_api,
                    expires_at: ex.expires_at,
                    grant_token: ex.grant_token,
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
            req.now_ms = Some(now_ms);
            let lease_reply = lease_cloud_account(&req, cwd, env)?;

            if lease_reply.get("state").and_then(Value::as_str) == Some("all_cooling") {
                if !other_live_exists || force_fresh {
                    unlink_quiet(&runtime_dir.join("auth.json"));
                    unlink_quiet(&runtime_dir.join("lease.json"));
                    stop_codex_app_server_daemon(&runtime_dir, env, codex_bin);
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
                    unlink_quiet(&runtime_dir.join("auth.json"));
                    unlink_quiet(&runtime_dir.join("lease.json"));
                    stop_codex_app_server_daemon(&runtime_dir, env, codex_bin);
                }
                return Err(err);
            }
            if lease_reply.get("state").and_then(Value::as_str) != Some("leased") {
                if !other_live_exists || force_fresh {
                    unlink_quiet(&runtime_dir.join("auth.json"));
                    unlink_quiet(&runtime_dir.join("lease.json"));
                    stop_codex_app_server_daemon(&runtime_dir, env, codex_bin);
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
            )?;
            let (u_home, u_cfg) = prepare_runtime_codex_home(&user_codex_home, &runtime_dir)?;
            stop_codex_app_server_daemon(&runtime_dir, env, codex_bin);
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
                is_owner: lease_info.is_owner,
                owner_login: lease_info.owner_login,
                auto_rotate: lease_info.auto_rotate,
                backend_api_url: lease_info.backend_api_url,
                native_backend_api: lease_info.native_backend_api,
                expires_at: lease_info.expires_at,
                grant_token: lease_info.grant_token,
            })
        })();

        if acquire.is_err() {
            unlink_quiet(&my_pid_file);
        }
        acquire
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
        let cur = read_json_object_quiet(&runtime_dir.join("lease.json"));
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
            stop_codex_app_server_daemon(runtime_dir, env, codex_bin);
        }
        Ok(target_lease_id.map(String::from))
    });
    let lid_to_release = evicted_lease_id
        .ok()
        .flatten()
        .or_else(|| session.lease_id.clone());
    if let Some(ref lid) = lid_to_release {
        let _ = release_cloud_lease(lid, cwd, env, 2500);
    }
}

pub(super) fn release_shared_codex_session_pid(runtime_dir: &Path, pid: u32) {
    let locked = with_codex_runtime_lock(runtime_dir, || {
        let pids_dir = runtime_dir.join("pids");
        unlink_quiet(&pids_dir.join(pid.to_string()));
        let _ = sweep_live_pids(&pids_dir, true, &default_is_pid_alive);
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
    let locked = with_codex_runtime_lock(runtime_dir, || {
        let pids_dir = runtime_dir.join("pids");
        unlink_quiet(&pids_dir.join(pid.to_string()));
        let remaining = sweep_live_pids(&pids_dir, true, &default_is_pid_alive);
        if !remaining.is_empty() {
            return Ok(None);
        }
        let lease_id = read_json_object_quiet(&runtime_dir.join("lease.json"))
            .and_then(|m| {
                m.get("lease_id")
                    .and_then(Value::as_str)
                    .map(|s| s.trim().to_string())
            })
            .filter(|s| !s.is_empty());
        unlink_quiet(&runtime_dir.join("auth.json"));
        unlink_quiet(&runtime_dir.join("lease.json"));
        stop_codex_app_server_daemon(runtime_dir, env, codex_bin);
        Ok(lease_id)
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
    let now_ms = now_epoch_ms();
    let my_pid = std::process::id();
    let uid = current_uid();
    let root = resolve_absolute(&resolve_codex_runtime_root(env, None));
    assert_safe_runtime_dir(&root, true, Some(uid), "PDD Codex runtime root")?;
    let unique = &Uuid::new_v4().simple().to_string()[..12];
    let pin_dir = root.join(format!("pdd-codex-pin-{unique}"));
    create_private_dir_atomic(&pin_dir, false).map_err(|e| {
        CloudAccountsError::new(format!("mkdir {}: {e}", pin_dir.display()), "io_error")
    })?;

    let user_codex_home = local_codex_home(env);
    let res = (|| -> Result<CodexRuntimeSession, CloudAccountsError> {
        assert_codex_home_not_inside_runtime_dir(&user_codex_home, &pin_dir)?;
        let mut req = LeaseRequest::for_provider("codex");
        req.preferred_label = Some(preferred_label);
        req.current_account_id = Some(None);
        req.holder_id = "pdd-codex-pin";
        req.update_state = false;
        req.auto_rotate = Some(false);
        req.allow_cooling = true;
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
        )?;
        let (u_home, u_cfg) = prepare_runtime_codex_home(&user_codex_home, &pin_dir)?;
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
            is_owner: lease_info.is_owner,
            owner_login: lease_info.owner_login,
            auto_rotate: lease_info.auto_rotate,
            backend_api_url: lease_info.backend_api_url,
            native_backend_api: lease_info.native_backend_api,
            expires_at: lease_info.expires_at,
            grant_token: lease_info.grant_token,
        })
    })();

    if res.is_err() {
        let _ = fs::remove_dir_all(&pin_dir);
    }
    res
}

pub(super) fn release_pinned_codex_session(
    session: &CodexRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) {
    let _ = fs::remove_dir_all(&session.runtime_dir);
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
    for key in STRIPPED_PROVIDER_ENV_VARS {
        next.remove(*key);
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

fn run_pdd_codex_logout<WOut: Write>(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: &str,
    stdout: &mut WOut,
) -> Result<i32, CloudAccountsError> {
    let uid = current_uid();
    let runtime_dir = shared_codex_runtime_dir_path(env, None, Some(uid));
    let mut lease_id: Option<String> = None;
    if runtime_dir.exists() {
        if let Some(parent) = runtime_dir.parent() {
            assert_safe_runtime_dir(parent, true, Some(uid), "PDD Codex runtime root")?;
        }
        assert_safe_runtime_dir(&runtime_dir, true, Some(uid), "PDD Codex runtime")?;
        if let Ok(lid) = with_codex_runtime_lock(&runtime_dir, || {
            let found = read_json_object_quiet(&runtime_dir.join("lease.json"))
                .and_then(|m| {
                    m.get("lease_id")
                        .and_then(Value::as_str)
                        .map(|s| s.trim().to_string())
                })
                .filter(|s| !s.is_empty());
            unlink_quiet(&runtime_dir.join("auth.json"));
            unlink_quiet(&runtime_dir.join("lease.json"));
            stop_codex_app_server_daemon(&runtime_dir, env, Some(codex_bin));
            Ok(found)
        }) {
            lease_id = lid;
        }
    }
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
    let Some(mut cur) = read_json_object_quiet(meta_path) else {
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
    let beat_acc = reply
        .get("account")
        .filter(|v| v.is_object())
        .unwrap_or(reply);
    let next_acc_id = beat_acc
        .get("account_id")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let prev_acc_id = cur
        .get("account_id")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let switched = matches!((next_acc_id, prev_acc_id), (Some(n), Some(p)) if n != p);
    if let Some(nid) = next_acc_id {
        cur.insert("account_id".to_string(), Value::String(nid.to_string()));
    }
    if let Some(lbl) = beat_acc
        .get("label")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        cur.insert("label".to_string(), Value::String(lbl.to_string()));
    } else if switched {
        cur.insert("label".to_string(), Value::Null);
    }
    if let Some(owner) = beat_acc.get("is_owner").and_then(Value::as_bool) {
        cur.insert("is_owner".to_string(), Value::Bool(owner));
    } else if let Some(shared) = beat_acc.get("shared").and_then(Value::as_bool) {
        cur.insert("is_owner".to_string(), Value::Bool(!shared));
    } else if switched {
        cur.insert("is_owner".to_string(), Value::Null);
    }
    if let Some(login) = beat_acc
        .get("owner_login")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        cur.insert("owner_login".to_string(), Value::String(login.to_string()));
    } else if switched {
        cur.insert("owner_login".to_string(), Value::Null);
    }
    let txt = format!(
        "{}\n",
        serde_json::to_string_pretty(&Value::Object(cur)).unwrap_or_else(|_| "{}".to_string())
    );
    let _ = write_atomic_private(meta_path, txt.as_bytes(), 0o700, 0o600);
}

/// A pinned session keeps its seat, so only the lease expiry moves forward.
pub fn apply_pinned_codex_heartbeat_refresh(meta_path: &Path, target_id: &str, reply: &Value) {
    let Some(exp) = reply.get("expires_at").and_then(Value::as_str) else {
        return;
    };
    let Some(mut cur) = read_json_object_quiet(meta_path) else {
        return;
    };
    if cur.get("lease_id").and_then(Value::as_str) != Some(target_id) {
        return;
    }
    cur.insert("expires_at".to_string(), Value::String(exp.to_string()));
    let txt = format!(
        "{}\n",
        serde_json::to_string_pretty(&Value::Object(cur)).unwrap_or_else(|_| "{}".to_string())
    );
    let _ = write_atomic_private(meta_path, txt.as_bytes(), 0o700, 0o600);
}

pub(super) fn start_codex_heartbeat(
    session: &CodexRuntimeSession,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: &str,
) -> HeartbeatHandle {
    let Some(ref lease_id) = session.lease_id else {
        return HeartbeatHandle::noop();
    };
    let meta_path = session.runtime_dir.join("lease.json");
    let auth_path = session.runtime_dir.join("auth.json");
    let rt_dir = session.runtime_dir.clone();
    let pinned = session.pinned;
    let env_inv = env.clone();
    let bin_inv = codex_bin.to_string();
    let meta_ref = meta_path.clone();
    let meta_inv = meta_path.clone();

    HeartbeatHandle::start(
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
            if pinned {
                apply_pinned_codex_heartbeat_refresh(&meta_ref, target_id, reply);
                return;
            }
            apply_codex_heartbeat_refresh(&meta_ref, target_id, reply, now_epoch_ms());
        },
        move |target_id| {
            if pinned {
                return;
            }
            if let Some(cur) = read_json_object_quiet(&meta_inv) {
                if cur.get("lease_id").and_then(Value::as_str) == Some(target_id) {
                    unlink_quiet(&auth_path);
                    unlink_quiet(&meta_inv);
                    stop_codex_app_server_daemon(&rt_dir, &env_inv, Some(&bin_inv));
                }
            }
        },
    )
}

fn stdio_is_interactive_tty() -> bool {
    std::io::IsTerminal::is_terminal(&std::io::stdin())
        && std::io::IsTerminal::is_terminal(&std::io::stdout())
}

/// Main entrypoint for the `pdd-codex` native binary.
pub fn run_pdd_codex_cli<WOut: Write, WErr: Write>(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32 {
    run_pdd_codex_cli_with_tty(argv, cwd, env, stdout, stderr, stdio_is_interactive_tty())
}

/// Testable entrypoint for `pdd-codex` with explicit interactive TTY flag.
pub fn run_pdd_codex_cli_with_tty<WOut: Write, WErr: Write>(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut WOut,
    stderr: &mut WErr,
    is_interactive_tty: bool,
) -> i32 {
    run_codex(
        argv,
        cwd,
        env,
        stdout,
        stderr,
        is_interactive_tty,
        WrapperInvocation::Standalone,
    )
}

pub fn run_pdd_codex_subcommand(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> i32 {
    run_codex(
        argv,
        cwd,
        env,
        stdout,
        stderr,
        stdio_is_interactive_tty(),
        WrapperInvocation::Subcommand,
    )
}

fn run_codex(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
    is_interactive_tty: bool,
    wrapper_invocation: WrapperInvocation,
) -> i32 {
    let codex_bin = env
        .get("PDD_CODEX_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .unwrap_or("codex");

    let parsed = match parse_codex_args(argv, wrapper_invocation) {
        Ok(p) => p,
        Err(err) => {
            let _ = writeln!(stderr, "{}", redact_secrets(err.message(), &[]));
            return err.exit_code();
        }
    };

    if parsed.show_pdd_help {
        let _ = write!(stdout, "{PDD_CODEX_HELP_TEXT}");
        return 0;
    }

    let sig_guard = WrapperSignalGuard::install();
    let codex_args = &parsed.codex_args;
    let auto_fail_open = env.get("PDD_CODEX_AUTO_FAIL_OPEN").map(String::as_str) == Some("1")
        && parsed.preferred_account.is_none();
    let passthrough_env = strip_pdd_env(env);
    let invocation = inspect_codex_invocation(codex_args);
    let mcp_sub = if invocation.subcommand == "mcp" {
        inspect_codex_invocation(&invocation.sub_args).subcommand
    } else {
        String::new()
    };
    let login_sub = if invocation.subcommand == "login" {
        inspect_codex_invocation(&invocation.sub_args).subcommand
    } else {
        String::new()
    };

    let is_mcp_help = invocation.subcommand == "mcp" && (mcp_sub.is_empty() || mcp_sub == "help");
    if invocation.has_help_or_version
        || NO_LEASE_SUBCOMMANDS.contains(&invocation.subcommand.as_str())
        || is_mcp_help
    {
        if let Some(sig) = sig_guard.received_signal_name() {
            return signal_to_exit_code(sig);
        }
        let res = spawn_wrapped_binary(codex_bin, codex_args, cwd, &passthrough_env);
        if let Some(err) = res.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to start \"{codex_bin}\": {}",
                redact_secrets(err, &[])
            );
        }
        return res.exit_code();
    }

    if auto_fail_open
        && (invocation.subcommand == "logout"
            || (invocation.subcommand == "login" && login_sub != "status"))
    {
        if let Some(sig) = sig_guard.received_signal_name() {
            return signal_to_exit_code(sig);
        }
        let res = spawn_wrapped_binary(codex_bin, codex_args, cwd, &passthrough_env);
        if let Some(err) = res.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to start \"{codex_bin}\": {}",
                redact_secrets(err, &[])
            );
        }
        return res.exit_code();
    }

    if invocation.subcommand == "logout" {
        return match run_pdd_codex_logout(cwd, env, codex_bin, stdout) {
            Ok(code) => code,
            Err(err) => {
                let _ = writeln!(stderr, "pdd-codex: {}", redact_secrets(err.message(), &[]));
                1
            }
        };
    }

    if invocation.subcommand == "login" && login_sub != "status" {
        let _ = write!(
            stdout,
            "pdd-codex uses PDD Cloud shared accounts and never touches your personal ~/.codex/auth.json.\n\
Run `pdd accounts add --provider codex` to enroll an account, or run `codex login` for your personal account.\n"
        );
        return 0;
    }

    if auto_fail_open && !is_cloud_accounts_active(env, None, Some("codex")) {
        if let Some(sig) = sig_guard.received_signal_name() {
            return signal_to_exit_code(sig);
        }
        let res = spawn_wrapped_binary(codex_bin, codex_args, cwd, &passthrough_env);
        if let Some(err) = res.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to start \"{codex_bin}\": {}",
                redact_secrets(err, &[])
            );
        }
        return res.exit_code();
    }

    let is_local_mcp =
        invocation.subcommand == "mcp" && LOCAL_MCP_SUBCOMMANDS.contains(&mcp_sub.as_str());
    if is_local_mcp || LOCAL_OFFLINE_SUBCOMMANDS.contains(&invocation.subcommand.as_str()) {
        let uid = current_uid();
        let root = resolve_absolute(&resolve_codex_runtime_root(env, None));
        if let Err(err) = assert_safe_runtime_dir(&root, true, Some(uid), "PDD Codex runtime root")
        {
            let _ = writeln!(stderr, "pdd-codex: {}", redact_secrets(err.message(), &[]));
            return 1;
        }
        let unique = &Uuid::new_v4().simple().to_string()[..12];
        let local_dir = root.join(format!("pdd-codex-mcp-{unique}"));
        if let Err(err) = create_private_dir_atomic(&local_dir, false) {
            let _ = writeln!(
                stderr,
                "pdd-codex: {}",
                redact_secrets(&err.to_string(), &[])
            );
            return 1;
        }

        let code = if let Some(sig) = sig_guard.received_signal_name() {
            signal_to_exit_code(sig)
        } else {
            match prepare_runtime_codex_home(&local_codex_home(env), &local_dir) {
                Ok((u_home, u_cfg)) => {
                    if let Some(sig) = sig_guard.received_signal_name() {
                        signal_to_exit_code(sig)
                    } else {
                        let user_cfg_text = fs::read_to_string(&u_cfg).unwrap_or_default();
                        let mut local_flags = Vec::new();
                        if let Some(sq) = resolve_effective_sqlite_home(
                            Some(&u_home),
                            Some(&user_cfg_text),
                            None,
                            env,
                        ) {
                            let q =
                                serde_json::to_string(&sq).unwrap_or_else(|_| "\"\"".to_string());
                            local_flags.push("-c".to_string());
                            local_flags.push(format!("sqlite_home={q}"));
                        }
                        local_flags.extend(build_codex_home_mirror_cli_args(
                            Some(&u_home),
                            Some(&local_dir),
                            Some(&user_cfg_text),
                            env,
                        ));
                        let mut all_args = local_flags;
                        all_args.extend_from_slice(codex_args);
                        let child_env = build_clean_codex_child_env(env, &local_dir, None);
                        let res = spawn_wrapped_binary(codex_bin, &all_args, cwd, &child_env);
                        normalize_writeback_under_lock(
                            &u_home,
                            &local_dir,
                            &u_cfg,
                            Some(&user_cfg_text),
                            env,
                        );
                        if let Some(err) = res.spawn_error() {
                            let _ = writeln!(
                                stderr,
                                "Failed to start \"{codex_bin}\": {}",
                                redact_secrets(err, &[])
                            );
                        }
                        res.exit_code()
                    }
                }
                Err(err) => {
                    let _ = writeln!(stderr, "pdd-codex: {}", redact_secrets(err.message(), &[]));
                    1
                }
            }
        };
        let _ = fs::remove_dir_all(&local_dir);
        return code;
    }

    let pinned_cooling_label = if parsed.preferred_account.is_none() {
        read_cloud_accounts_state(env)
            .active_for("codex")
            .and_then(|active| {
                let is_cooling = active.get("state").and_then(Value::as_str) == Some("cooling");
                let no_auto = active.get("auto_rotate").and_then(Value::as_bool) == Some(false);
                if is_cooling && no_auto {
                    active
                        .get("label")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                        .map(str::to_string)
                } else {
                    None
                }
            })
    } else {
        None
    };
    let effective_pinned_label = parsed
        .preferred_account
        .as_deref()
        .or(pinned_cooling_label.as_deref());
    let session = match effective_pinned_label {
        Some(label) => acquire_pinned_codex_session(label, cwd, env),
        None => acquire_shared_codex_session(cwd, env, Some(codex_bin)),
    };

    let session = match session {
        Ok(s) => s,
        Err(err) => {
            if let Some(sig) = sig_guard.received_signal_name() {
                return signal_to_exit_code(sig);
            }
            if auto_fail_open && is_auto_fail_open_lease_error(&err) {
                let res = spawn_wrapped_binary(codex_bin, codex_args, cwd, &passthrough_env);
                if let Some(se) = res.spawn_error() {
                    let _ = writeln!(
                        stderr,
                        "Failed to start \"{codex_bin}\": {}",
                        redact_secrets(se, &[])
                    );
                }
                return res.exit_code();
            }
            let _ = writeln!(stderr, "{}", format_codex_lease_error(&err));
            return 1;
        }
    };

    if is_codex_exec_subcommand(&invocation.subcommand) {
        return run_codex_exec_with_failover(
            session,
            &CodexExecRunContext {
                codex_bin,
                codex_args,
                cwd,
                env,
                passthrough_env: &passthrough_env,
                auto_fail_open,
                sig_guard: &sig_guard,
            },
            stderr,
        );
    }

    let code = if let Some(sig) = sig_guard.received_signal_name() {
        signal_to_exit_code(sig)
    } else {
        let mut hb = start_codex_heartbeat(&session, cwd, env, codex_bin);
        let user_cfg_text = fs::read_to_string(&session.user_config_path).unwrap_or_default();
        let cli_flags = build_codex_gateway_cli_args(&CodexGatewayCliArgsInput {
            backend_api_url: &session.backend_api_url,
            user_codex_home: Some(&session.user_codex_home),
            runtime_codex_home: Some(&session.runtime_dir),
            empty_subshell_codex_home: None,
            user_config_text: Some(&user_cfg_text),
            native_backend_api: session.native_backend_api,
            codex_args,
            cwd: Some(cwd),
            env,
        });
        let forwarded = strip_codex_cli_env_exclude_args(codex_args);
        let mut full_args = cli_flags;
        full_args.extend(forwarded);
        let child_env =
            build_clean_codex_child_env(env, &session.runtime_dir, Some(&session.grant_token));
        let seat_meta = CodexSeatMeta {
            label: session.label.clone(),
            account_id: session.account_id.clone(),
            pinned: session.pinned,
            auto_rotate: Some(session.auto_rotate),
            is_owner: session.is_owner,
            shared: None,
            access_type: None,
            owner_login: session.owner_login.clone(),
        };
        let seat_notice = resolve_codex_seat_notice(&CodexSeatNoticeInput {
            codex_args,
            is_interactive_tty,
            seat: Some(&seat_meta),
        });
        if seat_notice.should_print() {
            if let Some(notice) = seat_notice.notice() {
                let _ = writeln!(stderr, "{}", redact_secrets(notice, &[]));
                let _ = stderr.flush();
            }
        }
        let res = spawn_wrapped_binary(codex_bin, &full_args, cwd, &child_env);
        normalize_writeback_under_lock(
            &session.user_codex_home,
            &session.runtime_dir,
            &session.user_config_path,
            Some(&user_cfg_text),
            env,
        );
        hb.stop();
        if let Some(err) = res.spawn_error() {
            let _ = writeln!(
                stderr,
                "Failed to start \"{codex_bin}\": {}",
                redact_secrets(err, &[])
            );
        }
        res.exit_code()
    };

    if session.pinned {
        release_pinned_codex_session(&session, cwd, env);
    } else {
        let _ = release_shared_codex_session(
            &session.runtime_dir,
            session.pid,
            cwd,
            env,
            Some(codex_bin),
        );
    }
    code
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
