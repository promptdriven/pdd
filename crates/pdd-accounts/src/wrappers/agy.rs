// Prompt: prompts/cli/pdd-agy.prompt.md

use super::agy_profile::{Profile, TOKEN_PATH};
use super::agy_proxy::{
    DedupeCache, LeaseInvalidator, LeaseReacquirer, LeaseRoute, PurgeReason, SessionProxy,
    UpstreamProxyConfig, PLACEHOLDER,
};
use super::agy_selection::{
    extract_group_quota, format_gemini_fallback_notice, format_pinned_depleted_warning,
    parse_requested_model_group, read_settings_default_model_group, select_agy_candidate,
    shared_lease_decision, AgyModelGroup, SharedLeaseDisposition,
};
use super::session::{
    assert_safe_runtime_dir, is_auto_fail_open_lease_error, is_safe_readable_dir, metadata_uid,
    parse_wrapper_leading_args, read_safe_json_regular_file, spawn_session_binary, strip_pdd_env,
    sweep_live_pids, write_misplaced_wrapper_flag_hint, HeartbeatConfig, HeartbeatHandle,
    WrapperInvocation, WrapperSignalGuard, DEFAULT_HEARTBEAT_INTERVAL_MS,
    MIN_REUSABLE_LEASE_REMAINING_MS,
};
use crate::cloud::classify::is_reauth_required_account;
use crate::cloud::client::{heartbeat_cloud_lease, list_cloud_accounts, release_cloud_lease};
use crate::cloud::state::{
    read_cloud_accounts_state, resolve_home_dir_opt, AgySessionMetadata, AGY_SESSION_METADATA_FILE,
};
use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
use crate::core::types::{
    iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError,
};
use crate::leases::{
    extract_preferred_unavailable_fallback, format_paid_credits_launch_notice,
    format_preferred_unavailable_fallback_notice, is_paid_credits_lease_reply, lease_cloud_account,
    LeaseRequest,
};
use crate::wrappers::session::{default_is_pid_alive, signal_to_exit_code};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, current_uid, read_json_object_quiet, resolve_absolute,
    resolve_pdd_state_base, unlink_quiet, write_atomic_private,
};
use pdd_infra::redact::{redact_secrets, remember_secret};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{mpsc, Arc};
use std::time::Duration;
use url::Url;
use uuid::Uuid;

const CLEANUP_FLAG: &str = "--pdd-internal-agy-cleanup";
const LOCK_LABEL: &str = "pdd-agy runtime";
const REUSE_PROBE_TIMEOUT_MS: i64 = 2500;
const FAST_PATH_WARM_WINDOW_MS: i64 = 60_000;
const ORPHAN_METADATA_LESS_GRACE_MS: u64 = 600_000;

const OFFLINE_PASSTHROUGH_TOKENS: [&str; 12] = [
    "--version",
    "-v",
    "--help",
    "-h",
    "help",
    "changelog",
    "mcp",
    "plugin",
    "plugins",
    "conversations",
    "agent",
    "agents",
];

const INFERENCE_OR_SESSION_FLAGS: [&str; 15] = [
    "-p",
    "--print",
    "--prompt",
    "-i",
    "--prompt-interactive",
    "-m",
    "--model",
    "--conversation",
    "-r",
    "--resume",
    "-c",
    "--continue",
    "--hub",
    "--remote-agent",
    "--remote-control",
];

#[derive(Clone, Debug, Eq, PartialEq)]
struct OfflinePassthroughDecision<'a> {
    offline_passthrough: bool,
    matched_token: Option<&'a str>,
    reason: Option<&'static str>,
}

fn token_is_inference_or_session_flag(token: &str) -> bool {
    INFERENCE_OR_SESSION_FLAGS.iter().any(|flag| {
        token == *flag
            || token
                .strip_prefix(flag)
                .is_some_and(|rest| rest.starts_with('='))
    })
}

fn classify_agy_offline_passthrough(
    rest_args: &[String],
    has_wrapper_session_flag: bool,
) -> OfflinePassthroughDecision<'_> {
    let Some(first) = rest_args.first().map(String::as_str) else {
        return OfflinePassthroughDecision {
            offline_passthrough: false,
            matched_token: None,
            reason: Some("empty_args"),
        };
    };
    if has_wrapper_session_flag {
        return OfflinePassthroughDecision {
            offline_passthrough: false,
            matched_token: None,
            reason: Some("wrapper_session_flag"),
        };
    }
    if rest_args
        .iter()
        .take_while(|arg| arg.as_str() != "--")
        .any(|arg| token_is_inference_or_session_flag(arg.as_str()))
    {
        return OfflinePassthroughDecision {
            offline_passthrough: false,
            matched_token: None,
            reason: Some("inference_flag_present"),
        };
    }
    if OFFLINE_PASSTHROUGH_TOKENS.contains(&first) {
        return OfflinePassthroughDecision {
            offline_passthrough: true,
            matched_token: Some(first),
            reason: None,
        };
    }
    OfflinePassthroughDecision {
        offline_passthrough: false,
        matched_token: None,
        reason: Some("not_offline_command"),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SharedLeaseFastPath {
    FastReuse,
    ProbeCloud,
    InvalidLocal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SharedLeaseFastPathDecision {
    decision: SharedLeaseFastPath,
    reason: &'static str,
}

#[derive(Clone, Copy, Debug)]
struct SharedLeaseFastPathInput<'a> {
    invalidated: bool,
    account_id: Option<&'a str>,
    has_live_pids: bool,
    remaining_ms: i64,
    min_remaining_ms: i64,
    heartbeat_age_ms: Option<i64>,
    warm_window_ms: i64,
    requested_pool: Option<&'a str>,
    cached_pool: Option<&'a str>,
    cached_gemini_depleted: Option<bool>,
    cached_claude_gpt_depleted: Option<bool>,
    cached_used_gemini_fallback: bool,
    pinned_default_id: Option<&'a str>,
}

fn non_blank(raw: Option<&str>) -> Option<&str> {
    raw.map(str::trim).filter(|s| !s.is_empty())
}

fn decide_shared_lease_fast_path(
    input: SharedLeaseFastPathInput<'_>,
) -> SharedLeaseFastPathDecision {
    if input.invalidated || !input.has_live_pids || input.remaining_ms <= input.min_remaining_ms {
        return SharedLeaseFastPathDecision {
            decision: SharedLeaseFastPath::InvalidLocal,
            reason: "not_reusable_locally",
        };
    }
    let Some(account_id) = non_blank(input.account_id) else {
        return SharedLeaseFastPathDecision {
            decision: SharedLeaseFastPath::ProbeCloud,
            reason: "missing_account_id",
        };
    };
    if let Some(pin) = non_blank(input.pinned_default_id) {
        if pin != account_id {
            return SharedLeaseFastPathDecision {
                decision: SharedLeaseFastPath::ProbeCloud,
                reason: "pinned_default_mismatch",
            };
        }
    }
    match input.heartbeat_age_ms {
        Some(age) if age >= 0 && age <= input.warm_window_ms => {}
        _ => {
            return SharedLeaseFastPathDecision {
                decision: SharedLeaseFastPath::ProbeCloud,
                reason: "heartbeat_stale",
            };
        }
    }
    let Some(cached_pool) = non_blank(input.cached_pool) else {
        return SharedLeaseFastPathDecision {
            decision: SharedLeaseFastPath::ProbeCloud,
            reason: "missing_cached_pool",
        };
    };
    match non_blank(input.requested_pool) {
        Some("gemini") => {
            if input.cached_gemini_depleted != Some(false) {
                return SharedLeaseFastPathDecision {
                    decision: SharedLeaseFastPath::ProbeCloud,
                    reason: "pool_mismatch",
                };
            }
        }
        Some("claude_gpt") => {
            if cached_pool != "claude_gpt" || input.cached_claude_gpt_depleted != Some(false) {
                return SharedLeaseFastPathDecision {
                    decision: SharedLeaseFastPath::ProbeCloud,
                    reason: "pool_mismatch",
                };
            }
        }
        Some(_) => {
            return SharedLeaseFastPathDecision {
                decision: SharedLeaseFastPath::ProbeCloud,
                reason: "pool_mismatch",
            };
        }
        None => {
            let gemini_ok = input.cached_gemini_depleted == Some(false);
            let fallback_ok = input.cached_used_gemini_fallback
                && input.cached_claude_gpt_depleted == Some(false);
            if !gemini_ok && !fallback_ok {
                return SharedLeaseFastPathDecision {
                    decision: SharedLeaseFastPath::ProbeCloud,
                    reason: "pool_mismatch",
                };
            }
        }
    }
    SharedLeaseFastPathDecision {
        decision: SharedLeaseFastPath::FastReuse,
        reason: "warm_local_match",
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SessionSweepDecision {
    sweep: bool,
    reason: &'static str,
}

fn should_sweep_session_dir(
    valid_session_name: bool,
    is_current_session: bool,
    is_safe_dir: bool,
    recorded_pids_count: usize,
    any_pid_alive: bool,
    dir_age_ms: Option<u64>,
    grace_window_ms: u64,
) -> SessionSweepDecision {
    if !valid_session_name {
        return SessionSweepDecision {
            sweep: false,
            reason: "invalid_name",
        };
    }
    if is_current_session {
        return SessionSweepDecision {
            sweep: false,
            reason: "current_session",
        };
    }
    if !is_safe_dir {
        return SessionSweepDecision {
            sweep: false,
            reason: "unsafe_dir",
        };
    }
    if recorded_pids_count > 0 {
        if any_pid_alive {
            return SessionSweepDecision {
                sweep: false,
                reason: "pid_alive",
            };
        }
        return SessionSweepDecision {
            sweep: true,
            reason: "dead_recorded_pids",
        };
    }
    if dir_age_ms.is_some_and(|age| age >= grace_window_ms) {
        return SessionSweepDecision {
            sweep: true,
            reason: "stale_metadata_less_orphan",
        };
    }
    SessionSweepDecision {
        sweep: false,
        reason: "within_grace_window",
    }
}

const HELP: &str = "\
pdd agy — Launch Antigravity CLI through your PDD Cloud account pool.

Usage:
  pdd agy [AGY_ARGS...]
  pdd agy --account <label> [AGY_ARGS...]
  pdd agy --allow-credits [AGY_ARGS...]
  pdd agy --no-credits [AGY_ARGS...]
  pdd agy --pdd-help

Behavior:
  - Leaves your personal Antigravity login untouched.
  - Put --account <label> (or --account=<label>), --allow-credits, or --no-credits
    before Antigravity flags such as --conversation (for example:
    pdd agy --account <label> --conversation=ID).
  - Use --allow-credits / --no-credits to allow or disallow paid credit fallback.
  - Subcommands update, login, and logout are handled safely without modifying your
    personal Antigravity login.
  - The pdd-agy alias also works.

Enroll with: pdd accounts add --provider agy  (or: pdd accounts import --provider agy)
";

fn root(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_absolute(&resolve_pdd_state_base(env).join("agy-runtime"))
}

fn sessions_root(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_absolute(&resolve_pdd_state_base(env).join("agy-rt"))
}

fn is_short_session_name(name: &str) -> bool {
    name.strip_prefix("s-")
        .is_some_and(|hex| hex.len() == 8 && hex.bytes().all(|b| b.is_ascii_hexdigit()))
}

fn is_legacy_session_name(name: &str) -> bool {
    name.strip_prefix("session-")
        .is_some_and(|suffix| Uuid::parse_str(suffix).is_ok())
}

fn is_valid_session_name(name: &str) -> bool {
    is_short_session_name(name) || is_legacy_session_name(name)
}

fn logout_shared_agy_lease(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<bool, CloudAccountsError> {
    let root = root(env);
    match fs::symlink_metadata(&root) {
        Ok(_) => {
            assert_safe_runtime_dir(&root, true, None, LOCK_LABEL)?;
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(err) => return Err(io_error(err)),
    }
    let (cleared, release_id) = locked(&root, || {
        let shared_path = root.join("shared.json");
        let Some(current) = read_json::<SharedGroup>(&shared_path) else {
            return Ok((false, None));
        };
        let dir = group_dir(&root, current.group);
        let lease_path = dir.join("lease.json");
        let lease_id = read_json::<Lease>(&lease_path).map(|lease| lease.id);
        let _ = Lease::invalidate_file(&lease_path);
        unlink_quiet(&shared_path);
        let should_release =
            sweep_live_pids(&dir.join("pids"), false, &default_is_pid_alive).is_empty();
        if should_release {
            let _ = fs::remove_dir_all(&dir);
            Ok((true, lease_id))
        } else {
            Ok((true, None))
        }
    })?;
    if let Some(lease_id) = release_id {
        let _ = release_cloud_lease(&lease_id, cwd, env, 2500);
    }
    Ok(cleared)
}

pub(crate) fn invalidate_shared_agy_lease(
    env: &BTreeMap<String, String>,
) -> Result<(), CloudAccountsError> {
    let root = root(env);
    // A launch holding the lock may still be waiting to publish the pointer.
    match fs::symlink_metadata(&root) {
        Ok(_) => {
            assert_safe_runtime_dir(&root, true, None, LOCK_LABEL)?;
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(err) => return Err(io_error(err)),
    }
    locked(&root, || match fs::remove_file(root.join("shared.json")) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(err) => Err(io_error(err)),
    })
}

fn locked<T>(
    root: &Path,
    operation: impl FnOnce() -> Result<T, CloudAccountsError>,
) -> Result<T, CloudAccountsError> {
    with_directory_lock(
        root,
        &DirectoryLockOptions::standard(".lock", "runtime_lock_timeout", LOCK_LABEL),
        operation,
    )
}

fn io_error(error: impl std::fmt::Display) -> CloudAccountsError {
    CloudAccountsError::new(error.to_string(), "io_error")
}

fn write_json(path: &Path, data: &impl Serialize) -> Result<(), CloudAccountsError> {
    let bytes = serde_json::to_vec(data).map_err(io_error)?;
    write_atomic_private(path, &bytes, 0o700, 0o600).map_err(io_error)
}

fn read_json<T: serde::de::DeserializeOwned>(path: &Path) -> Option<T> {
    let object = read_json_object_quiet(path)?;
    serde_json::from_value(Value::Object(object)).ok()
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
struct CachedPoolState {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pool: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    gemini_depleted: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    claude_gpt_depleted: Option<bool>,
    #[serde(default)]
    used_gemini_fallback: bool,
}

#[derive(Serialize, Deserialize)]
struct Lease {
    #[serde(rename = "lease_id")]
    id: String,
    route: Url,
    grant: String,
    email: String,
    #[serde(default)]
    account_id: String,
    #[serde(default)]
    label: String,
    #[serde(default)]
    is_owner: Option<bool>,
    #[serde(default)]
    owner_login: Option<String>,
    #[serde(default)]
    invalidated: bool,
    expires_at: String,
    last_heartbeat_at: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    cached_pool_state: Option<CachedPoolState>,
}

impl Lease {
    fn from_reply(reply: &Value) -> Result<Self, CloudAccountsError> {
        let invalid = || {
            CloudAccountsError::new(
                "PDD Cloud returned an invalid agy gateway lease.",
                "invalid_lease",
            )
        };
        if reply["state"] != "leased" {
            let state = reply["state"].as_str().unwrap_or("");
            let code = reply["code"]
                .as_str()
                .or_else(|| reply["error_code"].as_str())
                .unwrap_or(state);
            if state == "reauth_required"
                || code == "reauth_required"
                || reply.get("account").is_some_and(is_reauth_required_account)
            {
                return Err(CloudAccountsError::new(
                    "Your PDD Cloud agy account requires re-authentication. Run `pdd accounts add --provider agy`.",
                    "reauth_required",
                ));
            }
            if state == "all_cooling" || code == "all_cooling" {
                return Err(CloudAccountsError::new(
                    "All PDD Cloud agy accounts are currently cooling down. Run `pdd accounts status` to inspect your pool.",
                    "all_cooling",
                ));
            }
            return Err(CloudAccountsError::new(
                "No PDD Cloud agy account is ready. Run `pdd accounts status` to inspect your pool.",
                "no_ready_account",
            ));
        }
        let lease = &reply["lease"];
        let id = lease["lease_id"]
            .as_str()
            .filter(|id| valid_lease_id(id))
            .ok_or_else(invalid)?;
        let grant = lease["gateway_bearer_token"]
            .as_str()
            .or_else(|| lease["agy_gateway_token"].as_str())
            .filter(|token| token.starts_with("pddg_") && !token.chars().any(char::is_whitespace))
            .ok_or_else(invalid)?;
        remember_secret(grant);
        if lease["delivery_mode"] != "gateway_grant" {
            return Err(invalid());
        }
        let url = lease["agy_gateway_url"]
            .as_str()
            .or_else(|| lease["gateway_base_url"].as_str())
            .ok_or_else(invalid)?;
        let route = normalize_route(url, id).ok_or_else(invalid)?;
        let expires_at = lease["expires_at"]
            .as_str()
            .filter(|value| {
                parse_iso_to_epoch_ms(value).is_some_and(|expiry| expiry > now_epoch_ms())
            })
            .ok_or_else(invalid)?;
        let account = &reply["account"];
        let email = account["email"]
            .as_str()
            .or_else(|| account["account_email"].as_str())
            .or_else(|| account["id_token_email"].as_str())
            .or_else(|| lease["account_email"].as_str())
            .unwrap_or_default();
        Ok(Self {
            id: id.into(),
            route,
            grant: grant.into(),
            email: email.into(),
            account_id: account["account_id"].as_str().unwrap_or_default().into(),
            label: account["label"].as_str().unwrap_or_default().into(),
            is_owner: account["is_owner"]
                .as_bool()
                .or_else(|| account["shared"].as_bool().map(|shared| !shared)),
            owner_login: account["owner_login"].as_str().map(str::to_string),
            invalidated: false,
            expires_at: expires_at.into(),
            last_heartbeat_at: iso_from_epoch_ms(now_epoch_ms()),
            cached_pool_state: None,
        })
    }

    fn record_pool_state(
        &mut self,
        requested_pool: &str,
        summary: Option<&Value>,
        used_gemini_fallback: bool,
    ) {
        let (gemini_depleted, claude_gpt_depleted) = if let Some(acc) = summary {
            (
                Some(extract_group_quota(acc, AgyModelGroup::Gemini).is_depleted()),
                Some(extract_group_quota(acc, AgyModelGroup::ClaudeGpt).is_depleted()),
            )
        } else {
            match requested_pool {
                "claude_gpt" => (None, Some(false)),
                _ => (Some(false), None),
            }
        };
        self.cached_pool_state = Some(CachedPoolState {
            pool: Some(requested_pool.to_string()),
            gemini_depleted,
            claude_gpt_depleted,
            used_gemini_fallback,
        });
    }

    fn reusable(&self) -> bool {
        !self.invalidated
            && parse_iso_to_epoch_ms(&self.expires_at)
                .is_some_and(|expiry| expiry - now_epoch_ms() > MIN_REUSABLE_LEASE_REMAINING_MS)
    }

    fn placeholder_email(&self) -> &str {
        if self.email.trim().is_empty() {
            "agy@pdd.invalid"
        } else {
            &self.email
        }
    }

    fn start_proxy(
        self,
        session: &Path,
        invalidate: Option<LeaseInvalidator>,
        reacquire: Option<LeaseReacquirer>,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
        dedupe: Arc<DedupeCache>,
    ) -> Result<SessionProxy, CloudAccountsError> {
        if direct_upstream.is_some() && !is_loopback_url(&self.route) {
            return Err(CloudAccountsError::new(
                "PDD_AGY_DIRECT_UPSTREAM_URL is only allowed with a loopback gateway route.",
                "invalid_direct_upstream",
            ));
        }
        SessionProxy::start_with_dedupe(
            session,
            LeaseRoute {
                lease_id: self.id,
                route: self.route,
                grant: self.grant,
            },
            invalidate,
            reacquire,
            direct_upstream,
            upstream_proxy,
            dedupe,
        )
        .map_err(io_error)
    }

    fn summary<'a>(&self, accounts: &'a [Value]) -> Option<&'a Value> {
        accounts.iter().find(|acc| {
            acc["provider"] == "agy"
                && ((!self.account_id.is_empty()
                    && acc["account_id"].as_str() == Some(self.account_id.as_str()))
                    || (!self.label.is_empty()
                        && acc["label"].as_str() == Some(self.label.as_str())))
        })
    }

    fn display_label<'a>(
        &'a self,
        summary: Option<&'a Value>,
        fallback: Option<&'a str>,
    ) -> &'a str {
        if !self.label.is_empty() {
            self.label.as_str()
        } else if let Some(fb) = fallback.filter(|s| !s.is_empty()) {
            fb
        } else {
            summary
                .and_then(|a| a["label"].as_str())
                .unwrap_or(&self.account_id)
        }
    }

    fn gemini_fallback_notice(&self, summary: Option<&Value>) -> String {
        let label = self.display_label(summary, None);
        let pct = summary
            .and_then(|a| extract_group_quota(a, AgyModelGroup::ClaudeGpt).effective_left_pct());
        format_gemini_fallback_notice(label, pct)
    }

    fn pinned_depleted_warning(
        &self,
        summary: Option<&Value>,
        pinned_label: &str,
        target_group: AgyModelGroup,
    ) -> Option<String> {
        let acc = summary?;
        let quota = extract_group_quota(acc, target_group);
        quota.is_depleted().then(|| {
            let label = self.display_label(Some(acc), Some(pinned_label));
            format_pinned_depleted_warning(label, target_group, quota.effective_left_pct())
        })
    }

    fn invalidate_file(lease_path: &Path) -> Result<(), CloudAccountsError> {
        if let Some(mut lease) = read_json::<Self>(lease_path) {
            if !lease.invalidated {
                lease.invalidated = true;
                write_json(lease_path, &lease)?;
            }
        }
        Ok(())
    }

    fn validate_or_invalidate(
        &mut self,
        lease_path: &Path,
        requested: Option<AgyModelGroup>,
        pinned_default_id: Option<&str>,
        cwd: &Path,
        env: &BTreeMap<String, String>,
    ) -> (SharedLeaseDisposition, Option<Vec<Value>>) {
        let (disposition, accounts) =
            self.validate_for_reuse(requested, pinned_default_id, cwd, env);
        match disposition {
            SharedLeaseDisposition::Reuse if self.reusable() => {
                (SharedLeaseDisposition::Reuse, accounts)
            }
            SharedLeaseDisposition::SkipPreserveShared => {
                (SharedLeaseDisposition::SkipPreserveShared, accounts)
            }
            _ => {
                self.invalidated = true;
                let _ = write_json(lease_path, self);
                (SharedLeaseDisposition::Invalidate, accounts)
            }
        }
    }

    fn refresh(&mut self, beat: &Value) -> bool {
        let prev_account_id = self.account_id.clone();
        if let Some(expiry) = beat["expires_at"].as_str() {
            self.expires_at = expiry.into();
        }
        let updates = super::session::heartbeat_seat_updates(Some(&self.account_id), beat);
        if let Some(id) = updates.get("account_id").and_then(Value::as_str) {
            self.account_id = id.into();
        }
        if let Some(label) = updates.get("label") {
            self.label = label.as_str().unwrap_or_default().into();
        }
        if let Some(owner) = updates.get("is_owner") {
            self.is_owner = owner.as_bool();
        }
        if let Some(login) = updates.get("owner_login") {
            self.owner_login = login.as_str().map(str::to_string);
        }
        self.last_heartbeat_at = iso_from_epoch_ms(now_epoch_ms());
        let rotated = !self.account_id.is_empty() && self.account_id != prev_account_id;
        if rotated {
            // Clear cached quota-group metadata when heartbeat moves the lease to another seat.
            self.cached_pool_state = None;
        }
        rotated
    }

    fn validate_for_reuse(
        &mut self,
        requested: Option<AgyModelGroup>,
        pinned_default_id: Option<&str>,
        cwd: &Path,
        env: &BTreeMap<String, String>,
    ) -> (SharedLeaseDisposition, Option<Vec<Value>>) {
        let heartbeat_ok = match heartbeat_cloud_lease(&self.id, cwd, env, REUSE_PROBE_TIMEOUT_MS) {
            Ok(Some(beat)) => {
                self.refresh(&beat);
                true
            }
            Err(err) if matches!(err.status(), 401 | 403 | 404 | 409 | 429) => {
                return (SharedLeaseDisposition::Invalidate, None);
            }
            _ => false,
        };
        if self.account_id.is_empty() {
            return (SharedLeaseDisposition::Invalidate, None);
        }
        match list_cloud_accounts(false, cwd, env, REUSE_PROBE_TIMEOUT_MS, Some(0)) {
            Ok(listed) => match listed["accounts"].as_array() {
                Some(accounts) => (
                    shared_lease_decision(&self.account_id, accounts, requested, pinned_default_id),
                    Some(accounts.clone()),
                ),
                None => (
                    if heartbeat_ok {
                        SharedLeaseDisposition::Reuse
                    } else {
                        SharedLeaseDisposition::Invalidate
                    },
                    None,
                ),
            },
            Err(err) => (
                if heartbeat_ok && matches!(err.status(), 0 | 408 | 429 | 500..=599) {
                    SharedLeaseDisposition::Reuse
                } else {
                    SharedLeaseDisposition::Invalidate
                },
                None,
            ),
        }
    }
}

fn valid_lease_id(id: &str) -> bool {
    !id.is_empty()
        && id.len() <= 128
        && id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
}

fn is_loopback_url(url: &Url) -> bool {
    url.host_str().is_some_and(|h| {
        matches!(
            h.to_ascii_lowercase().as_str(),
            "localhost" | "127.0.0.1" | "[::1]"
        )
    })
}

fn normalize_route(url: &str, id: &str) -> Option<Url> {
    let mut url = Url::parse(url).ok()?;
    let loopback = is_loopback_url(&url);
    if !(url.scheme() == "https" || (url.scheme() == "http" && loopback))
        || url.host().is_none()
        || !url.username().is_empty()
        || url.password().is_some()
        || url.query().is_some()
        || url.fragment().is_some()
    {
        return None;
    }
    let path = url.path().trim_end_matches('/');
    let suffix = format!("/v1/agy-gateway/{id}");
    let path = if path.ends_with(&suffix) {
        path.to_string()
    } else if path.ends_with("/v1/agy-gateway") {
        format!("{path}/{id}")
    } else {
        format!("{path}{suffix}")
    };
    url.set_path(&path);
    Some(url)
}

fn parse_direct_upstream_override(
    env: &BTreeMap<String, String>,
) -> Result<Option<Url>, CloudAccountsError> {
    let Some(raw) = env
        .get("PDD_AGY_DIRECT_UPSTREAM_URL")
        .map(|value| value.trim())
        .filter(|value| !value.is_empty())
    else {
        return Ok(None);
    };
    let invalid = || {
        CloudAccountsError::new(
            "Invalid PDD_AGY_DIRECT_UPSTREAM_URL: expected a loopback http(s) origin with a loopback Cloud Accounts endpoint.",
            "invalid_direct_upstream",
        )
    };
    let accounts_raw = env
        .get("PDD_ACCOUNTS_URL")
        .or_else(|| env.get("PDD_CLOUD_URL"))
        .map(|value| value.trim())
        .filter(|value| !value.is_empty())
        .ok_or_else(invalid)?;
    let accounts_url = Url::parse(accounts_raw).map_err(|_| invalid())?;
    if !is_loopback_url(&accounts_url) {
        return Err(invalid());
    }
    let url = Url::parse(raw).map_err(|_| invalid())?;
    if !matches!(url.scheme(), "http" | "https")
        || !is_loopback_url(&url)
        || !url.username().is_empty()
        || url.password().is_some()
        || url.query().is_some()
        || url.fragment().is_some()
    {
        return Err(invalid());
    }
    Ok(Some(url))
}

#[derive(Serialize, Deserialize)]
struct Membership {
    group: Uuid,
    lease_id: String,
    pid: u32,
}

#[derive(Serialize, Deserialize)]
struct SharedGroup {
    group: Uuid,
}

fn group_dir(root: &Path, group: Uuid) -> PathBuf {
    root.join(format!("lease-{group}"))
}

// Callers hold the runtime lock, including when a displaced group's event arrives late.
fn clear_shared_group(root: &Path, group: Uuid) {
    let shared_path = root.join("shared.json");
    if read_json::<SharedGroup>(&shared_path).is_some_and(|current| current.group == group) {
        unlink_quiet(&shared_path);
    }
}

struct SharedLookup {
    reusable: Option<(Uuid, Lease)>,
    preserve_shared: bool,
    accounts: Option<Vec<Value>>,
}

fn find_shared_lease(
    root: &Path,
    requested: Option<AgyModelGroup>,
    pinned_default_id: Option<&str>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<SharedLookup, CloudAccountsError> {
    let Some(current) = read_json::<SharedGroup>(&root.join("shared.json")) else {
        return Ok(SharedLookup {
            reusable: None,
            preserve_shared: false,
            accounts: None,
        });
    };
    let dir = group_dir(root, current.group);
    let lease_path = dir.join("lease.json");
    let has_live_pids =
        || !sweep_live_pids(&dir.join("pids"), false, &default_is_pid_alive).is_empty();
    let Some(mut lease) = read_json::<Lease>(&lease_path).filter(|lease| lease.reusable()) else {
        return Ok(SharedLookup {
            reusable: None,
            preserve_shared: false,
            accounts: None,
        });
    };
    if !has_live_pids() {
        return Ok(SharedLookup {
            reusable: None,
            preserve_shared: false,
            accounts: None,
        });
    }

    remember_secret(&lease.grant);

    let now_ms = now_epoch_ms();
    let remaining_ms = parse_iso_to_epoch_ms(&lease.expires_at)
        .map(|expiry| expiry - now_ms)
        .unwrap_or(0);
    let heartbeat_age_ms = parse_iso_to_epoch_ms(&lease.last_heartbeat_at).map(|ts| now_ms - ts);
    let requested_pool = requested.map(AgyModelGroup::requested_pool);
    let cached = lease.cached_pool_state.as_ref();
    let fast_decision = decide_shared_lease_fast_path(SharedLeaseFastPathInput {
        invalidated: lease.invalidated,
        account_id: Some(lease.account_id.as_str()),
        has_live_pids: true,
        remaining_ms,
        min_remaining_ms: MIN_REUSABLE_LEASE_REMAINING_MS,
        heartbeat_age_ms,
        warm_window_ms: FAST_PATH_WARM_WINDOW_MS,
        requested_pool,
        cached_pool: cached.and_then(|c| c.pool.as_deref()),
        cached_gemini_depleted: cached.and_then(|c| c.gemini_depleted),
        cached_claude_gpt_depleted: cached.and_then(|c| c.claude_gpt_depleted),
        cached_used_gemini_fallback: cached.is_some_and(|c| c.used_gemini_fallback),
        pinned_default_id,
    });
    if fast_decision.decision == SharedLeaseFastPath::FastReuse {
        if !has_live_pids() {
            return Ok(SharedLookup {
                reusable: None,
                preserve_shared: false,
                accounts: None,
            });
        }
        return Ok(SharedLookup {
            reusable: Some((current.group, lease)),
            preserve_shared: false,
            accounts: None,
        });
    }
    if fast_decision.decision == SharedLeaseFastPath::InvalidLocal {
        return Ok(SharedLookup {
            reusable: None,
            preserve_shared: false,
            accounts: None,
        });
    }

    let (disposition, accounts) =
        lease.validate_or_invalidate(&lease_path, requested, pinned_default_id, cwd, env);
    match disposition {
        SharedLeaseDisposition::Reuse => {
            if !has_live_pids() {
                return Ok(SharedLookup {
                    reusable: None,
                    preserve_shared: false,
                    accounts,
                });
            }
            let effective_pool = requested.unwrap_or(AgyModelGroup::Gemini).requested_pool();
            let used_fallback = accounts.as_deref().is_some_and(|list| {
                requested.is_none()
                    && select_agy_candidate(list, None, pinned_default_id).used_gemini_fallback
            });
            let summary = accounts
                .as_deref()
                .and_then(|list| lease.summary(list))
                .cloned();
            lease.record_pool_state(effective_pool, summary.as_ref(), used_fallback);
            write_json(&lease_path, &lease)?;
            Ok(SharedLookup {
                reusable: Some((current.group, lease)),
                preserve_shared: false,
                accounts,
            })
        }
        SharedLeaseDisposition::SkipPreserveShared => Ok(SharedLookup {
            reusable: None,
            preserve_shared: true,
            accounts,
        }),
        SharedLeaseDisposition::Invalidate => {
            clear_shared_group(root, current.group);
            Ok(SharedLookup {
                reusable: None,
                preserve_shared: false,
                accounts,
            })
        }
    }
}

fn fetch_agy_accounts_fail_open(cwd: &Path, env: &BTreeMap<String, String>) -> Option<Vec<Value>> {
    list_cloud_accounts(false, cwd, env, REUSE_PROBE_TIMEOUT_MS, Some(0))
        .ok()
        .and_then(|listed| listed["accounts"].as_array().cloned())
}

fn lease_invalidator(root: PathBuf, session: PathBuf, initial_group: Uuid) -> LeaseInvalidator {
    Arc::new(move || {
        let _ = locked(&root, || {
            let group = read_json::<Membership>(&session.join("membership.json"))
                .map(|m| m.group)
                .unwrap_or(initial_group);
            clear_shared_group(&root, group);
            Lease::invalidate_file(&group_dir(&root, group).join("lease.json"))
        });
    })
}

type ActiveHeartbeatSlot = Arc<std::sync::Mutex<Option<HeartbeatHandle>>>;

struct ActiveHeartbeat {
    slot: ActiveHeartbeatSlot,
}

impl ActiveHeartbeat {
    fn new(initial: HeartbeatHandle) -> Self {
        Self {
            slot: Arc::new(std::sync::Mutex::new(Some(initial))),
        }
    }

    fn slot(&self) -> ActiveHeartbeatSlot {
        Arc::clone(&self.slot)
    }

    fn stop(&self) {
        if let Some(mut hb) = self.slot.lock().unwrap_or_else(|e| e.into_inner()).take() {
            hb.stop();
        }
    }
}

impl Drop for ActiveHeartbeat {
    fn drop(&mut self) {
        self.stop();
    }
}

fn replace_active_heartbeat(slot: &ActiveHeartbeatSlot, next: HeartbeatHandle) {
    let prev = slot.lock().unwrap_or_else(|e| e.into_inner()).replace(next);
    if let Some(mut old) = prev {
        old.stop();
    }
}

#[allow(clippy::too_many_arguments)]
fn lease_reacquirer(
    root: PathBuf,
    session: PathBuf,
    requested_pool: Option<String>,
    allow_paid_credits: Option<bool>,
    cwd: PathBuf,
    env: BTreeMap<String, String>,
    active_beat: ActiveHeartbeatSlot,
    dedupe: Arc<DedupeCache>,
) -> LeaseReacquirer {
    Arc::new(move || {
        let (swapped, release_old_lease_id) = locked(&root, || {
            let pid = std::process::id();
            let old_member = read_json::<Membership>(&session.join("membership.json"));
            let old_group = old_member.as_ref().map(|m| m.group);
            let old_lease =
                old_group.and_then(|g| read_json::<Lease>(&group_dir(&root, g).join("lease.json")));

            if let Some(group) = old_group {
                clear_shared_group(&root, group);
                let _ = Lease::invalidate_file(&group_dir(&root, group).join("lease.json"));
            }

            // If another concurrent window already established a fresh healthy shared lease, join it.
            let shared_path = root.join("shared.json");
            let mut joined_existing: Option<(Uuid, Lease)> = None;
            if let Some(shared) = read_json::<SharedGroup>(&shared_path) {
                if old_group != Some(shared.group) {
                    let dir = group_dir(&root, shared.group);
                    if let Some(lease) =
                        read_json::<Lease>(&dir.join("lease.json")).filter(|l| l.reusable())
                    {
                        if old_lease
                            .as_ref()
                            .is_none_or(|old| lease.route != old.route)
                            && !sweep_live_pids(&dir.join("pids"), false, &default_is_pid_alive)
                                .is_empty()
                        {
                            remember_secret(&lease.grant);
                            joined_existing = Some((shared.group, lease));
                        }
                    }
                }
            }

            let (new_group, new_lease, created) = if let Some((g, l)) = joined_existing {
                (g, l, false)
            } else {
                let new_group = Uuid::new_v4();
                let holder = format!("pdd-agy-{new_group}");
                let mut skip_ids = Vec::new();
                if let Some(acc_id) = old_lease
                    .as_ref()
                    .map(|l| l.account_id.as_str())
                    .filter(|s| !s.is_empty())
                {
                    skip_ids.push(acc_id.to_string());
                }
                let mut request = LeaseRequest::for_provider("agy");
                request.holder_id = &holder;
                request.auto_rotate = Some(true);
                request.preferred_label = None;
                request.skip_account_ids = &skip_ids;
                request.allow_cooling = false;
                request.allow_paid_credits = allow_paid_credits;
                request.requested_pool = requested_pool.clone();
                request.previous_lease_id = old_member
                    .as_ref()
                    .map(|m| m.lease_id.clone())
                    .or_else(|| old_lease.as_ref().map(|l| l.id.clone()))
                    .filter(|s| !s.trim().is_empty());
                request.update_state = false;
                let reply = match lease_cloud_account(&request, &cwd, &env) {
                    Ok(reply) => reply,
                    Err(_) => return Ok((None, None)),
                };
                let lease = match Lease::from_reply(&reply) {
                    Ok(lease) => lease,
                    Err(_) => {
                        if let Some(id) = reply
                            .pointer("/lease/lease_id")
                            .and_then(Value::as_str)
                            .filter(|id| valid_lease_id(id))
                        {
                            let _ = release_cloud_lease(id, &cwd, &env, 2500);
                        }
                        return Ok((None, None));
                    }
                };
                (new_group, lease, true)
            };

            let new_dir = group_dir(&root, new_group);
            if created {
                create_private_dir_atomic(&new_dir, false).map_err(io_error)?;
                write_json(&new_dir.join("lease.json"), &new_lease)?;
            }
            write_json(
                &new_dir.join("pids").join(pid.to_string()),
                &json!({ "pid": pid }),
            )?;
            let new_member = Membership {
                group: new_group,
                lease_id: new_lease.id.clone(),
                pid,
            };
            write_json(&session.join("membership.json"), &new_member)?;
            if created {
                write_json(&shared_path, &SharedGroup { group: new_group })?;
            }

            let mut release_old = None;
            if let Some(member) = old_member {
                let old_dir = group_dir(&root, member.group);
                let old_pids = old_dir.join("pids");
                unlink_quiet(&old_pids.join(member.pid.to_string()));
                if sweep_live_pids(&old_pids, false, &default_is_pid_alive).is_empty()
                    && fs::remove_dir_all(&old_dir).is_ok()
                {
                    release_old = Some(member.lease_id);
                }
            }

            Ok((
                Some((
                    new_member,
                    LeaseRoute {
                        lease_id: new_lease.id,
                        route: new_lease.route,
                        grant: new_lease.grant,
                    },
                )),
                release_old,
            ))
        })
        .unwrap_or((None, None));

        let new_route = if let Some((new_member, route)) = swapped {
            let next_hb = heartbeat(&root, &new_member, &cwd, &env, Arc::clone(&dedupe));
            replace_active_heartbeat(&active_beat, next_hb);
            Some(route)
        } else {
            None
        };

        if let Some(old_id) = release_old_lease_id {
            let _ = release_cloud_lease(&old_id, &cwd, &env, 2500);
        }
        new_route
    })
}

fn join(
    root: &Path,
    session: &Path,
    preferred: Option<&str>,
    requested: Option<AgyModelGroup>,
    allow_paid_credits: Option<bool>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(Membership, Lease, Vec<String>), CloudAccountsError> {
    let saved_state = read_cloud_accounts_state(env);
    let pinned_default_id = saved_state
        .active_for("agy")
        .and_then(|entry| entry.get("account_id"))
        .and_then(Value::as_str)
        .filter(|id| !id.is_empty())
        .map(String::from);

    locked(root, || {
        let shared_path = root.join("shared.json");
        let lookup = if preferred.is_none() {
            find_shared_lease(root, requested, pinned_default_id.as_deref(), cwd, env)?
        } else {
            SharedLookup {
                reusable: None,
                preserve_shared: false,
                accounts: None,
            }
        };
        let mut notices: Vec<String> = Vec::new();
        let (group, lease, created) = if let Some((group, lease)) = lookup.reusable {
            if requested.is_none() {
                if let Some(accounts) = lookup.accounts.as_deref() {
                    let plan = select_agy_candidate(accounts, None, pinned_default_id.as_deref());
                    if plan.used_gemini_fallback {
                        notices.push(lease.gemini_fallback_notice(lease.summary(accounts)));
                    }
                }
            }
            (group, lease, false)
        } else {
            let accounts = lookup
                .accounts
                .or_else(|| fetch_agy_accounts_fail_open(cwd, env));
            let group = Uuid::new_v4();
            let holder = format!("pdd-agy-{group}");
            let requested_pool = Some(
                requested
                    .unwrap_or(AgyModelGroup::Gemini)
                    .requested_pool()
                    .to_string(),
            );
            let (reply, used_gemini_fallback) = if let Some(preferred_label) = preferred {
                let mut request = LeaseRequest::pinned("agy", preferred_label);
                request.holder_id = &holder;
                request.allow_paid_credits = allow_paid_credits;
                request.requested_pool = requested_pool.clone();
                (lease_cloud_account(&request, cwd, env)?, false)
            } else {
                let plan = accounts.as_deref().map(|list| {
                    select_agy_candidate(list, requested, pinned_default_id.as_deref())
                });
                let mut request = LeaseRequest::for_provider("agy");
                request.holder_id = &holder;
                request.auto_rotate = Some(true);
                request.preferred_label = None;
                request.allow_cooling = false;
                request.allow_paid_credits = allow_paid_credits;
                request.requested_pool = requested_pool.clone();
                request.update_state = false;
                if let Some(ref p) = plan {
                    if p.preferred_account_id.is_some() {
                        request.current_account_id = Some(p.preferred_account_id.as_deref());
                    }
                    request.skip_account_ids = &p.skip_account_ids;
                }
                let mut reply = lease_cloud_account(&request, cwd, env)?;
                let mut used_fallback = plan.as_ref().is_some_and(|p| p.used_gemini_fallback);
                if reply["state"] != "leased" {
                    if let Some(ref p) = plan {
                        if let Some(ref fallback_skips) = p.fallback_skip_account_ids {
                            let mut fb_req = LeaseRequest::for_provider("agy");
                            fb_req.holder_id = &holder;
                            fb_req.auto_rotate = Some(true);
                            fb_req.current_account_id = Some(None);
                            fb_req.skip_account_ids = fallback_skips;
                            fb_req.allow_cooling = false;
                            fb_req.allow_paid_credits = allow_paid_credits;
                            fb_req.requested_pool = requested_pool.clone();
                            fb_req.update_state = false;
                            let fb_reply = lease_cloud_account(&fb_req, cwd, env)?;
                            if fb_reply["state"] == "leased" {
                                reply = fb_reply;
                                used_fallback = p.fallback_is_gemini_exhausted;
                            }
                        }
                    }
                }
                (reply, used_fallback)
            };
            let mut lease = match Lease::from_reply(&reply) {
                Ok(lease) => lease,
                Err(error) => {
                    if let Some(id) = reply
                        .pointer("/lease/lease_id")
                        .and_then(Value::as_str)
                        .filter(|id| valid_lease_id(id))
                    {
                        let _ = release_cloud_lease(id, cwd, env, 2500);
                    }
                    return Err(error);
                }
            };
            let summary = accounts
                .as_deref()
                .and_then(|list| lease.summary(list))
                .or_else(|| reply.get("account").filter(|a| a.is_object()))
                .cloned();
            if preferred.is_none() {
                let effective_pool = requested.unwrap_or(AgyModelGroup::Gemini).requested_pool();
                lease.record_pool_state(effective_pool, summary.as_ref(), used_gemini_fallback);
            }
            if let Some(fb) = extract_preferred_unavailable_fallback(&reply) {
                notices.push(format_preferred_unavailable_fallback_notice(
                    &fb,
                    Some(&lease.label),
                ));
            }
            if is_paid_credits_lease_reply(&reply) {
                notices.push(format_paid_credits_launch_notice(Some(&lease.label)));
            }
            if let Some(pinned_label) = preferred {
                let target_group = requested.unwrap_or(AgyModelGroup::Gemini);
                if let Some(warn) =
                    lease.pinned_depleted_warning(summary.as_ref(), pinned_label, target_group)
                {
                    notices.push(warn);
                }
            } else if used_gemini_fallback {
                notices.push(lease.gemini_fallback_notice(summary.as_ref()));
            }
            (group, lease, true)
        };

        let dir = group_dir(root, group);
        let pid = std::process::id();
        let membership = Membership {
            group,
            lease_id: lease.id.clone(),
            pid,
        };
        let staged = (|| {
            if created {
                create_private_dir_atomic(&dir, false).map_err(io_error)?;
            }
            write_json(&session.join("membership.json"), &membership)?;
            if created {
                write_json(&dir.join("lease.json"), &lease)?;
            }
            write_json(
                &dir.join("pids").join(pid.to_string()),
                &json!({ "pid": pid }),
            )?;
            if created && preferred.is_none() && !lookup.preserve_shared {
                write_json(&shared_path, &SharedGroup { group })?;
            }
            Ok(())
        })();
        if let Err(error) = staged {
            if created {
                let _ = fs::remove_dir_all(&dir);
                let _ = release_cloud_lease(&lease.id, cwd, env, 2500);
            } else {
                unlink_quiet(&dir.join("pids").join(pid.to_string()));
            }
            unlink_quiet(&session.join("membership.json"));
            return Err(error);
        }
        Ok((membership, lease, notices))
    })
}

fn remove_session_dir(session: &Path) -> Result<(), CloudAccountsError> {
    match fs::remove_dir_all(session) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(io_error(e)),
    }
}

fn clean(
    root: &Path,
    session: &Path,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(), CloudAccountsError> {
    let release_lease_id = if fs::symlink_metadata(root).is_ok() {
        locked(root, || {
            let member = read_json::<Membership>(&session.join("membership.json"));
            // Remove the private profile and CA under the lock so cleanup never races write-back.
            remove_session_dir(session)?;
            let Some(member) = member else {
                return Ok(None);
            };
            let dir = group_dir(root, member.group);
            let pids = dir.join("pids");
            unlink_quiet(&pids.join(member.pid.to_string()));
            if !sweep_live_pids(&pids, false, &default_is_pid_alive).is_empty() {
                return Ok(None);
            }
            clear_shared_group(root, member.group);
            // A different cleanup process might already have removed the group.
            match fs::remove_dir_all(&dir) {
                Ok(()) => Ok(Some(member.lease_id)),
                Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
                Err(e) => Err(io_error(e)),
            }
        })?
    } else {
        remove_session_dir(session)?;
        None
    };
    if let Some(lease_id) = release_lease_id {
        release_cloud_lease(&lease_id, cwd, env, 2500)?;
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn apply_agy_heartbeat_refresh(path: &Path, id: &str, beat: &Value) {
    let _ = apply_agy_heartbeat_refresh_detect_rotation(path, id, beat);
}

fn apply_agy_heartbeat_refresh_detect_rotation(path: &Path, id: &str, beat: &Value) -> bool {
    if let Some(mut lease) = read_json::<Lease>(path).filter(|lease| lease.id == id) {
        let rotated = lease.refresh(beat);
        let _ = write_json(path, &lease);
        return rotated;
    }
    false
}

fn agy_heartbeat_interval_ms(env: &BTreeMap<String, String>) -> u64 {
    let is_loopback_accounts = env
        .get("PDD_ACCOUNTS_URL")
        .and_then(|raw| reqwest::Url::parse(raw.trim()).ok())
        .and_then(|url| url.host_str().map(str::to_string))
        .is_some_and(|host| matches!(host.as_str(), "127.0.0.1" | "localhost" | "::1" | "[::1]"));
    if is_loopback_accounts {
        if let Some(ms) = env
            .get("PDD_AGY_HEARTBEAT_INTERVAL_MS")
            .and_then(|v| v.trim().parse::<u64>().ok())
            .filter(|&ms| ms >= 25)
        {
            return ms;
        }
    }
    DEFAULT_HEARTBEAT_INTERVAL_MS
}

fn heartbeat(
    root: &Path,
    member: &Membership,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    dedupe: Arc<DedupeCache>,
) -> HeartbeatHandle {
    let group = member.group;
    let lease_path = group_dir(root, group).join("lease.json");
    let refresh_path = lease_path.clone();
    let invalid_path = lease_path.clone();
    let invalid_root = root.to_path_buf();
    let refresh_dedupe = Arc::clone(&dedupe);
    let invalid_dedupe = dedupe;
    HeartbeatHandle::start(
        HeartbeatConfig {
            initial_lease_id: member.lease_id.clone(),
            lease_path,
            runtime_dir: root.to_path_buf(),
            shared: true,
            lock_name: ".lock".into(),
            lock_label: LOCK_LABEL.into(),
            timeout_code: "runtime_lock_timeout".into(),
            interval_ms: agy_heartbeat_interval_ms(env),
            min_spacing_ratio: 0.6,
            jitter_cap_ms: 30_000,
            jitter_ratio: 0.15,
            heartbeat_timeout_ms: 5000,
            cwd: cwd.into(),
            env: env.clone(),
        },
        move |id, beat| {
            if apply_agy_heartbeat_refresh_detect_rotation(&refresh_path, id, beat) {
                refresh_dedupe.purge(PurgeReason::LeaseRotated);
            }
        },
        move |id| {
            if read_json::<Lease>(&invalid_path).is_some_and(|lease| lease.id == id) {
                invalid_dedupe.purge(PurgeReason::LeaseInvalidated);
                unlink_quiet(&invalid_path);
                clear_shared_group(&invalid_root, group);
            }
        },
    )
}

struct CleanupProcess<'a> {
    child: Child,
    root: &'a Path,
    session: &'a Path,
    cwd: &'a Path,
    env: &'a BTreeMap<String, String>,
}

impl<'a> CleanupProcess<'a> {
    fn start(
        session_id: &str,
        root: &'a Path,
        session: &'a Path,
        cwd: &'a Path,
        env: &'a BTreeMap<String, String>,
        invocation: WrapperInvocation,
    ) -> io::Result<Self> {
        let mut command = Command::new(std::env::current_exe()?);
        if invocation == WrapperInvocation::Subcommand {
            command.arg("agy");
        }
        command
            .args([CLEANUP_FLAG, session_id])
            .current_dir(cwd)
            .env_clear()
            .envs(env)
            .env("PDD_AGY_CLEANUP_PROCESS", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        Ok(Self {
            child: command.spawn()?,
            root,
            session,
            cwd,
            env,
        })
    }
}

impl Drop for CleanupProcess<'_> {
    fn drop(&mut self) {
        let already_exited = matches!(self.child.try_wait(), Ok(Some(_)));
        drop(self.child.stdin.take());
        if already_exited || !self.child.wait().is_ok_and(|status| status.success()) {
            let _ = clean(self.root, self.session, self.cwd, self.env);
        }
    }
}

#[cfg(unix)]
struct LauncherWatch {
    cancel: Option<std::sync::mpsc::Sender<()>>,
    thread: Option<std::thread::JoinHandle<()>>,
}

#[cfg(unix)]
impl LauncherWatch {
    fn start(env: &BTreeMap<String, String>) -> io::Result<Option<Self>> {
        let Some(pid) = env
            .get("PDD_AGY_LAUNCHER_PID")
            .and_then(|value| value.parse::<libc::pid_t>().ok())
        else {
            return Ok(None);
        };
        if unsafe { libc::getppid() } != pid {
            return Err(io::Error::other("The pdd-agy launcher already exited."));
        }
        let (cancel, wake) = std::sync::mpsc::channel();
        let thread = std::thread::Builder::new()
            .name("pdd-agy-launcher-watch".into())
            .spawn(move || {
                while wake.recv_timeout(std::time::Duration::from_millis(100))
                    == Err(std::sync::mpsc::RecvTimeoutError::Timeout)
                {
                    if unsafe { libc::getppid() } != pid {
                        unsafe { libc::kill(libc::getpid(), libc::SIGTERM) };
                        break;
                    }
                }
            })?;
        Ok(Some(Self {
            cancel: Some(cancel),
            thread: Some(thread),
        }))
    }
}

#[cfg(unix)]
impl Drop for LauncherWatch {
    fn drop(&mut self) {
        drop(self.cancel.take());
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

fn extract_pid_from_json_file(path: &Path, expected_uid: Option<u32>) -> Option<u32> {
    let obj = read_safe_json_regular_file(path, expected_uid)?;
    let pid = obj.get("pid").and_then(Value::as_u64)?;
    (pid > 0 && pid <= u64::from(u32::MAX)).then_some(pid as u32)
}

fn sweep_orphaned_session_dir(
    dir: &Path,
    current_session_name: Option<&str>,
    expected_uid: Option<u32>,
    is_pid_alive: &dyn Fn(u32) -> bool,
) {
    sweep_orphaned_session_dir_at(
        dir,
        current_session_name,
        expected_uid,
        is_pid_alive,
        std::time::SystemTime::now(),
        ORPHAN_METADATA_LESS_GRACE_MS,
    );
}

fn sweep_orphaned_session_dir_at(
    dir: &Path,
    current_session_name: Option<&str>,
    expected_uid: Option<u32>,
    is_pid_alive: &dyn Fn(u32) -> bool,
    now: std::time::SystemTime,
    grace_window_ms: u64,
) {
    if !is_safe_readable_dir(dir, expected_uid) {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let valid_name = is_valid_session_name(&name);
        let is_current = current_session_name == Some(name.as_str());
        if !valid_name || is_current {
            continue;
        }
        let path = dir.join(&name);
        let safe_dir = is_safe_readable_dir(&path, expected_uid);
        if !safe_dir {
            continue;
        }
        let mut pids = Vec::with_capacity(2);
        if let Some(pid) =
            extract_pid_from_json_file(&path.join(AGY_SESSION_METADATA_FILE), expected_uid)
        {
            pids.push(pid);
        }
        if let Some(pid) = extract_pid_from_json_file(&path.join("membership.json"), expected_uid) {
            pids.push(pid);
        }
        let any_alive = pids.iter().any(|&pid| is_pid_alive(pid));
        let dir_age_ms = if pids.is_empty() {
            fs::symlink_metadata(&path)
                .ok()
                .and_then(|meta| meta.modified().ok())
                .and_then(|mtime| now.duration_since(mtime).ok())
                .map(|dur| dur.as_millis().min(u128::from(u64::MAX)) as u64)
        } else {
            None
        };
        if should_sweep_session_dir(
            valid_name,
            is_current,
            safe_dir,
            pids.len(),
            any_alive,
            dir_age_ms,
            grace_window_ms,
        )
        .sweep
        {
            let _ = fs::remove_dir_all(&path);
        }
    }
}

/// Caller must hold the runtime lock on `root`.
fn sweep_orphaned_runtime_dirs(
    root: &Path,
    sessions_dir: Option<&Path>,
    current_session_name: Option<&str>,
    is_pid_alive: &dyn Fn(u32) -> bool,
) {
    let expected_uid = Some(current_uid());
    if let Some(sessions_dir) = sessions_dir {
        sweep_orphaned_session_dir(
            sessions_dir,
            current_session_name,
            expected_uid,
            is_pid_alive,
        );
    }
    if !is_safe_readable_dir(root, expected_uid) {
        return;
    }
    sweep_orphaned_session_dir(root, current_session_name, expected_uid, is_pid_alive);
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let path = root.join(&name);
        if let Some(suffix) = name.strip_prefix("lease-") {
            let Ok(group) = Uuid::parse_str(suffix) else {
                continue;
            };
            if !is_safe_readable_dir(&path, expected_uid) {
                continue;
            }
            let pids_dir = path.join("pids");
            match fs::symlink_metadata(&pids_dir) {
                Ok(meta) => {
                    if meta.file_type().is_symlink()
                        || !meta.file_type().is_dir()
                        || expected_uid.is_some_and(|u| metadata_uid(&meta) != u)
                    {
                        continue;
                    }
                    if !sweep_live_pids(&pids_dir, false, is_pid_alive).is_empty() {
                        continue;
                    }
                }
                Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                Err(_) => continue,
            }
            clear_shared_group(root, group);
            let _ = fs::remove_dir_all(&path);
        }
    }
}

fn conversation_id(args: &[String]) -> Option<&str> {
    let mut iter = args.iter().take_while(|arg| arg.as_str() != "--");
    while let Some(arg) = iter.next() {
        if matches!(arg.as_str(), "--conversation" | "--resume" | "-r") {
            if let Some(next) = iter.next() {
                if !next.is_empty() {
                    return Some(next.as_str());
                }
            }
            continue;
        }
        if let Some((name, id)) = arg.split_once('=') {
            if matches!(name, "--conversation" | "--resume" | "-r") && !id.is_empty() {
                return Some(id);
            }
        }
    }
    None
}

fn allocate_short_session_dir(
    sessions_dir: &Path,
    canonical_personal: &Path,
) -> Result<(String, PathBuf), CloudAccountsError> {
    for _ in 0..16 {
        let hex = Uuid::new_v4().simple().to_string();
        let name = format!("s-{}", &hex[..8]);
        let path = sessions_dir.join(&name);
        match create_private_dir_atomic(&path, false) {
            Ok(()) => {
                let meta = AgySessionMetadata::new(canonical_personal, std::process::id());
                if let Err(error) = write_json(&path.join(AGY_SESSION_METADATA_FILE), &meta) {
                    let _ = fs::remove_dir_all(&path);
                    return Err(error);
                }
                return Ok((name, path));
            }
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(err) => return Err(io_error(err)),
        }
    }
    Err(io_error(
        "Could not allocate a unique Antigravity session directory.",
    ))
}

fn run_session(
    parsed: super::session::ParsedLeadingArgs,
    rest_args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stderr: &mut impl Write,
    signals: &WrapperSignalGuard,
    invocation: WrapperInvocation,
) -> Result<i32, CloudAccountsError> {
    #[cfg(unix)]
    let _launcher = LauncherWatch::start(env).map_err(io_error)?;
    let direct_upstream = parse_direct_upstream_override(env)?;
    let upstream_proxy = UpstreamProxyConfig::from_env(env);
    let root = root(env);
    let sessions_dir = sessions_root(env);
    assert_safe_runtime_dir(&root, true, None, LOCK_LABEL)?;
    assert_safe_runtime_dir(&sessions_dir, true, None, LOCK_LABEL)?;
    let personal = resolve_home_dir_opt(env)
        .ok_or_else(|| io_error("Cannot locate your Antigravity home."))?;
    let personal_path = cwd.join(personal);
    create_private_dir_atomic(&personal_path, true).map_err(io_error)?;
    let canonical_personal = fs::canonicalize(&personal_path).map_err(io_error)?;

    let (session_name, session) = locked(&root, || {
        sweep_orphaned_runtime_dirs(&root, Some(&sessions_dir), None, &default_is_pid_alive);
        allocate_short_session_dir(&sessions_dir, &canonical_personal)
    })?;
    let cleanup = CleanupProcess::start(&session_name, &root, &session, cwd, env, invocation)
        .map_err(|error| {
            let _ = fs::remove_dir_all(&session);
            io_error(error)
        })?;

    let home = session.join("h");
    let profile = Profile::stage(&canonical_personal, &home).map_err(io_error)?;
    let requested_group = parse_requested_model_group(rest_args)
        .or_else(|| read_settings_default_model_group(&canonical_personal));
    let pinned_label = super::session::resolve_launch_pin("agy", parsed.preferred_account(), env);
    let auto_fail_open = env.get("PDD_AGY_AUTO_FAIL_OPEN").map(String::as_str) == Some("1")
        && pinned_label.is_none();
    let command = env
        .get("PDD_AGY_BIN")
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or("agy");
    let (member, lease, notices) = match join(
        &root,
        &session,
        pinned_label.as_deref(),
        requested_group,
        parsed.allow_paid_credits(),
        cwd,
        env,
    ) {
        Ok(leased) => leased,
        Err(err) => {
            if let Some(signal) = signals.received_signal_name() {
                return Ok(signal_to_exit_code(signal));
            }
            if auto_fail_open && is_auto_fail_open_lease_error(&err) {
                drop(cleanup);
                let passthrough_env = strip_pdd_env(env);
                let result = spawn_session_binary(command, rest_args, cwd, &passthrough_env);
                if let Some(error) = result.spawn_error() {
                    return Err(io_error(error).with_exit_code(result.exit_code()));
                }
                let received_signal = signals.received_signal_name();
                return Ok(received_signal.map_or(result.exit_code(), signal_to_exit_code));
            }
            return Err(err);
        }
    };
    for message in notices {
        let _ = writeln!(stderr, "{}", redact_secrets(&message, &[]));
    }
    if let Some(signal) = signals.received_signal_name() {
        return Ok(signal_to_exit_code(signal));
    }
    let email = lease.placeholder_email();
    write_json(
        &home.join(TOKEN_PATH),
        &json!({
            "auth_method": "consumer",
            "id_token_email": email,
            "token": {
                "access_token": PLACEHOLDER, "refresh_token": "", "token_type": "Bearer",
                "expiry": "2099-01-01T00:00:00Z",
            }
        }),
    )?;

    let invalidate = pinned_label
        .is_none()
        .then(|| lease_invalidator(root.clone(), session.clone(), member.group));
    let requested_pool = Some(
        requested_group
            .unwrap_or(AgyModelGroup::Gemini)
            .requested_pool()
            .to_string(),
    );
    // Declared before `proxy` so on any early return `proxy` drops (stopping reacquire)
    // before `active_beat` stops the active HeartbeatHandle.
    let dedupe = Arc::new(DedupeCache::new());
    let active_beat =
        ActiveHeartbeat::new(heartbeat(&root, &member, cwd, env, Arc::clone(&dedupe)));
    let reacquire = pinned_label.is_none().then(|| {
        lease_reacquirer(
            root.clone(),
            session.clone(),
            requested_pool,
            parsed.allow_paid_credits(),
            cwd.to_path_buf(),
            env.clone(),
            active_beat.slot(),
            Arc::clone(&dedupe),
        )
    });
    let proxy = lease.start_proxy(
        &session,
        invalidate,
        reacquire,
        direct_upstream,
        upstream_proxy,
        dedupe,
    )?;
    let mut child_env = profile.child_env(env);
    proxy.configure_child(&mut child_env);
    if let Some(signal) = signals.received_signal_name() {
        return Ok(signal_to_exit_code(signal));
    }
    let previous = profile
        .resume_index()
        .map_err(io_error)?
        .unwrap_or_default();
    let initial_resume_fp = profile.resume_index_fingerprint().map_err(io_error)?;
    if let Some(id) = conversation_id(rest_args) {
        super::herdr_socket::report_resume(env, "agy", id);
    }
    let (result, resume_result) = std::thread::scope(|scope| {
        let (stop, wake) = mpsc::channel();
        let profile = &profile;
        let root = &root;
        let resume = scope.spawn(move || {
            let mut previous = previous;
            let mut last_fingerprint = initial_resume_fp;
            loop {
                let done = !matches!(
                    wake.recv_timeout(Duration::from_millis(100)),
                    Err(mpsc::RecvTimeoutError::Timeout)
                );
                if let Some(latest) = profile
                    .resume_index_if_changed(&mut last_fingerprint, done)
                    .map_err(io_error)?
                {
                    if latest != previous {
                        if let Some(workspace) = cwd.to_str() {
                            if let Some(id) = latest
                                .get(workspace)
                                .filter(|id| previous.get(workspace) != Some(id))
                            {
                                super::herdr_socket::report_resume(env, "agy", id);
                            }
                        }
                        locked(root, || {
                            profile
                                .merge_resume_index(&previous, &latest)
                                .map_err(io_error)
                        })?;
                        previous = latest;
                    }
                }
                if done {
                    return Ok(());
                }
            }
        });
        let result = spawn_session_binary(command, rest_args, cwd, &child_env);
        let _ = stop.send(());
        (
            result,
            resume.join().unwrap_or_else(|_| {
                Err(io_error(
                    "Antigravity resume index worker stopped unexpectedly.",
                ))
            }),
        )
    });
    drop(proxy);
    active_beat.stop();
    if let Some(error) = result.spawn_error() {
        return Err(io_error(error).with_exit_code(result.exit_code()));
    }
    // Always complete write-back under the runtime lock before releasing the cleanup process.
    locked(&root, || profile.write_back().map_err(io_error))?;
    resume_result?;
    drop(cleanup);
    let received_signal = signals.received_signal_name();
    let exit_code = received_signal.map_or(result.exit_code(), signal_to_exit_code);
    write_misplaced_wrapper_flag_hint(
        stderr,
        "agy",
        parsed.misplaced_wrapper_flag(),
        exit_code,
        result.spawn_error(),
        received_signal,
    );
    Ok(exit_code)
}

pub fn run_pdd_agy_cli(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> i32 {
    run_agy(
        argv,
        cwd,
        env,
        stdout,
        stderr,
        WrapperInvocation::Standalone,
    )
}

pub fn run_pdd_agy_subcommand(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> i32 {
    run_agy(
        argv,
        cwd,
        env,
        stdout,
        stderr,
        WrapperInvocation::Subcommand,
    )
}

fn run_agy(
    argv: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
    invocation: WrapperInvocation,
) -> i32 {
    if let [flag, id] = argv {
        if flag == CLEANUP_FLAG
            && env
                .get("PDD_AGY_CLEANUP_PROCESS")
                .is_some_and(|value| value == "1")
        {
            let root = root(env);
            let session = if is_short_session_name(id) {
                sessions_root(env).join(id)
            } else if Uuid::parse_str(id).is_ok() {
                root.join(format!("session-{id}"))
            } else {
                return 2;
            };
            let _ = io::stdin().read_to_end(&mut Vec::new());
            return i32::from(clean(&root, &session, cwd, env).is_err());
        }
    }
    let result = parse_wrapper_leading_args(
        argv,
        |_| false,
        "Missing label after --account.",
        "Missing label in --account=.",
        "missing_account_label",
        2,
        invocation,
    )
    .and_then(|parsed| {
        if parsed.show_pdd_help() {
            let _ = stdout.write_all(HELP.as_bytes());
            return Ok(0);
        }
        let rest_args: Vec<String> = if invocation == WrapperInvocation::Standalone
            && parsed.rest_args().first().is_some_and(|arg| arg == "--")
        {
            parsed.rest_args()[1..].to_vec()
        } else {
            parsed.rest_args().to_vec()
        };
        match rest_args.first().map(String::as_str) {
            Some("update") => {
                let _ = writeln!(
                    stdout,
                    "pdd agy disables Antigravity auto-update inside managed sessions.
To update the stock Antigravity CLI directly, run: agy update"
                );
                return Ok(0);
            }
            Some("login") => {
                let _ = writeln!(
                    stdout,
                    "pdd agy uses your PDD Cloud account pool and leaves personal Antigravity credentials untouched.
Enroll an Antigravity account with: pdd accounts add --provider agy
(Or import an existing local login with: pdd accounts import --provider agy)"
                );
                return Ok(0);
            }
            Some("logout") => {
                let cleared = logout_shared_agy_lease(cwd, env)?;
                if cleared {
                    let _ = writeln!(
                        stdout,
                        "Cleared the PDD shared Antigravity lease. Your personal Antigravity login was left untouched."
                    );
                } else {
                    let _ = writeln!(
                        stdout,
                        "No active PDD shared Antigravity lease was cached. Your personal Antigravity login was left untouched."
                    );
                }
                return Ok(0);
            }
            _ => {}
        }
        let has_wrapper_session_flag =
            parsed.preferred_account().is_some() || parsed.allow_paid_credits().is_some();
        if classify_agy_offline_passthrough(&rest_args, has_wrapper_session_flag)
            .offline_passthrough
        {
            let command = env
                .get("PDD_AGY_BIN")
                .map(String::as_str)
                .filter(|s| !s.is_empty())
                .unwrap_or("agy");
            let signals = WrapperSignalGuard::install();
            let passthrough_env = strip_pdd_env(env);
            let result = spawn_session_binary(command, &rest_args, cwd, &passthrough_env);
            if let Some(error) = result.spawn_error() {
                return Err(io_error(error).with_exit_code(result.exit_code()));
            }
            let received_signal = signals.received_signal_name();
            return Ok(received_signal.map_or(result.exit_code(), signal_to_exit_code));
        }
        run_session(
            parsed,
            &rest_args,
            cwd,
            env,
            stderr,
            &WrapperSignalGuard::install(),
            invocation,
        )
    });
    match result {
        Ok(code) => code,
        Err(error) => {
            let _ = writeln!(stderr, "pdd-agy: {}", redact_secrets(error.message(), &[]));
            error.exit_code()
        }
    }
}

#[cfg(all(test, unix))]
mod startup_gc_tests {
    use super::*;
    use std::os::unix::fs::symlink;
    use tempfile::tempdir;

    #[test]
    fn sweeps_dead_sessions_and_leases_while_preserving_live_current_and_symlinks() {
        let tmp = tempdir().unwrap();
        let runtime = tmp.path().join("agy-runtime");
        create_private_dir_atomic(&runtime, true).unwrap();

        let live_pid = 42_001u32;
        let dead_pid = 42_002u32;

        // 1. Dead session with session.json
        let dead_session_meta = runtime.join(format!("session-{}", Uuid::new_v4()));
        create_private_dir_atomic(&dead_session_meta, false).unwrap();
        write_json(
            &dead_session_meta.join(AGY_SESSION_METADATA_FILE),
            &AgySessionMetadata::new(tmp.path(), dead_pid),
        )
        .unwrap();

        // 2. Dead legacy session with membership.json only
        let dead_session_legacy = runtime.join(format!("session-{}", Uuid::new_v4()));
        create_private_dir_atomic(&dead_session_legacy, false).unwrap();
        write_json(
            &dead_session_legacy.join("membership.json"),
            &Membership {
                group: Uuid::new_v4(),
                lease_id: "lse_dead".into(),
                pid: dead_pid,
            },
        )
        .unwrap();

        // 3. Live session
        let live_session = runtime.join(format!("session-{}", Uuid::new_v4()));
        create_private_dir_atomic(&live_session, false).unwrap();
        write_json(
            &live_session.join(AGY_SESSION_METADATA_FILE),
            &AgySessionMetadata::new(tmp.path(), live_pid),
        )
        .unwrap();

        // 4. Currently starting session (must never be touched even if pid check returns false)
        let current_name = format!("session-{}", Uuid::new_v4());
        let current_session = runtime.join(&current_name);
        create_private_dir_atomic(&current_session, false).unwrap();
        write_json(
            &current_session.join(AGY_SESSION_METADATA_FILE),
            &AgySessionMetadata::new(tmp.path(), dead_pid),
        )
        .unwrap();

        // 5. Symlink session pointing outside agy-runtime
        let outside = tmp.path().join("outside-sentinel");
        fs::create_dir_all(&outside).unwrap();
        fs::write(outside.join("keep.txt"), b"keep").unwrap();
        let sym_session = runtime.join(format!("session-{}", Uuid::new_v4()));
        symlink(&outside, &sym_session).unwrap();

        // 6. Dead lease pointed to by shared.json
        let dead_group = Uuid::new_v4();
        let dead_lease = group_dir(&runtime, dead_group);
        create_private_dir_atomic(&dead_lease.join("pids"), true).unwrap();
        write_json(
            &dead_lease.join("pids").join(dead_pid.to_string()),
            &json!({ "pid": dead_pid }),
        )
        .unwrap();
        write_json(
            &runtime.join("shared.json"),
            &SharedGroup { group: dead_group },
        )
        .unwrap();

        // 7. Dead lease without pids directory
        let empty_dead_lease = group_dir(&runtime, Uuid::new_v4());
        create_private_dir_atomic(&empty_dead_lease, false).unwrap();

        // 8. Live lease
        let live_group = Uuid::new_v4();
        let live_lease = group_dir(&runtime, live_group);
        create_private_dir_atomic(&live_lease.join("pids"), true).unwrap();
        write_json(
            &live_lease.join("pids").join(live_pid.to_string()),
            &json!({ "pid": live_pid }),
        )
        .unwrap();

        // 9. Lease with symlinked pids dir (must fail closed and stay untouched)
        let sym_pids_lease = group_dir(&runtime, Uuid::new_v4());
        create_private_dir_atomic(&sym_pids_lease, false).unwrap();
        symlink(&outside, sym_pids_lease.join("pids")).unwrap();

        let sessions_dir = tmp.path().join("agy-rt");
        create_private_dir_atomic(&sessions_dir, true).unwrap();
        let dead_short = sessions_dir.join("s-dead0001");
        create_private_dir_atomic(&dead_short, false).unwrap();
        write_json(
            &dead_short.join(AGY_SESSION_METADATA_FILE),
            &AgySessionMetadata::new(tmp.path(), dead_pid),
        )
        .unwrap();
        let live_short = sessions_dir.join("s-11ee0002");
        create_private_dir_atomic(&live_short, false).unwrap();
        write_json(
            &live_short.join(AGY_SESSION_METADATA_FILE),
            &AgySessionMetadata::new(tmp.path(), live_pid),
        )
        .unwrap();

        sweep_orphaned_runtime_dirs(&runtime, Some(&sessions_dir), Some(&current_name), &|pid| {
            pid == live_pid
        });
        assert!(!dead_short.exists());
        assert!(live_short.exists());

        assert!(!dead_session_meta.exists());
        assert!(!dead_session_legacy.exists());
        assert!(live_session.exists());
        assert!(current_session.exists());
        assert!(fs::symlink_metadata(&sym_session).is_ok());
        assert!(outside.join("keep.txt").exists());
        assert!(!dead_lease.exists());
        assert!(!empty_dead_lease.exists());
        assert!(!runtime.join("shared.json").exists());
        assert!(live_lease.exists());
        assert!(sym_pids_lease.exists());
    }

    #[test]
    fn sweeps_stale_metadata_less_orphan_past_grace_window_while_keeping_recent_ones() {
        let tmp = tempdir().unwrap();
        let runtime = tmp.path().join("agy-runtime");
        let sessions = tmp.path().join("agy-rt");
        create_private_dir_atomic(&runtime, true).unwrap();
        create_private_dir_atomic(&sessions, true).unwrap();

        let orphan_legacy = runtime.join(format!("session-{}", Uuid::new_v4()));
        let orphan_short = sessions.join("s-dead9999");
        let recent_short = sessions.join("s-new00001");
        create_private_dir_atomic(&orphan_legacy, false).unwrap();
        create_private_dir_atomic(&orphan_short, false).unwrap();
        create_private_dir_atomic(&recent_short, false).unwrap();

        let now = std::time::SystemTime::now();
        // With `now` only 30s in the future, none of the brand-new metadata-less dirs should be swept.
        let near_future = now + Duration::from_secs(30);
        sweep_orphaned_session_dir_at(
            &runtime,
            None,
            Some(current_uid()),
            &|_| false,
            near_future,
            ORPHAN_METADATA_LESS_GRACE_MS,
        );
        sweep_orphaned_session_dir_at(
            &sessions,
            None,
            Some(current_uid()),
            &|_| false,
            near_future,
            ORPHAN_METADATA_LESS_GRACE_MS,
        );
        assert!(orphan_legacy.exists());
        assert!(orphan_short.exists());
        assert!(recent_short.exists());

        // With `now` 11 minutes ahead, metadata-less orphans past the 10-minute grace window sweep cleanly
        // while current_session_name is still preserved!
        let far_future = now + Duration::from_secs(660);
        sweep_orphaned_session_dir_at(
            &runtime,
            None,
            Some(current_uid()),
            &|_| false,
            far_future,
            ORPHAN_METADATA_LESS_GRACE_MS,
        );
        sweep_orphaned_session_dir_at(
            &sessions,
            Some("s-new00001"),
            Some(current_uid()),
            &|_| false,
            far_future,
            ORPHAN_METADATA_LESS_GRACE_MS,
        );
        assert!(!orphan_legacy.exists());
        assert!(!orphan_short.exists());
        assert!(recent_short.exists());
    }

    #[test]
    fn launch_policy_offline_fast_path_orphan_and_resume_flag_invariants() {
        let args = |items: &[&str]| items.iter().map(|s| s.to_string()).collect::<Vec<_>>();

        // Criterion 1: offline passthrough allowlist & guards
        for tok in OFFLINE_PASSTHROUGH_TOKENS {
            let argv = args(&[tok]);
            let res = classify_agy_offline_passthrough(&argv, false);
            assert!(res.offline_passthrough, "{tok} must passthrough offline");
            assert_eq!(res.matched_token, Some(tok));
            assert_eq!(res.reason, None);
        }
        assert!(
            classify_agy_offline_passthrough(&args(&["mcp", "list"]), false).offline_passthrough
        );
        assert!(
            classify_agy_offline_passthrough(&args(&["conversations", "list"]), false)
                .offline_passthrough
        );
        assert_eq!(
            classify_agy_offline_passthrough(
                &args(&["--help", "--model", "gemini-2.5-pro"]),
                false
            )
            .reason,
            Some("inference_flag_present")
        );
        assert_eq!(
            classify_agy_offline_passthrough(&args(&["-p", "hello"]), false).reason,
            Some("inference_flag_present")
        );
        assert_eq!(
            classify_agy_offline_passthrough(&args(&["--version"]), true).reason,
            Some("wrapper_session_flag")
        );
        assert_eq!(
            classify_agy_offline_passthrough(&args(&[]), false).reason,
            Some("empty_args")
        );
        assert_eq!(
            classify_agy_offline_passthrough(&args(&["usage"]), false).reason,
            Some("not_offline_command")
        );

        // Criterion 3: warm shared lease fast-path reuse vs Cloud probe fallback
        let warm_base = SharedLeaseFastPathInput {
            invalidated: false,
            account_id: Some("acc_a"),
            has_live_pids: true,
            remaining_ms: 1_800_000,
            min_remaining_ms: 60_000,
            heartbeat_age_ms: Some(12_000),
            warm_window_ms: 60_000,
            requested_pool: None,
            cached_pool: Some("gemini"),
            cached_gemini_depleted: Some(false),
            cached_claude_gpt_depleted: Some(false),
            cached_used_gemini_fallback: false,
            pinned_default_id: None,
        };
        assert_eq!(
            decide_shared_lease_fast_path(warm_base),
            SharedLeaseFastPathDecision {
                decision: SharedLeaseFastPath::FastReuse,
                reason: "warm_local_match",
            }
        );
        assert_eq!(
            decide_shared_lease_fast_path(SharedLeaseFastPathInput {
                heartbeat_age_ms: Some(75_000),
                ..warm_base
            })
            .reason,
            "heartbeat_stale"
        );
        assert_eq!(
            decide_shared_lease_fast_path(SharedLeaseFastPathInput {
                requested_pool: Some("claude_gpt"),
                ..warm_base
            })
            .reason,
            "pool_mismatch"
        );
        assert_eq!(
            decide_shared_lease_fast_path(SharedLeaseFastPathInput {
                pinned_default_id: Some("acc_b"),
                ..warm_base
            })
            .reason,
            "pinned_default_mismatch"
        );
        assert_eq!(
            decide_shared_lease_fast_path(SharedLeaseFastPathInput {
                account_id: Some(""),
                ..warm_base
            })
            .reason,
            "missing_account_id"
        );
        assert_eq!(
            decide_shared_lease_fast_path(SharedLeaseFastPathInput {
                invalidated: true,
                ..warm_base
            }),
            SharedLeaseFastPathDecision {
                decision: SharedLeaseFastPath::InvalidLocal,
                reason: "not_reusable_locally",
            }
        );

        // Criterion 4: orphan sweep decision grid
        assert_eq!(
            should_sweep_session_dir(true, false, true, 0, false, Some(600_000), 600_000),
            SessionSweepDecision {
                sweep: true,
                reason: "stale_metadata_less_orphan",
            }
        );
        assert_eq!(
            should_sweep_session_dir(true, false, true, 0, false, Some(30_000), 600_000),
            SessionSweepDecision {
                sweep: false,
                reason: "within_grace_window",
            }
        );
        assert_eq!(
            should_sweep_session_dir(true, false, false, 0, false, Some(9_999_999), 600_000),
            SessionSweepDecision {
                sweep: false,
                reason: "unsafe_dir",
            }
        );
        assert_eq!(
            should_sweep_session_dir(true, false, true, 1, false, Some(100), 600_000),
            SessionSweepDecision {
                sweep: true,
                reason: "dead_recorded_pids",
            }
        );

        // Criterion 5: -r / --resume / --conversation extraction
        assert_eq!(
            conversation_id(&args(&["-r", "conv-7", "hi"])),
            Some("conv-7")
        );
        assert_eq!(conversation_id(&args(&["-r=conv-7b"])), Some("conv-7b"));
        assert_eq!(conversation_id(&args(&["--resume=conv-8"])), Some("conv-8"));
        assert_eq!(
            conversation_id(&args(&["--resume", "conv-8b"])),
            Some("conv-8b")
        );
        assert_eq!(
            conversation_id(&args(&["--conversation", "conv-9"])),
            Some("conv-9")
        );
        assert_eq!(conversation_id(&args(&["--", "-r", "ignored"])), None);
        assert_eq!(conversation_id(&args(&["--", "--resume=ignored"])), None);
        assert_eq!(conversation_id(&args(&["-r"])), None);
        assert_eq!(conversation_id(&args(&["--resume="])), None);
    }

    #[test]
    fn formal_property_grid_fast_path_and_orphan_sweep_never_violate_safety_invariants() {
        // Exhaustive small-domain grid verifying Rules to check from agy-launch-parity.md.
        for invalidated in [false, true] {
            for has_live_pids in [false, true] {
                for account_id in [None, Some(""), Some("acc_a")] {
                    for hb_age in [None, Some(-1), Some(0), Some(60_000), Some(60_001)] {
                        for req_pool in [None, Some("gemini"), Some("claude_gpt")] {
                            for cached_pool in [None, Some("gemini"), Some("claude_gpt")] {
                                for gem_dep in [None, Some(false), Some(true)] {
                                    for cg_dep in [None, Some(false), Some(true)] {
                                        let res = decide_shared_lease_fast_path(
                                            SharedLeaseFastPathInput {
                                                invalidated,
                                                account_id,
                                                has_live_pids,
                                                remaining_ms: 120_000,
                                                min_remaining_ms: 60_000,
                                                heartbeat_age_ms: hb_age,
                                                warm_window_ms: 60_000,
                                                requested_pool: req_pool,
                                                cached_pool,
                                                cached_gemini_depleted: gem_dep,
                                                cached_claude_gpt_depleted: cg_dep,
                                                cached_used_gemini_fallback: false,
                                                pinned_default_id: None,
                                            },
                                        );
                                        if invalidated || !has_live_pids {
                                            assert_eq!(
                                                res.decision,
                                                SharedLeaseFastPath::InvalidLocal
                                            );
                                        }
                                        if res.decision == SharedLeaseFastPath::FastReuse {
                                            assert!(!invalidated && has_live_pids);
                                            assert!(account_id.is_some_and(|s| !s.is_empty()));
                                            assert!(
                                                hb_age.is_some_and(|a| (0..=60_000).contains(&a))
                                            );
                                            assert!(cached_pool.is_some());
                                            if req_pool == Some("claude_gpt") {
                                                assert_eq!(cached_pool, Some("claude_gpt"));
                                                assert_eq!(cg_dep, Some(false));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        for valid_name in [false, true] {
            for is_current in [false, true] {
                for is_safe in [false, true] {
                    for pids in [0usize, 1] {
                        for any_alive in [false, true] {
                            for age in [None, Some(0u64), Some(599_999), Some(600_000)] {
                                let res = should_sweep_session_dir(
                                    valid_name, is_current, is_safe, pids, any_alive, age, 600_000,
                                );
                                if !valid_name || is_current || !is_safe || (pids > 0 && any_alive)
                                {
                                    assert!(!res.sweep);
                                }
                                if pids == 0 && age.is_none_or(|a| a < 600_000) {
                                    assert!(!res.sweep);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
