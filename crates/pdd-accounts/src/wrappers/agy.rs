// Prompt: prompts/cli/pdd-agy.prompt.md

use self::selection::{
    extract_group_quota, format_gemini_fallback_notice, format_pinned_depleted_warning,
    parse_requested_model_group, read_settings_default_model_group, select_agy_candidate,
    shared_lease_decision, AgyModelGroup, SharedLeaseDisposition,
};
use super::agy_profile::{Profile, TOKEN_PATH};
use super::agy_proxy::{
    is_loopback_url, DedupeCache, LeaseInvalidator, LeaseReacquirer, LeaseRoute, PurgeReason,
    SessionProxy, UpstreamProxyConfig, PLACEHOLDER,
};
use super::session::{
    assert_safe_runtime_dir, is_auto_fail_open_lease_error, is_safe_readable_dir, metadata_uid,
    parse_wrapper_leading_args, purge_idle_lease_dirs_under, read_safe_json_regular_file,
    spawn_session_binary, strip_pdd_env, sweep_live_pids, write_misplaced_wrapper_flag_hint,
    HeartbeatConfig, HeartbeatHandle, WrapperInvocation, WrapperSignalGuard,
    DEFAULT_HEARTBEAT_INTERVAL_MS, MIN_REUSABLE_LEASE_REMAINING_MS,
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

mod launch_policy;
mod selection;
use self::launch_policy::*;

const CLEANUP_FLAG: &str = "--pdd-internal-agy-cleanup";
const LOCK_LABEL: &str = "pdd-agy runtime";
const REUSE_PROBE_TIMEOUT_MS: i64 = 2500;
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

pub(crate) fn purge_idle_agy_leases_for_account(
    env: &BTreeMap<String, String>,
    account_id: &str,
) -> Result<(), CloudAccountsError> {
    let trimmed = account_id.trim();
    if trimmed.is_empty() {
        return Ok(());
    }
    let root = root(env);
    match fs::symlink_metadata(&root) {
        Ok(_) => {
            assert_safe_runtime_dir(&root, true, None, LOCK_LABEL)?;
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(err) => return Err(io_error(err)),
    }
    locked(&root, || purge_idle_lease_dirs_under(&root, trimmed))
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    auto_rotate: Option<bool>,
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
            auto_rotate: None,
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

    /// Decides whether this live shared lease can be joined with zero blocking Cloud calls.
    fn local_fast_path(
        &self,
        requested: Option<AgyModelGroup>,
        pinned_default_id: Option<&str>,
    ) -> SharedLeaseFastPathDecision {
        let now_ms = now_epoch_ms();
        let remaining_ms = parse_iso_to_epoch_ms(&self.expires_at)
            .map(|expiry| expiry - now_ms)
            .unwrap_or(0);
        let heartbeat_age_ms = parse_iso_to_epoch_ms(&self.last_heartbeat_at).map(|ts| now_ms - ts);
        let cached = self.cached_pool_state.as_ref();
        decide_shared_lease_fast_path(SharedLeaseFastPathInput {
            invalidated: self.invalidated,
            account_id: Some(self.account_id.as_str()),
            has_live_pids: true,
            remaining_ms,
            min_remaining_ms: MIN_REUSABLE_LEASE_REMAINING_MS,
            heartbeat_age_ms,
            warm_window_ms: FAST_PATH_WARM_WINDOW_MS,
            requested_pool: requested.map(AgyModelGroup::requested_pool),
            cached_pool: cached.and_then(|c| c.pool.as_deref()),
            cached_gemini_depleted: cached.and_then(|c| c.gemini_depleted),
            cached_claude_gpt_depleted: cached.and_then(|c| c.claude_gpt_depleted),
            cached_used_gemini_fallback: cached.is_some_and(|c| c.used_gemini_fallback),
            pinned_default_id,
        })
    }

    fn reusable(&self) -> bool {
        !self.invalidated
            && parse_iso_to_epoch_ms(&self.expires_at)
                .is_some_and(|expiry| expiry - now_epoch_ms() > MIN_REUSABLE_LEASE_REMAINING_MS)
    }

    fn compatible_replacement(
        &self,
        requested_group: Option<AgyModelGroup>,
        require_loopback_route: bool,
    ) -> bool {
        if !self.reusable()
            || self.account_id.trim().is_empty()
            || (require_loopback_route && !is_loopback_url(&self.route))
        {
            return false;
        }
        let Some(ref pool_state) = self.cached_pool_state else {
            return requested_group.is_none();
        };
        match requested_group {
            Some(AgyModelGroup::Gemini) => {
                pool_state.gemini_depleted == Some(false)
                    || (pool_state.pool.as_deref() == Some("gemini")
                        && pool_state.gemini_depleted != Some(true))
            }
            Some(AgyModelGroup::ClaudeGpt) => {
                pool_state.claude_gpt_depleted == Some(false)
                    || (pool_state.pool.as_deref() == Some("claude_gpt")
                        && pool_state.claude_gpt_depleted != Some(true))
            }
            None => {
                pool_state.gemini_depleted != Some(true)
                    || (pool_state.used_gemini_fallback
                        && pool_state.claude_gpt_depleted != Some(true))
            }
        }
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
        let fail_open_disposition = || -> SharedLeaseDisposition {
            if !heartbeat_ok {
                return SharedLeaseDisposition::Invalidate;
            }
            // When an explicit target model group is requested and cached pool metadata
            // cannot confirm it is compatible (or knows it is depleted), decline reuse and
            // preserve the shared lease rather than blindly reusing a mismatched seat.
            // Likewise, a plain launch must not fail-open onto a known Gemini-depleted seat
            // without a confirmed fallback.
            match requested {
                Some(group) => {
                    let target_pool = group.requested_pool();
                    let compatible = self.cached_pool_state.as_ref().is_some_and(|state| {
                        let depleted = match group {
                            AgyModelGroup::Gemini => state.gemini_depleted,
                            AgyModelGroup::ClaudeGpt => state.claude_gpt_depleted,
                        };
                        depleted == Some(false)
                            || (depleted.is_none() && state.pool.as_deref() == Some(target_pool))
                    });
                    if !compatible {
                        return SharedLeaseDisposition::SkipPreserveShared;
                    }
                }
                None => {
                    if self.cached_pool_state.as_ref().is_some_and(|state| {
                        state.gemini_depleted == Some(true) && !state.used_gemini_fallback
                    }) {
                        return SharedLeaseDisposition::SkipPreserveShared;
                    }
                }
            }
            SharedLeaseDisposition::Reuse
        };
        match list_cloud_accounts(false, cwd, env, REUSE_PROBE_TIMEOUT_MS, Some(0)) {
            Ok(listed) => match listed["accounts"].as_array() {
                Some(accounts) => (
                    shared_lease_decision(&self.account_id, accounts, requested, pinned_default_id),
                    Some(accounts.clone()),
                ),
                None => (fail_open_disposition(), None),
            },
            Err(err) => (
                if matches!(err.status(), 0 | 408 | 429 | 500..=599) {
                    fail_open_disposition()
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

    let fast_decision = lease.local_fast_path(requested, pinned_default_id);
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
            let summary = accounts
                .as_deref()
                .and_then(|list| lease.summary(list))
                .cloned();
            // Only overwrite cached pool metadata when `/v1/accounts` actually confirmed the
            // seat's quota; fail-open reuse without an account summary preserves prior metadata.
            if summary.is_some() {
                let effective_pool = requested.unwrap_or(AgyModelGroup::Gemini).requested_pool();
                let used_fallback = accounts.as_deref().is_some_and(|list| {
                    requested.is_none()
                        && select_agy_candidate(list, None, pinned_default_id).used_gemini_fallback
                });
                lease.record_pool_state(effective_pool, summary.as_ref(), used_fallback);
            }
            write_json(&lease_path, &lease)?;
            Ok(SharedLookup {
                reusable: Some((current.group, lease)),
                preserve_shared: false,
                accounts,
            })
        }
        SharedLeaseDisposition::SkipPreserveShared => {
            // Persist any heartbeat rebind updates and refreshed quota flags on the
            // preserved shared lease so other windows see up-to-date identity and metadata.
            if let Some(acc) = accounts.as_deref().and_then(|list| lease.summary(list)) {
                let existing_pool = lease
                    .cached_pool_state
                    .as_ref()
                    .and_then(|s| s.pool.clone());
                let existing_fallback = lease
                    .cached_pool_state
                    .as_ref()
                    .is_some_and(|s| s.used_gemini_fallback);
                lease.cached_pool_state = Some(CachedPoolState {
                    pool: existing_pool,
                    gemini_depleted: Some(
                        extract_group_quota(acc, AgyModelGroup::Gemini).is_depleted(),
                    ),
                    claude_gpt_depleted: Some(
                        extract_group_quota(acc, AgyModelGroup::ClaudeGpt).is_depleted(),
                    ),
                    used_gemini_fallback: existing_fallback,
                });
            }
            let _ = write_json(&lease_path, &lease);
            Ok(SharedLookup {
                reusable: None,
                preserve_shared: true,
                accounts,
            })
        }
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
    Arc::new(move |failed_lease_id: &str| {
        let _ = locked(&root, || {
            let current = read_json::<Membership>(&session.join("membership.json"));
            let group = match current {
                Some(member) => {
                    if !failed_lease_id.is_empty() && member.lease_id != failed_lease_id {
                        return Ok(());
                    }
                    member.group
                }
                None => {
                    // Session cleanup already removed membership.json; never blindly
                    // invalidate initial_group (which another live window may still use).
                    if !failed_lease_id.is_empty() {
                        return Ok(());
                    }
                    initial_group
                }
            };
            let lease_path = group_dir(&root, group).join("lease.json");
            if !failed_lease_id.is_empty()
                && read_json::<Lease>(&lease_path).is_none_or(|lease| lease.id != failed_lease_id)
            {
                return Ok(());
            }
            clear_shared_group(&root, group);
            Lease::invalidate_file(&lease_path)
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
    requested_group: Option<AgyModelGroup>,
    requested_pool: Option<String>,
    allow_paid_credits: Option<bool>,
    require_loopback_route: bool,
    cwd: PathBuf,
    env: BTreeMap<String, String>,
    active_beat: ActiveHeartbeatSlot,
    dedupe: Arc<DedupeCache>,
    record_herdr_pane: bool,
) -> LeaseReacquirer {
    Arc::new(move |failed_lease_id: &str| {
        let (swapped, release_old_lease_id) = locked(&root, || {
            let pid = std::process::id();
            let old_member = read_json::<Membership>(&session.join("membership.json"));
            if let Some(ref current_member) = old_member {
                if !failed_lease_id.is_empty() && current_member.lease_id != failed_lease_id {
                    // Another rotation already replaced `failed_lease_id` in `membership.json`.
                    // Never invalidate the replacement lease; reconcile the caller's in-memory route
                    // only when `lease.json` matches `membership.json` and our requested pool policy.
                    let replacement_lease = read_json::<Lease>(
                        &group_dir(&root, current_member.group).join("lease.json"),
                    )
                    .filter(|l| {
                        l.id == current_member.lease_id
                            && l.compatible_replacement(requested_group, require_loopback_route)
                    });
                    if let Some(lease) = replacement_lease {
                        remember_secret(&lease.grant);
                        return Ok((
                            Some((
                                Membership {
                                    group: current_member.group,
                                    lease_id: lease.id.clone(),
                                    pid: current_member.pid,
                                },
                                LeaseRoute {
                                    lease_id: lease.id,
                                    route: lease.route,
                                    grant: lease.grant,
                                },
                            )),
                            None,
                        ));
                    }
                    return Ok((None, None));
                }
            }
            let old_group = old_member.as_ref().map(|m| m.group);
            let old_lease =
                old_group.and_then(|g| read_json::<Lease>(&group_dir(&root, g).join("lease.json")));

            if let (Some(group), Some(ref lease)) = (old_group, &old_lease) {
                if !failed_lease_id.is_empty() && lease.id != failed_lease_id {
                    // Another process replaced `groups/<group>/lease.json` in place with a
                    // newer lease; never clear `shared.json` or invalidate that replacement.
                    if lease.compatible_replacement(requested_group, require_loopback_route) {
                        let reconciled_member = Membership {
                            group,
                            lease_id: lease.id.clone(),
                            pid,
                        };
                        if write_json(&session.join("membership.json"), &reconciled_member).is_ok()
                        {
                            remember_secret(&lease.grant);
                            return Ok((
                                Some((
                                    reconciled_member,
                                    LeaseRoute {
                                        lease_id: lease.id.clone(),
                                        route: lease.route.clone(),
                                        grant: lease.grant.clone(),
                                    },
                                )),
                                None,
                            ));
                        }
                    }
                    return Ok((None, None));
                }
            }

            let old_lease_matches_failed = failed_lease_id.is_empty()
                || old_lease
                    .as_ref()
                    .is_some_and(|lease| lease.id == failed_lease_id);
            if let Some(group) = old_group {
                if old_lease_matches_failed {
                    clear_shared_group(&root, group);
                    let _ = Lease::invalidate_file(&group_dir(&root, group).join("lease.json"));
                }
            }

            let failed_acc_id = old_lease
                .as_ref()
                .map(|l| l.account_id.as_str())
                .filter(|s| !s.is_empty())
                .map(str::to_string);

            // If another concurrent window already established a fresh healthy pool-compatible
            // shared lease on a DIFFERENT account, join it; preserve unrelated pool leases (and
            // any live shared lease rejected because it shares the failed account).
            let shared_path = root.join("shared.json");
            let prev_shared = read_json::<SharedGroup>(&shared_path);
            let lookup = find_shared_lease(&root, requested_group, None, &cwd, &env)?;
            let mut joined_existing: Option<(Uuid, Lease)> = None;
            let mut preserve_shared = lookup.preserve_shared;
            if let Some((group, lease)) = lookup.reusable {
                let same_failed_account = failed_acc_id
                    .as_deref()
                    .is_some_and(|failed| lease.account_id == failed);
                if same_failed_account {
                    preserve_shared = true;
                } else if old_group != Some(group)
                    && old_lease
                        .as_ref()
                        .is_none_or(|old| lease.route != old.route)
                    && (!require_loopback_route || is_loopback_url(&lease.route))
                {
                    remember_secret(&lease.grant);
                    joined_existing = Some((group, lease));
                }
            }

            let (new_group, new_lease, created) = if let Some((g, l)) = joined_existing {
                (g, l, false)
            } else {
                let accounts = lookup
                    .accounts
                    .or_else(|| fetch_agy_accounts_fail_open(&cwd, &env));
                let new_group = Uuid::new_v4();
                let holder = format!("pdd-agy-{new_group}");
                let mut skip_ids = Vec::new();
                if let Some(ref acc_id) = failed_acc_id {
                    skip_ids.push(acc_id.clone());
                }
                // Exclude the just-failed seat BEFORE running pool selection so the selector
                // does not prefer the failed seat and skip every remaining healthy seat.
                let plan = accounts.as_deref().map(|accounts| {
                    let remaining: Vec<Value> = accounts
                        .iter()
                        .filter(|acc| {
                            failed_acc_id.as_deref().is_none_or(|failed| {
                                acc.get("account_id").and_then(Value::as_str) != Some(failed)
                            })
                        })
                        .cloned()
                        .collect();
                    select_agy_candidate(&remaining, requested_group, None)
                });
                if let Some(ref p) = plan {
                    for skip in &p.skip_account_ids {
                        if !skip_ids.iter().any(|existing| existing == skip) {
                            skip_ids.push(skip.clone());
                        }
                    }
                }
                let prev_lease_id = old_member
                    .as_ref()
                    .map(|m| m.lease_id.clone())
                    .or_else(|| old_lease.as_ref().map(|l| l.id.clone()))
                    .filter(|s| !s.trim().is_empty());
                let mut request = LeaseRequest::for_provider("agy");
                request.holder_id = &holder;
                request.auto_rotate = Some(true);
                request.preferred_label = None;
                if let Some(ref p) = plan {
                    if p.preferred_account_id.is_some() {
                        request.current_account_id = Some(p.preferred_account_id.as_deref());
                    }
                }
                request.skip_account_ids = &skip_ids;
                request.allow_cooling = false;
                request.allow_paid_credits = allow_paid_credits;
                request.requested_pool = requested_pool.clone();
                request.previous_lease_id = prev_lease_id.clone();
                request.update_state = false;
                let mut reply = match lease_cloud_account(&request, &cwd, &env) {
                    Ok(reply) => reply,
                    Err(_) => return Ok((None, None)),
                };
                let mut used_fallback = plan.as_ref().is_some_and(|p| p.used_gemini_fallback);
                if reply["state"] != "leased" {
                    if let Some(ref p) = plan {
                        if let Some(ref fallback_skips) = p.fallback_skip_account_ids {
                            let mut fb_skips = fallback_skips.clone();
                            if let Some(ref acc_id) = failed_acc_id {
                                if !fb_skips.iter().any(|existing| existing == acc_id) {
                                    fb_skips.push(acc_id.clone());
                                }
                            }
                            let mut fb_req = LeaseRequest::for_provider("agy");
                            fb_req.holder_id = &holder;
                            fb_req.auto_rotate = Some(true);
                            fb_req.current_account_id = Some(None);
                            fb_req.skip_account_ids = &fb_skips;
                            fb_req.allow_cooling = false;
                            fb_req.allow_paid_credits = allow_paid_credits;
                            fb_req.requested_pool = requested_pool.clone();
                            fb_req.previous_lease_id = prev_lease_id;
                            fb_req.update_state = false;
                            if let Ok(fb_reply) = lease_cloud_account(&fb_req, &cwd, &env) {
                                if fb_reply["state"] == "leased" {
                                    reply = fb_reply;
                                    used_fallback = p.fallback_is_gemini_exhausted;
                                }
                            }
                        }
                    }
                }
                let mut lease = match Lease::from_reply(&reply) {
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
                if require_loopback_route && !is_loopback_url(&lease.route) {
                    let _ = release_cloud_lease(&lease.id, &cwd, &env, 2500);
                    return Ok((None, None));
                }
                lease.auto_rotate = Some(true);
                let effective_pool = requested_group
                    .unwrap_or(AgyModelGroup::Gemini)
                    .requested_pool();
                let summary = accounts
                    .as_deref()
                    .and_then(|list| lease.summary(list))
                    .or_else(|| reply.get("account").filter(|a| a.is_object()))
                    .cloned();
                if summary.is_some() {
                    lease.record_pool_state(effective_pool, summary.as_ref(), used_fallback);
                }
                (new_group, lease, true)
            };

            let new_dir = group_dir(&root, new_group);
            let new_member = Membership {
                group: new_group,
                lease_id: new_lease.id.clone(),
                pid,
            };
            let update_shared = created && !preserve_shared;
            let mut membership_written = false;
            let staged = (|| {
                if created {
                    create_private_dir_atomic(&new_dir, false).map_err(io_error)?;
                    write_json(&new_dir.join("lease.json"), &new_lease)?;
                }
                write_json(
                    &new_dir.join("pids").join(pid.to_string()),
                    &agy_pid_record(pid, &env, record_herdr_pane),
                )?;
                write_json(&session.join("membership.json"), &new_member)?;
                membership_written = true;
                if update_shared {
                    write_json(&shared_path, &SharedGroup { group: new_group })?;
                }
                Ok(())
            })();
            if let Err(err) = staged {
                if membership_written {
                    if let Some(ref prev_member) = old_member {
                        let _ = write_json(&session.join("membership.json"), prev_member);
                    } else {
                        unlink_quiet(&session.join("membership.json"));
                    }
                }
                if created {
                    if update_shared {
                        if let Some(ref prev) = prev_shared {
                            let _ = write_json(&shared_path, prev);
                        } else {
                            clear_shared_group(&root, new_group);
                        }
                    }
                    let _ = fs::remove_dir_all(&new_dir);
                    let _ = release_cloud_lease(&new_lease.id, &cwd, &env, 2500);
                } else {
                    unlink_quiet(&new_dir.join("pids").join(pid.to_string()));
                }
                return Err(err);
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

#[allow(clippy::too_many_arguments)]
fn join(
    root: &Path,
    session: &Path,
    preferred: Option<&str>,
    requested: Option<AgyModelGroup>,
    allow_paid_credits: Option<bool>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    record_herdr_pane: bool,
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
            lease.auto_rotate = Some(preferred.is_none());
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
                &agy_pid_record(pid, env, record_herdr_pane),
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

fn agy_pid_record(pid: u32, env: &BTreeMap<String, String>, record_herdr_pane: bool) -> Value {
    let mut rec = json!({ "pid": pid });
    if record_herdr_pane {
        if let Some(pane_id) = env
            .get("HERDR_PANE_ID")
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
        {
            rec["herdr_pane_id"] = Value::String(pane_id.to_string());
        }
    }
    rec
}

fn workspace_resume_keys(cwd: &Path, env: &BTreeMap<String, String>) -> Vec<String> {
    let mut keys = Vec::with_capacity(3);
    let canonical_cwd = fs::canonicalize(cwd).ok();
    if let Some(ref canon) = canonical_cwd {
        if let Some(canon_str) = canon.to_str() {
            keys.push(canon_str.to_string());
        }
    }
    if let Some(raw_str) = cwd.to_str() {
        if !keys.iter().any(|existing| existing == raw_str) {
            keys.push(raw_str.to_string());
        }
    }
    if let Some(ref canon) = canonical_cwd {
        if let Some(pwd) = env.get("PWD").map(String::as_str).filter(|s| !s.is_empty()) {
            let pwd_path = Path::new(pwd);
            if pwd_path.is_absolute() && fs::canonicalize(pwd_path).ok().as_ref() == Some(canon) {
                let normalized = pwd.trim_end_matches('/');
                let candidate = if normalized.is_empty() {
                    "/"
                } else {
                    normalized
                };
                if !keys.iter().any(|existing| existing == candidate) {
                    keys.push(candidate.to_string());
                }
            }
        }
    }
    keys
}

fn lookup_workspace_conversation<'a>(
    index: &'a BTreeMap<String, String>,
    workspace_keys: &[String],
) -> Option<&'a str> {
    workspace_keys
        .iter()
        .find_map(|key| index.get(key).map(String::as_str))
}

fn changed_workspace_conversation<'a>(
    previous: &BTreeMap<String, String>,
    latest: &'a BTreeMap<String, String>,
    workspace_keys: &[String],
) -> Option<&'a str> {
    workspace_keys.iter().find_map(|key| {
        let new_id = latest.get(key).map(String::as_str)?;
        let old_id = previous.get(key).map(String::as_str);
        (old_id != Some(new_id)).then_some(new_id)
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
    let command = env
        .get("PDD_AGY_BIN")
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or("agy");
    let herdr_resume = classify_agy_herdr_resume(rest_args);
    let report_herdr_resume = !matches!(herdr_resume.mode, AgyHerdrResumeMode::DisabledEphemeral);
    // Ephemeral/non-interactive invocations must never fall back directly to the personal home,
    // because stock `agy` would overwrite personal `last_conversations.json`.
    let auto_fail_open = env.get("PDD_AGY_AUTO_FAIL_OPEN").map(String::as_str) == Some("1")
        && pinned_label.is_none()
        && report_herdr_resume;
    let (member, lease, notices) = match join(
        &root,
        &session,
        pinned_label.as_deref(),
        requested_group,
        parsed.allow_paid_credits(),
        cwd,
        env,
        report_herdr_resume,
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
            requested_group,
            requested_pool,
            parsed.allow_paid_credits(),
            direct_upstream.is_some(),
            cwd.to_path_buf(),
            env.clone(),
            active_beat.slot(),
            Arc::clone(&dedupe),
            report_herdr_resume,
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
    let (result, resume_result) = if !report_herdr_resume {
        (
            spawn_session_binary(command, rest_args, cwd, &child_env),
            Ok(()),
        )
    } else {
        let previous = profile
            .resume_index()
            .map_err(io_error)?
            .unwrap_or_default();
        let initial_resume_fp = profile.resume_index_fingerprint().map_err(io_error)?;
        let workspace_keys = workspace_resume_keys(cwd, env);
        match herdr_resume.mode {
            AgyHerdrResumeMode::DisabledEphemeral => {}
            AgyHerdrResumeMode::ExplicitId => {
                if let Some(id) = herdr_resume.conversation_id {
                    super::herdr_socket::report_resume(env, "agy", id);
                }
            }
            AgyHerdrResumeMode::ContinueWorkspace => {
                if let Some(id) = lookup_workspace_conversation(&previous, &workspace_keys) {
                    super::herdr_socket::report_resume(env, "agy", id);
                }
            }
            AgyHerdrResumeMode::WatchIndex => {}
        }
        std::thread::scope(|scope| {
            let (stop, wake) = mpsc::channel();
            let profile = &profile;
            let root = &root;
            let workspace_keys = &workspace_keys;
            let resume = scope.spawn(move || {
                let mut previous = previous;
                let mut expected_personal: BTreeMap<String, Option<String>> = workspace_keys
                    .iter()
                    .map(|k| (k.clone(), previous.get(k).cloned()))
                    .collect();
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
                            if let Some(new_id) =
                                changed_workspace_conversation(&previous, &latest, workspace_keys)
                            {
                                super::herdr_socket::report_resume(env, "agy", new_id);
                            }
                            locked(root, || {
                                profile
                                    .merge_resume_index_with_aliases(
                                        &previous,
                                        &latest,
                                        workspace_keys,
                                        &mut expected_personal,
                                    )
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
        })
    };
    drop(proxy);
    active_beat.stop();
    if let Some(error) = result.spawn_error() {
        return Err(io_error(error).with_exit_code(result.exit_code()));
    }
    // Always complete write-back under the runtime lock before releasing the cleanup process.
    // Ephemeral runs never publish `last_conversations.json` into personal home.
    locked(&root, || {
        profile
            .write_back_with_options(report_herdr_resume)
            .map_err(io_error)
    })?;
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
mod startup_gc_tests;

#[cfg(test)]
mod round2_unit_tests {
    use super::*;

    #[test]
    fn changed_workspace_conversation_detects_raw_fallback_update_when_canonical_unchanged() {
        let keys = vec!["/private/var/work".to_string(), "/var/work".to_string()];
        let prev = BTreeMap::from([
            ("/private/var/work".to_string(), "old-canon".to_string()),
            ("/var/work".to_string(), "old-raw".to_string()),
        ]);
        let latest = BTreeMap::from([
            ("/private/var/work".to_string(), "old-canon".to_string()),
            ("/var/work".to_string(), "new-raw-42".to_string()),
        ]);
        assert_eq!(
            changed_workspace_conversation(&prev, &latest, &keys),
            Some("new-raw-42")
        );
        // When both unchanged -> None
        assert_eq!(changed_workspace_conversation(&prev, &prev, &keys), None);
    }

    #[test]
    fn lease_invalidator_ignores_late_invalidation_for_already_rotated_lease() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("agy-runtime");
        let session = tmp.path().join("s-1");
        fs::create_dir_all(&root).unwrap();
        fs::create_dir_all(&session).unwrap();
        let group_b = Uuid::new_v4();
        let dir_b = group_dir(&root, group_b);
        fs::create_dir_all(&dir_b).unwrap();
        let lease_b = json!({
            "lease_id": "lse_new_b",
            "route": "http://127.0.0.1:9/v1/agy-gateway/lse_new_b",
            "grant": "grant_b",
            "email": "b@example.test",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2099-01-01T00:00:00Z"
        });
        write_json(&dir_b.join("lease.json"), &lease_b).unwrap();
        write_json(
            &session.join("membership.json"),
            &Membership {
                group: group_b,
                lease_id: "lse_new_b".to_string(),
                pid: std::process::id(),
            },
        )
        .unwrap();

        let inv = lease_invalidator(root.clone(), session.clone(), group_b);
        // Late invalidation for old lease A must NOT invalidate new lease B!
        inv("lse_old_a");
        let after_old: Value =
            serde_json::from_str(&fs::read_to_string(dir_b.join("lease.json")).unwrap()).unwrap();
        assert_eq!(after_old["invalidated"], false);

        // Matching invalidation for lease B MUST invalidate lease B.
        inv("lse_new_b");
        let after_new: Value =
            serde_json::from_str(&fs::read_to_string(dir_b.join("lease.json")).unwrap()).unwrap();
        assert_eq!(after_new["invalidated"], true);

        // If session cleanup already deleted membership.json, a late invalidator call with a
        // non-empty failed_lease_id MUST NOT fall back to initial_group and invalidate it.
        let dir_init = group_dir(&root, group_b);
        fs::create_dir_all(&dir_init).unwrap();
        write_json(
            &dir_init.join("lease.json"),
            &json!({
                "lease_id": "lse_live_other",
                "route": "http://127.0.0.1:9/v1/agy-gateway/lse_live_other",
                "grant": "grant_other",
                "email": "o@example.test",
                "invalidated": false,
                "expires_at": "2099-01-01T00:00:00Z",
                "last_heartbeat_at": "2099-01-01T00:00:00Z"
            }),
        )
        .unwrap();
        write_json(&root.join("shared.json"), &SharedGroup { group: group_b }).unwrap();
        let _ = fs::remove_file(session.join("membership.json"));
        inv("lse_old_a");
        let after_missing: Value =
            serde_json::from_str(&fs::read_to_string(dir_init.join("lease.json")).unwrap())
                .unwrap();
        assert_eq!(
            after_missing["invalidated"], false,
            "missing membership.json must not fall back to initial_group and invalidate another live lease"
        );
    }
    #[test]
    fn lease_reacquirer_checks_failed_lease_id_and_reconciles_replacement_without_invalidating_it()
    {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("agy-rt");
        let session = tmp.path().join("s-1");
        fs::create_dir_all(&root).unwrap();
        fs::create_dir_all(&session).unwrap();
        let group_b = Uuid::new_v4();
        let dir_b = group_dir(&root, group_b);
        fs::create_dir_all(&dir_b).unwrap();
        let lease_b = json!({
            "lease_id": "lse_replacement_b",
            "route": "http://127.0.0.1:9/v1/agy-gateway/lse_replacement_b",
            "grant": "grant_replacement_b",
            "email": "b@example.test",
            "account_id": "acc_replacement_b",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2099-01-01T00:00:00Z",
            "cached_pool_state": {
                "pool": "gemini",
                "gemini_depleted": false,
                "claude_gpt_depleted": false,
                "used_gemini_fallback": false
            }
        });
        write_json(&dir_b.join("lease.json"), &lease_b).unwrap();
        write_json(&root.join("shared.json"), &SharedGroup { group: group_b }).unwrap();
        write_json(
            &session.join("membership.json"),
            &Membership {
                group: group_b,
                lease_id: "lse_replacement_b".to_string(),
                pid: std::process::id(),
            },
        )
        .unwrap();

        let active_beat: ActiveHeartbeatSlot = Arc::new(std::sync::Mutex::new(None));
        let dedupe = Arc::new(DedupeCache::new());
        let reacq = lease_reacquirer(
            root.clone(),
            session.clone(),
            Some(AgyModelGroup::Gemini),
            Some("gemini".to_string()),
            None,
            false,
            tmp.path().to_path_buf(),
            BTreeMap::new(),
            active_beat,
            dedupe,
            false,
        );

        // Calling reacquire with STALE lease A when membership.json already holds lease B
        // MUST NOT invalidate lease B or clear shared.json — it must reconcile and return B!
        let reconciled = reacq("lse_stale_a").expect("should reconcile to replacement lease B");
        assert_eq!(reconciled.lease_id, "lse_replacement_b");
        assert_eq!(reconciled.grant, "grant_replacement_b");
        let after_b: Value =
            serde_json::from_str(&fs::read_to_string(dir_b.join("lease.json")).unwrap()).unwrap();
        assert_eq!(
            after_b["invalidated"], false,
            "replacement lease B must NOT be invalidated by stale lease A reacquire"
        );
        assert!(
            root.join("shared.json").exists(),
            "shared.json pointing to replacement lease B must stay intact"
        );

        // When direct-upstream override requires loopback routes, a non-loopback replacement
        // route MUST be rejected rather than silently adopted during mid-session rotation.
        let lease_remote = json!({
            "lease_id": "lse_replacement_b",
            "route": "https://gw.example.test/v1/agy-gateway/lse_replacement_b",
            "grant": "grant_replacement_b",
            "email": "b@example.test",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2099-01-01T00:00:00Z"
        });
        write_json(&dir_b.join("lease.json"), &lease_remote).unwrap();
        let reacq_loopback = lease_reacquirer(
            root.clone(),
            session.clone(),
            Some(AgyModelGroup::Gemini),
            Some("gemini".to_string()),
            None,
            true,
            tmp.path().to_path_buf(),
            BTreeMap::new(),
            Arc::new(std::sync::Mutex::new(None)),
            Arc::new(DedupeCache::new()),
            false,
        );
        assert!(
            reacq_loopback("lse_stale_a").is_none(),
            "require_loopback_route=true must refuse non-loopback replacement routes"
        );
    }

    #[test]
    fn claude_window_reacquisition_excludes_failed_seat_before_selection_and_recovers_while_gemini_window_holds_shared_seat(
    ) {
        use std::io::{Read, Write};
        use std::net::TcpListener;

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let seen_skips = Arc::new(std::sync::Mutex::new(Vec::<Vec<String>>::new()));
        let seen_skips_c = Arc::clone(&seen_skips);
        let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stop_c = Arc::clone(&stop);
        listener.set_nonblocking(true).unwrap();

        let srv = std::thread::spawn(move || {
            while !stop_c.load(std::sync::atomic::Ordering::SeqCst) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                        let mut buf = vec![0u8; 8192];
                        let n = stream.read(&mut buf).unwrap_or(0);
                        let req = String::from_utf8_lossy(&buf[..n]).into_owned();
                        let first = req.lines().next().unwrap_or("");
                        let body_text = req.split("\r\n\r\n").nth(1).unwrap_or("");
                        let (status, resp_body) = if first.starts_with("GET /v1/accounts") {
                            (
                                "200 OK",
                                json!({
                                    "accounts": [
                                        {
                                            "account_id": "acc_seat_a",
                                            "label": "seat-a",
                                            "provider": "agy",
                                            "state": "ready",
                                            "is_owner": true,
                                            "agy_quota_groups": [
                                                {"name": "gemini", "buckets": [{"window": "5h", "remaining_percent": 90}]},
                                                {"name": "claude_gpt", "buckets": [{"window": "5h", "remaining_percent": 85}]}
                                            ]
                                        },
                                        {
                                            "account_id": "acc_seat_b",
                                            "label": "seat-b",
                                            "provider": "agy",
                                            "state": "ready",
                                            "is_owner": true,
                                            "agy_quota_groups": [
                                                {"name": "gemini", "buckets": [{"window": "5h", "remaining_percent": 0}]},
                                                {"name": "claude_gpt", "buckets": [{"window": "5h", "remaining_percent": 80}]}
                                            ]
                                        }
                                    ]
                                })
                                .to_string(),
                            )
                        } else if first.contains("/heartbeat") {
                            (
                                "200 OK",
                                json!({"ok": true, "expires_at": "2099-01-01T00:00:00Z"})
                                    .to_string(),
                            )
                        } else if first.starts_with("POST /v1/accounts/lease") {
                            let parsed: Value =
                                serde_json::from_str(body_text).unwrap_or_else(|_| json!({}));
                            let skips: Vec<String> = parsed["skip_account_ids"]
                                .as_array()
                                .map(|arr| {
                                    arr.iter()
                                        .filter_map(Value::as_str)
                                        .map(str::to_string)
                                        .collect()
                                })
                                .unwrap_or_default();
                            seen_skips_c.lock().unwrap().push(skips.clone());
                            if skips.iter().any(|s| s == "acc_seat_a")
                                && skips.iter().any(|s| s == "acc_seat_b")
                            {
                                ("200 OK", json!({"state": "no_ready_account"}).to_string())
                            } else {
                                (
                                    "200 OK",
                                    json!({
                                        "state": "leased",
                                        "account": {
                                            "account_id": "acc_seat_a",
                                            "label": "seat-a",
                                            "email": "a@example.test",
                                            "agy_quota_groups": [
                                                {"name": "gemini", "buckets": [{"window": "5h", "remaining_percent": 90}]},
                                                {"name": "claude_gpt", "buckets": [{"window": "5h", "remaining_percent": 85}]}
                                            ]
                                        },
                                        "lease": {
                                            "lease_id": "lse_rotated_a",
                                            "delivery_mode": "gateway_grant",
                                            "agy_gateway_url": format!("http://{addr}/v1/agy-gateway/lse_rotated_a"),
                                            "gateway_bearer_token": "pddg_rotated_seat_a",
                                            "expires_at": "2099-01-01T00:00:00Z"
                                        }
                                    })
                                    .to_string(),
                                )
                            }
                        } else {
                            ("200 OK", json!({"ok": true}).to_string())
                        };
                        let resp = format!(
                            "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                            resp_body.len()
                        );
                        let _ = stream.write_all(resp.as_bytes());
                        let _ = stream.flush();
                    }
                    Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                        std::thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("agy-rt");
        let session_w2 = tmp.path().join("s-w2");
        fs::create_dir_all(&root).unwrap();
        fs::create_dir_all(&session_w2).unwrap();

        // Window 1 holds live shared seat A (healthy Gemini + Claude).
        let group_a = Uuid::new_v4();
        let dir_a = group_dir(&root, group_a);
        fs::create_dir_all(dir_a.join("pids")).unwrap();
        write_json(
            &dir_a.join("lease.json"),
            &json!({
                "lease_id": "lse_win1_a",
                "account_id": "acc_seat_a",
                "label": "seat-a",
                "route": format!("http://{addr}/v1/agy-gateway/lse_win1_a"),
                "grant": "pddg_win1_a",
                "email": "a@example.test",
                "invalidated": false,
                "expires_at": "2099-01-01T00:00:00Z",
                "last_heartbeat_at": "2000-01-01T00:00:00Z"
            }),
        )
        .unwrap();
        write_json(
            &dir_a.join("pids").join(std::process::id().to_string()),
            &json!({"pid": std::process::id()}),
        )
        .unwrap();
        write_json(&root.join("shared.json"), &SharedGroup { group: group_a }).unwrap();

        // Window 2 (`--model claude-*`) holds seat B (0% Gemini, healthy Claude), which just failed.
        let group_b = Uuid::new_v4();
        let dir_b = group_dir(&root, group_b);
        fs::create_dir_all(dir_b.join("pids")).unwrap();
        write_json(
            &dir_b.join("lease.json"),
            &json!({
                "lease_id": "lse_win2_b",
                "account_id": "acc_seat_b",
                "label": "seat-b",
                "route": format!("http://{addr}/v1/agy-gateway/lse_win2_b"),
                "grant": "pddg_win2_b",
                "email": "b@example.test",
                "invalidated": false,
                "expires_at": "2099-01-01T00:00:00Z",
                "last_heartbeat_at": "2099-01-01T00:00:00Z"
            }),
        )
        .unwrap();
        write_json(
            &session_w2.join("membership.json"),
            &Membership {
                group: group_b,
                lease_id: "lse_win2_b".to_string(),
                pid: std::process::id(),
            },
        )
        .unwrap();

        let mut env = BTreeMap::new();
        env.insert("PDD_ACCOUNTS_URL".to_string(), format!("http://{addr}"));
        env.insert("PDD_TOKEN".to_string(), "tok_test_rotate".to_string());
        env.insert(
            "HOME".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );

        let reacq = lease_reacquirer(
            root.clone(),
            session_w2.clone(),
            Some(AgyModelGroup::ClaudeGpt),
            Some("claude_gpt".to_string()),
            None,
            true,
            tmp.path().to_path_buf(),
            env,
            Arc::new(std::sync::Mutex::new(None)),
            Arc::new(DedupeCache::new()),
            false,
        );
        let rotated = reacq("lse_win2_b")
            .expect("Window 2 rotating off failed seat B must recover onto seat A instead of skipping all seats");
        assert_eq!(rotated.lease_id, "lse_rotated_a");
        {
            let skips = seen_skips.lock().unwrap();
            assert!(!skips.is_empty());
            assert!(
                skips.iter().any(|s| s == &vec!["acc_seat_b".to_string()]),
                "reacquire must skip only failed seat B, never both seats: {skips:?}"
            );
        }
        let shared_after: SharedGroup = read_json(&root.join("shared.json")).unwrap();
        assert_eq!(
            shared_after.group, group_a,
            "Window 1's shared.json pointer to seat A must be preserved"
        );

        // Same-account shared.json lease must NOT be rejoined when rotating off that account,
        // AND single-window rotation (with shared.json cleared) must still fetch `/v1/accounts`
        // so quota-aware selection picks healthy seat A over depleted-Gemini seat B.
        let group_b2 = Uuid::new_v4();
        let dir_b2 = group_dir(&root, group_b2);
        fs::create_dir_all(dir_b2.join("pids")).unwrap();
        write_json(
            &dir_b2.join("lease.json"),
            &json!({
                "lease_id": "lse_other_win_b2",
                "account_id": "acc_seat_b",
                "label": "seat-b",
                "route": format!("http://{addr}/v1/agy-gateway/lse_other_win_b2"),
                "grant": "pddg_win_b2",
                "email": "b@example.test",
                "invalidated": false,
                "expires_at": "2099-01-01T00:00:00Z",
                "last_heartbeat_at": "2099-01-01T00:00:00Z"
            }),
        )
        .unwrap();
        write_json(
            &dir_b2.join("pids").join(std::process::id().to_string()),
            &json!({"pid": std::process::id()}),
        )
        .unwrap();
        write_json(&root.join("shared.json"), &SharedGroup { group: group_b2 }).unwrap();

        let group_b3 = Uuid::new_v4();
        let dir_b3 = group_dir(&root, group_b3);
        fs::create_dir_all(dir_b3.join("pids")).unwrap();
        write_json(
            &dir_b3.join("lease.json"),
            &json!({
                "lease_id": "lse_failed_b3",
                "account_id": "acc_seat_b",
                "label": "seat-b",
                "route": format!("http://{addr}/v1/agy-gateway/lse_failed_b3"),
                "grant": "pddg_b3",
                "email": "b@example.test",
                "invalidated": false,
                "expires_at": "2099-01-01T00:00:00Z",
                "last_heartbeat_at": "2099-01-01T00:00:00Z"
            }),
        )
        .unwrap();
        let session_w3 = tmp.path().join("s-w3");
        fs::create_dir_all(&session_w3).unwrap();
        write_json(
            &session_w3.join("membership.json"),
            &Membership {
                group: group_b3,
                lease_id: "lse_failed_b3".to_string(),
                pid: std::process::id(),
            },
        )
        .unwrap();
        let mut env_w3 = BTreeMap::new();
        env_w3.insert("PDD_ACCOUNTS_URL".to_string(), format!("http://{addr}"));
        env_w3.insert("PDD_TOKEN".to_string(), "tok_test_rotate".to_string());
        env_w3.insert(
            "HOME".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );
        let reacq_w3 = lease_reacquirer(
            root.clone(),
            session_w3,
            Some(AgyModelGroup::ClaudeGpt),
            Some("claude_gpt".to_string()),
            None,
            true,
            tmp.path().to_path_buf(),
            env_w3,
            Arc::new(std::sync::Mutex::new(None)),
            Arc::new(DedupeCache::new()),
            false,
        );
        let rotated_w3 = reacq_w3("lse_failed_b3")
            .expect("must rotate off failed acc_seat_b rather than rejoining another acc_seat_b shared lease");
        assert_eq!(
            rotated_w3.lease_id, "lse_rotated_a",
            "must NOT rejoin same-account shared lease lse_other_win_b2"
        );
        let shared_preserved: SharedGroup = read_json(&root.join("shared.json")).unwrap();
        assert_eq!(
            shared_preserved.group, group_b2,
            "rejected same-account shared.json held by another window must be preserved"
        );

        stop.store(true, std::sync::atomic::Ordering::SeqCst);
        let _ = srv.join();
    }

    #[cfg(unix)]
    #[test]
    fn workspace_resume_keys_includes_validated_pwd_and_reconciles_aliases_on_merge() {
        let tmp = tempfile::tempdir().unwrap();
        let personal = tmp.path().join("personal");
        let isolated = tmp.path().join("isolated");
        let real_ws = tmp.path().join("real-ws");
        let link_ws = tmp.path().join("link-ws");
        fs::create_dir_all(&personal).unwrap();
        fs::create_dir_all(&real_ws).unwrap();
        std::os::unix::fs::symlink(&real_ws, &link_ws).unwrap();

        let canon_str = fs::canonicalize(&real_ws)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let link_str = link_ws.to_string_lossy().into_owned();

        // Seed personal index with BOTH canonical (old-canon) and symlink (old-link) entries.
        let personal_idx_path =
            personal.join(".gemini/antigravity-cli/cache/last_conversations.json");
        fs::create_dir_all(personal_idx_path.parent().unwrap()).unwrap();
        fs::write(
            &personal_idx_path,
            serde_json::to_vec(&json!({
                &canon_str: "old-canon",
                &link_str: "old-link",
            }))
            .unwrap(),
        )
        .unwrap();

        let profile = Profile::stage(&personal, &isolated).unwrap();
        let mut env = BTreeMap::new();
        env.insert("PWD".to_string(), link_str.clone());
        let keys = workspace_resume_keys(&real_ws, &env);
        assert!(keys.contains(&canon_str));
        assert!(keys.contains(&link_str));

        // Simulate agy updating ONLY the symlink key to new-raw-42 while canonical stays old-canon.
        let previous = profile.resume_index().unwrap().unwrap();
        let mut latest = previous.clone();
        latest.insert(link_str.clone(), "new-raw-42".to_string());
        assert_eq!(
            changed_workspace_conversation(&previous, &latest, &keys),
            Some("new-raw-42")
        );
        let mut expected_personal: BTreeMap<String, Option<String>> = keys
            .iter()
            .map(|k| (k.clone(), previous.get(k).cloned()))
            .collect();
        profile
            .merge_resume_index_with_aliases(&previous, &latest, &keys, &mut expected_personal)
            .unwrap();

        let merged: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(&personal_idx_path).unwrap()).unwrap();
        assert_eq!(
            merged.get(&link_str).map(String::as_str),
            Some("new-raw-42")
        );
        assert_eq!(
            merged.get(&canon_str).map(String::as_str),
            Some("new-raw-42")
        );
        assert_eq!(
            lookup_workspace_conversation(&merged, &keys),
            Some("new-raw-42")
        );

        let previous2 = latest;
        let mut latest2 = previous2.clone();
        latest2.insert(link_str.clone(), "new-raw-99".to_string());
        profile
            .merge_resume_index_with_aliases(&previous2, &latest2, &keys, &mut expected_personal)
            .unwrap();
        let merged2: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(&personal_idx_path).unwrap()).unwrap();
        assert_eq!(
            merged2.get(&link_str).map(String::as_str),
            Some("new-raw-99")
        );
        assert_eq!(
            merged2.get(&canon_str).map(String::as_str),
            Some("new-raw-99")
        );

        let mut ext = merged2.clone();
        ext.insert(canon_str.clone(), "external-X".to_string());
        fs::write(&personal_idx_path, serde_json::to_vec(&ext).unwrap()).unwrap();
        let previous3 = latest2;
        let mut latest3 = previous3.clone();
        latest3.insert(link_str.clone(), "new-raw-100".to_string());
        profile
            .merge_resume_index_with_aliases(&previous3, &latest3, &keys, &mut expected_personal)
            .unwrap();
        let merged3: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(&personal_idx_path).unwrap()).unwrap();
        assert_eq!(
            merged3.get(&canon_str).map(String::as_str),
            Some("external-X"),
            "concurrent external edit on personal canonical entry must be preserved"
        );
        assert_eq!(
            merged3.get(&link_str).map(String::as_str),
            Some("new-raw-100")
        );
    }

    #[test]
    fn lease_reacquirer_reconciles_inplace_replaced_lease_without_invalidating_it() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("agy-root");
        let group = Uuid::new_v4();
        let session = root.join("sessions").join(Uuid::new_v4().to_string());
        fs::create_dir_all(group_dir(&root, group)).unwrap();
        fs::create_dir_all(&session).unwrap();

        // membership.json still points to the old failed lease_id, while groups/<group>/lease.json
        // has already been replaced in-place by a fresh reusable lease.
        write_json(
            &session.join("membership.json"),
            &Membership {
                group,
                lease_id: "lse_stale_old".into(),
                pid: std::process::id(),
            },
        )
        .unwrap();
        write_json(&root.join("shared.json"), &SharedGroup { group }).unwrap();
        let fresh_route =
            Url::parse("http://[::1]:45123/v1/agy-gateway/lse_inplace_fresh").unwrap();
        let now_ms = now_epoch_ms();
        write_json(
            &group_dir(&root, group).join("lease.json"),
            &Lease {
                id: "lse_inplace_fresh".into(),
                route: fresh_route.clone(),
                grant: "pddg_inplace_fresh".into(),
                email: "fresh@example.com".into(),
                account_id: "acc_fresh".into(),
                label: "fresh".into(),
                is_owner: Some(true),
                owner_login: Some("fresh".into()),
                invalidated: false,
                auto_rotate: Some(true),
                expires_at: iso_from_epoch_ms(now_ms + 600_000),
                last_heartbeat_at: iso_from_epoch_ms(now_ms),
                cached_pool_state: None,
            },
        )
        .unwrap();

        let reacq = lease_reacquirer(
            root.clone(),
            session.clone(),
            None,
            None,
            None,
            true, // require_loopback_route also validates IPv6 [::1] via shared typed is_loopback_url!
            dir.path().to_path_buf(),
            BTreeMap::new(),
            Arc::new(std::sync::Mutex::new(None)),
            Arc::new(DedupeCache::new()),
            false,
        );
        let route = reacq("lse_stale_old")
            .expect("reacquirer must reconcile to the in-place replacement lease");
        assert_eq!(route.lease_id, "lse_inplace_fresh");
        assert_eq!(route.route, fresh_route);
        assert_eq!(route.grant, "pddg_inplace_fresh");

        let persisted_lease =
            read_json::<Lease>(&group_dir(&root, group).join("lease.json")).unwrap();
        assert!(
            !persisted_lease.invalidated,
            "in-place replacement lease must NOT be invalidated"
        );
        assert!(
            read_json::<SharedGroup>(&root.join("shared.json")).is_some(),
            "shared.json pointing to in-place replacement group must be preserved"
        );
        let persisted_member = read_json::<Membership>(&session.join("membership.json")).unwrap();
        assert_eq!(persisted_member.lease_id, "lse_inplace_fresh");
    }
}
