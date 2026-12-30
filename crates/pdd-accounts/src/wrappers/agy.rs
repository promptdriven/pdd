// Prompt: prompts/cli/pdd-agy.prompt.md

use self::selection::{
    extract_group_quota, format_gemini_fallback_notice, format_pinned_depleted_warning,
    parse_requested_model_group, read_settings_default_model_group, select_agy_candidate,
    shared_lease_decision, AgyModelGroup, SharedLeaseDisposition,
};
use super::agy_profile::{Profile, TOKEN_PATH};
use super::agy_proxy::{
    DedupeCache, HeartbeatStopper, LeaseInvalidator, LeaseReacquirer, LeaseRoute, PurgeReason,
    SessionProxy, SessionProxyHooks, UpstreamProxyConfig, PLACEHOLDER,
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

mod herdr_resume;
mod launch_policy;
mod selection;
use self::herdr_resume::{
    agy_pid_record, changed_workspace_conversation, lookup_workspace_conversation,
    workspace_resume_keys,
};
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
    fn from_reply(reply: &Value, auto_rotate: bool) -> Result<Self, CloudAccountsError> {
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
            auto_rotate: Some(auto_rotate),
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
        hooks: SessionProxyHooks,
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
        SessionProxy::start_with_hooks(
            session,
            LeaseRoute {
                lease_id: self.id,
                route: self.route,
                grant: self.grant,
            },
            hooks,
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
    ) -> Result<(SharedLeaseDisposition, Option<Vec<Value>>), CloudAccountsError> {
        let (disposition, accounts) =
            self.validate_for_reuse(requested, pinned_default_id, cwd, env)?;
        Ok(match disposition {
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
        })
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
    ) -> Result<(SharedLeaseDisposition, Option<Vec<Value>>), CloudAccountsError> {
        let heartbeat_ok = match heartbeat_cloud_lease(&self.id, cwd, env, REUSE_PROBE_TIMEOUT_MS) {
            Ok(Some(beat)) => {
                self.refresh(&beat);
                true
            }
            Err(err) if err.code() == "tls_error" => {
                return Err(err);
            }
            Err(err) if matches!(err.status(), 401 | 403 | 404 | 409 | 429) => {
                return Ok((SharedLeaseDisposition::Invalidate, None));
            }
            _ => false,
        };
        if self.account_id.is_empty() {
            return Ok((SharedLeaseDisposition::Invalidate, None));
        }
        match list_cloud_accounts(false, cwd, env, REUSE_PROBE_TIMEOUT_MS, Some(0)) {
            Ok(listed) => Ok(match listed["accounts"].as_array() {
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
            }),
            Err(err) if err.code() == "tls_error" => Err(err),
            Err(err) => Ok((
                if heartbeat_ok && matches!(err.status(), 0 | 408 | 429 | 500..=599) {
                    SharedLeaseDisposition::Reuse
                } else {
                    SharedLeaseDisposition::Invalidate
                },
                None,
            )),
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
    let endpoint = pdd_infra::http::validate_cloud_accounts_endpoint(url).ok()?;
    let mut url = Url::parse(&endpoint.request_url).ok()?;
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
    let accounts_raw = crate::cloud::client::resolve_cloud_accounts_raw_url(env);
    let endpoint =
        pdd_infra::http::validate_cloud_accounts_endpoint(&accounts_raw).map_err(|_| invalid())?;
    if !endpoint.is_loopback {
        return Err(invalid());
    }
    let upstream_ep =
        pdd_infra::http::validate_cloud_accounts_endpoint(raw).map_err(|_| invalid())?;
    if !upstream_ep.is_loopback {
        return Err(invalid());
    }
    let url = Url::parse(&upstream_ep.request_url).map_err(|_| invalid())?;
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
        lease.validate_or_invalidate(&lease_path, requested, pinned_default_id, cwd, env)?;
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

fn fetch_agy_accounts_best_effort(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Option<Vec<Value>>, CloudAccountsError> {
    match list_cloud_accounts(false, cwd, env, REUSE_PROBE_TIMEOUT_MS, Some(0)) {
        Ok(listed) => Ok(listed["accounts"].as_array().cloned()),
        Err(err) if err.code() == "tls_error" => Err(err),
        Err(_) => Ok(None),
    }
}

fn read_json_checked<T: serde::de::DeserializeOwned>(path: &Path) -> Result<Option<T>, io::Error> {
    match fs::read_to_string(path) {
        Ok(raw) => serde_json::from_str(&raw)
            .map(Some)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err)),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(err),
    }
}

fn clear_shared_group_checked(root: &Path, group: Uuid) -> bool {
    let shared_path = root.join("shared.json");
    let Ok(shared) = read_json_checked::<SharedGroup>(&shared_path) else {
        return false;
    };
    if !shared.is_some_and(|current| current.group == group) {
        return true;
    }
    match fs::remove_file(&shared_path) {
        Ok(()) => true,
        Err(err) if err.kind() == io::ErrorKind::NotFound => true,
        Err(_) => false,
    }
}

fn invalidate_lease_file_checked(lease_path: &Path) -> bool {
    if Lease::invalidate_file(lease_path).is_ok() {
        return true;
    }
    match fs::remove_file(lease_path) {
        Ok(()) => true,
        Err(err) if err.kind() == io::ErrorKind::NotFound => true,
        Err(_) => false,
    }
}

fn invalidate_lease_on_disk_once(
    root: &Path,
    session: &Path,
    initial_group: Uuid,
    failed_id: &str,
    clear_shared: bool,
) -> bool {
    let Ok(membership) = read_json_checked::<Membership>(&session.join("membership.json")) else {
        return false;
    };
    if !failed_id.is_empty()
        && membership
            .as_ref()
            .is_some_and(|m| m.lease_id.trim() != failed_id)
    {
        // Membership already rotated to a newer lease; never invalidate it.
        return true;
    }
    let group = membership.map(|m| m.group).unwrap_or(initial_group);
    let lease_path = group_dir(root, group).join("lease.json");
    let Ok(lease) = read_json_checked::<Lease>(&lease_path) else {
        return false;
    };
    if !failed_id.is_empty() && lease.as_ref().is_some_and(|l| l.id.trim() != failed_id) {
        return true;
    }
    let shared_ok = if clear_shared {
        clear_shared_group_checked(root, group)
    } else {
        true
    };
    let lease_ok = if lease.is_some() {
        invalidate_lease_file_checked(&lease_path)
    } else {
        true
    };
    shared_ok && lease_ok
}

fn run_disk_invalidation_with_retry(
    root: &Path,
    session: &Path,
    initial_group: Uuid,
    failed_lease_id: &str,
    clear_shared: bool,
) -> bool {
    const MAX_ATTEMPTS: usize = 3;
    const RETRY_BACKOFF: Duration = Duration::from_millis(15);

    let failed_id = failed_lease_id.trim();
    for attempt in 0..MAX_ATTEMPTS {
        let res = locked(root, || {
            Ok(invalidate_lease_on_disk_once(
                root,
                session,
                initial_group,
                failed_id,
                clear_shared,
            ))
        });
        if matches!(res, Ok(true)) {
            return true;
        }
        if attempt + 1 < MAX_ATTEMPTS {
            std::thread::sleep(RETRY_BACKOFF);
        }
    }
    // Never mutate shared.json or lease.json outside the runtime lock; propagate failure.
    false
}

fn lease_invalidator(root: PathBuf, session: PathBuf, initial_group: Uuid) -> LeaseInvalidator {
    Arc::new(move |failed_lease_id: &str| {
        run_disk_invalidation_with_retry(&root, &session, initial_group, failed_lease_id, true)
    })
}

fn pinned_ended_lease_invalidator(
    root: PathBuf,
    session: PathBuf,
    initial_group: Uuid,
) -> LeaseInvalidator {
    Arc::new(move |failed_lease_id: &str| {
        // Pinned sessions never own shared.json; invalidate only their private lease record.
        run_disk_invalidation_with_retry(&root, &session, initial_group, failed_lease_id, false)
    })
}

#[derive(Default)]
struct ActiveHeartbeatState {
    current: Option<(String, HeartbeatHandle)>,
    retired: Vec<HeartbeatHandle>,
    stopped: bool,
}

type ActiveHeartbeatSlot = Arc<std::sync::Mutex<ActiveHeartbeatState>>;

struct ActiveHeartbeat {
    slot: ActiveHeartbeatSlot,
}

impl ActiveHeartbeat {
    fn new(lease_id: String, initial: HeartbeatHandle) -> Self {
        Self {
            slot: Arc::new(std::sync::Mutex::new(ActiveHeartbeatState {
                current: Some((lease_id.trim().to_string(), initial)),
                retired: Vec::new(),
                stopped: false,
            })),
        }
    }

    fn slot(&self) -> ActiveHeartbeatSlot {
        Arc::clone(&self.slot)
    }

    fn stopper(&self) -> HeartbeatStopper {
        let slot = Arc::clone(&self.slot);
        Arc::new(move |ended_lease_id: &str| {
            let ended_id = ended_lease_id.trim();
            let mut guard = slot.lock().unwrap_or_else(|e| e.into_inner());
            if guard
                .current
                .as_ref()
                .is_some_and(|(active_id, _)| active_id.trim() == ended_id)
            {
                if let Some((_, hb)) = guard.current.take() {
                    hb.signal_stop();
                    guard.retired.push(hb);
                }
            }
        })
    }

    fn stop(&self) {
        let (current, retired) = {
            let mut guard = self.slot.lock().unwrap_or_else(|e| e.into_inner());
            guard.stopped = true;
            (
                guard.current.take().map(|(_, hb)| hb),
                std::mem::take(&mut guard.retired),
            )
        };
        if let Some(mut hb) = current {
            hb.stop();
        }
        for mut hb in retired {
            hb.stop();
        }
    }
}

impl Drop for ActiveHeartbeat {
    fn drop(&mut self) {
        self.stop();
    }
}

fn replace_active_heartbeat(slot: &ActiveHeartbeatSlot, lease_id: String, next: HeartbeatHandle) {
    let to_stop = {
        let mut guard = slot.lock().unwrap_or_else(|e| e.into_inner());
        if guard.stopped {
            Some(next)
        } else {
            guard
                .current
                .replace((lease_id.trim().to_string(), next))
                .map(|(_, old)| old)
        }
    };
    if let Some(mut hb) = to_stop {
        hb.stop();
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
    record_herdr_pane: bool,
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
                let lease = match Lease::from_reply(&reply, true) {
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
                &agy_pid_record(pid, &env, record_herdr_pane),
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
            replace_active_heartbeat(&active_beat, new_member.lease_id.clone(), next_hb);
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
            let accounts = match lookup.accounts {
                Some(accounts) => Some(accounts),
                None => fetch_agy_accounts_best_effort(cwd, env)?,
            };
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
            let mut lease = match Lease::from_reply(&reply, preferred.is_none()) {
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
    if let Some(mut lease) = read_json::<Lease>(path).filter(|lease| lease.id.trim() == id.trim()) {
        let rotated = lease.refresh(beat);
        let _ = write_json(path, &lease);
        return rotated;
    }
    false
}

fn agy_heartbeat_interval_ms(env: &BTreeMap<String, String>) -> u64 {
    let is_loopback_accounts = pdd_infra::http::validate_cloud_accounts_endpoint(
        &crate::cloud::client::resolve_cloud_accounts_raw_url(env),
    )
    .is_ok_and(|ep| ep.is_loopback);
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

pub(crate) fn apply_agy_heartbeat_invalidation(
    root: &Path,
    group: Uuid,
    lease_path: &Path,
    id: &str,
) -> bool {
    if read_json::<Lease>(lease_path).is_some_and(|lease| lease.id.trim() == id.trim()) {
        clear_shared_group(root, group);
        let _ = Lease::invalidate_file(lease_path);
        return true;
    }
    false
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
    HeartbeatHandle::start_for_current_lease(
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
            if apply_agy_heartbeat_invalidation(&invalid_root, group, &invalid_path, id) {
                invalid_dedupe.purge(PurgeReason::LeaseInvalidated);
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
        let mut cleanup_env = env.clone();
        super::session::remove_herdr_pane_env(&mut cleanup_env);
        command
            .args([CLEANUP_FLAG, session_id])
            .current_dir(cwd)
            .env_clear()
            .envs(&cleanup_env)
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
    let invalidate_ended = invalidate.clone().or_else(|| {
        Some(pinned_ended_lease_invalidator(
            root.clone(),
            session.clone(),
            member.group,
        ))
    });
    let requested_pool = Some(
        requested_group
            .unwrap_or(AgyModelGroup::Gemini)
            .requested_pool()
            .to_string(),
    );
    // Declared before `proxy` so on any early return `proxy` drops (stopping reacquire)
    // before `active_beat` stops the active HeartbeatHandle.
    let dedupe = Arc::new(DedupeCache::new());
    let active_beat = ActiveHeartbeat::new(
        member.lease_id.clone(),
        heartbeat(&root, &member, cwd, env, Arc::clone(&dedupe)),
    );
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
            report_herdr_resume,
        )
    });
    let hooks = SessionProxyHooks {
        invalidate_lease: invalidate,
        invalidate_ended_lease: invalidate_ended,
        reacquire_lease: reacquire,
        stop_heartbeat: Some(active_beat.stopper()),
        notice_sink: None,
    };
    let proxy = lease.start_proxy(&session, hooks, direct_upstream, upstream_proxy, dedupe)?;
    let mut child_env = profile.child_env(env);
    if !report_herdr_resume {
        super::session::remove_herdr_reporting_env(&mut child_env);
    }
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
                use super::agy_profile::MergeResumeOutcome;
                use std::time::Instant;
                const MAX_LIVE_RETRIES: u32 = 6;
                const EXIT_RETRY_BURST: u32 = 4;
                let mut previous = previous;
                let mut reported_latest = previous.clone();
                let mut last_reported_id: Option<String> = None;
                let mut pending_preferred_report = false;
                let mut pending_latest: Option<BTreeMap<String, String>> = None;
                let mut retry_attempts: u32 = 0;
                let mut next_retry_at: Option<Instant> = None;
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
                        if latest != reported_latest {
                            if let Some(new_id) = changed_workspace_conversation(
                                &reported_latest,
                                &latest,
                                workspace_keys,
                            ) {
                                super::herdr_socket::report_resume(env, "agy", new_id);
                                last_reported_id = Some(new_id.to_string());
                                pending_preferred_report = true;
                            }
                            reported_latest = latest.clone();
                        }
                        if latest != previous || pending_preferred_report {
                            if pending_latest.as_ref() != Some(&latest) {
                                retry_attempts = 0;
                                next_retry_at = None;
                            }
                            pending_latest = Some(latest);
                        } else {
                            pending_latest = None;
                            retry_attempts = 0;
                            next_retry_at = None;
                        }
                    }
                    let should_attempt = pending_latest.is_some()
                        && (done
                            || (retry_attempts < MAX_LIVE_RETRIES
                                && next_retry_at.is_none_or(|t| Instant::now() >= t)));
                    if should_attempt {
                        if let Some(latest) = pending_latest.as_ref() {
                            let preferred = pending_preferred_report
                                .then_some(last_reported_id.as_deref())
                                .flatten();
                            let burst = if done { EXIT_RETRY_BURST + 1 } else { 1 };
                            let mut outcome = MergeResumeOutcome::Retryable;
                            for step in 0..burst {
                                outcome = locked(root, || {
                                    profile
                                        .merge_resume_index_with_aliases(
                                            &previous,
                                            latest,
                                            workspace_keys,
                                            preferred,
                                            &mut expected_personal,
                                        )
                                        .map_err(io_error)
                                })?;
                                if outcome != MergeResumeOutcome::Retryable || step + 1 == burst {
                                    break;
                                }
                                std::thread::sleep(Duration::from_millis(50));
                            }
                            match outcome {
                                MergeResumeOutcome::Applied | MergeResumeOutcome::PermanentSkip => {
                                    previous = latest.clone();
                                    pending_preferred_report = false;
                                    pending_latest = None;
                                    retry_attempts = 0;
                                    next_retry_at = None;
                                }
                                MergeResumeOutcome::Retryable => {
                                    retry_attempts = retry_attempts.saturating_add(1);
                                    let backoff_ms =
                                        200u64 << retry_attempts.saturating_sub(1).min(4);
                                    next_retry_at =
                                        Some(Instant::now() + Duration::from_millis(backoff_ms));
                                }
                            }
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
    // `last_conversations.json` stays private to `write_back()` and is merged solely by the
    // interactive watcher above, so ephemeral runs never modify personal `last_conversations.json`.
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
            let mut passthrough_env = strip_pdd_env(env);
            super::session::remove_herdr_reporting_env(&mut passthrough_env);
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
            let _ = writeln!(stderr, "pdd-agy: {}", error.redacted_message());
            error.exit_code()
        }
    }
}

#[cfg(all(test, unix))]
mod startup_gc_tests;

#[cfg(test)]
mod session_end_callback_tests {
    use super::*;

    fn sample_lease(id: &str) -> Lease {
        Lease {
            id: id.to_string(),
            route: Url::parse("http://127.0.0.1:9999/v1/agy-gateway/lse_pad").unwrap(),
            grant: "pddg_pad".to_string(),
            email: "pad@example.invalid".to_string(),
            account_id: "acc_pad".to_string(),
            label: "pool-pad".to_string(),
            is_owner: Some(true),
            owner_login: None,
            invalidated: false,
            auto_rotate: Some(true),
            expires_at: "2099-01-01T00:00:00Z".to_string(),
            last_heartbeat_at: "2026-12-26T00:00:00Z".to_string(),
            cached_pool_state: None,
        }
    }

    #[test]
    fn production_invalidators_and_heartbeat_stopper_normalize_padded_lease_ids() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("rt");
        let session = tmp.path().join("sess");
        fs::create_dir_all(&root).unwrap();
        fs::create_dir_all(&session).unwrap();

        // 1. Unpinned lease_invalidator matches trimmed proxy ID against padded stored IDs.
        let group = Uuid::new_v4();
        let gdir = group_dir(&root, group);
        fs::create_dir_all(&gdir).unwrap();
        let lease_path = gdir.join("lease.json");
        write_json(&lease_path, &sample_lease("  lse_pad_1  ")).unwrap();
        write_json(
            &session.join("membership.json"),
            &Membership {
                group,
                lease_id: "  lse_pad_1  ".to_string(),
                pid: std::process::id(),
            },
        )
        .unwrap();
        write_json(&root.join("shared.json"), &SharedGroup { group }).unwrap();

        let inv = lease_invalidator(root.clone(), session.clone(), group);
        assert!(inv("lse_pad_1"));
        assert!(
            !root.join("shared.json").exists(),
            "shared.json must be cleared when trimmed ID matches padded stored ID"
        );
        assert!(
            read_json::<Lease>(&lease_path).unwrap().invalidated,
            "lease.json must be invalidated when trimmed ID matches padded stored ID"
        );

        // 2. Pinned invalidator invalidates private lease.json while leaving shared.json untouched.
        let other_group = Uuid::new_v4();
        write_json(
            &root.join("shared.json"),
            &SharedGroup { group: other_group },
        )
        .unwrap();
        let pinned_group = Uuid::new_v4();
        let pdir = group_dir(&root, pinned_group);
        fs::create_dir_all(&pdir).unwrap();
        let pinned_lease_path = pdir.join("lease.json");
        write_json(&pinned_lease_path, &sample_lease("  lse_pad_2  ")).unwrap();
        let pinned_session = tmp.path().join("pinned-sess");
        fs::create_dir_all(&pinned_session).unwrap();
        write_json(
            &pinned_session.join("membership.json"),
            &Membership {
                group: pinned_group,
                lease_id: "  lse_pad_2  ".to_string(),
                pid: std::process::id(),
            },
        )
        .unwrap();

        let pin_inv = pinned_ended_lease_invalidator(root.clone(), pinned_session, pinned_group);
        assert!(pin_inv("lse_pad_2"));
        assert!(
            read_json::<Lease>(&pinned_lease_path).unwrap().invalidated,
            "pinned private lease.json must be invalidated on trimmed match"
        );
        assert_eq!(
            read_json::<SharedGroup>(&root.join("shared.json"))
                .unwrap()
                .group,
            other_group,
            "pinned invalidator must leave unrelated shared.json untouched"
        );

        // 3. ActiveHeartbeat::stopper stops a heartbeat registered with a whitespace-padded lease_id.
        let hb_member = Membership {
            group: pinned_group,
            lease_id: "  lse_pad_hb  ".to_string(),
            pid: std::process::id(),
        };
        let mut env = BTreeMap::new();
        env.insert("PDD_AGY_HEARTBEAT_INTERVAL_MS".into(), "60000".into());
        let hb = heartbeat(
            &root,
            &hb_member,
            tmp.path(),
            &env,
            Arc::new(DedupeCache::new()),
        );
        let active = ActiveHeartbeat::new("  lse_pad_hb  ".to_string(), hb);
        let stopper = active.stopper();
        assert!(active.slot.lock().unwrap().current.is_some());
        stopper("lse_pad_hb");
        assert!(
            active.slot.lock().unwrap().current.is_none(),
            "heartbeat stopper must match trimmed proxy ID against padded stored active_id"
        );
        assert_eq!(active.slot.lock().unwrap().retired.len(), 1);
    }

    #[cfg(unix)]
    #[test]
    fn lease_invalidators_return_false_when_lock_and_files_cannot_be_modified() {
        use std::os::unix::fs::PermissionsExt;

        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("agy-rt-ro");
        let session = tmp.path().join("sess-ro");
        fs::create_dir_all(&root).unwrap();
        fs::create_dir_all(&session).unwrap();

        let group = Uuid::new_v4();
        let gdir = group_dir(&root, group);
        fs::create_dir_all(&gdir).unwrap();
        let lease_path = gdir.join("lease.json");
        write_json(&lease_path, &sample_lease("lse_ro_1")).unwrap();
        write_json(
            &session.join("membership.json"),
            &Membership {
                group,
                lease_id: "lse_ro_1".to_string(),
                pid: std::process::id(),
            },
        )
        .unwrap();
        write_json(&root.join("shared.json"), &SharedGroup { group }).unwrap();

        // Make ONLY runtime root read-only so runtime lock acquisition fails while `gdir` remains
        // writable: invalidator MUST NOT touch `lease.json` outside the lock and must return false!
        fs::set_permissions(&root, fs::Permissions::from_mode(0o500)).unwrap();

        let inv = lease_invalidator(root.clone(), session.clone(), group);
        let ok_ro = inv("lse_ro_1");

        fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).unwrap();

        if unsafe { libc::geteuid() } != 0 {
            assert!(
                !ok_ro,
                "lease_invalidator must propagate false when runtime lock cannot be acquired"
            );
            assert!(
                root.join("shared.json").exists(),
                "shared.json must not be modified outside the runtime lock"
            );
            assert!(
                !read_json::<Lease>(&lease_path).unwrap().invalidated,
                "lease.json must not be modified outside the runtime lock"
            );
        }

        // Corrupt membership.json must fail closed (`false`) instead of falling back to initial_group.
        fs::write(session.join("membership.json"), "{not-valid-json").unwrap();
        assert!(
            !inv("lse_ro_1"),
            "corrupt membership.json must return false rather than falsely reporting success"
        );
        assert!(root.join("shared.json").exists());

        // Restore valid membership.json -> locked retry succeeds cleanly!
        write_json(
            &session.join("membership.json"),
            &Membership {
                group,
                lease_id: "lse_ro_1".to_string(),
                pid: std::process::id(),
            },
        )
        .unwrap();
        assert!(inv("lse_ro_1"));
        assert!(!root.join("shared.json").exists());
        assert!(read_json::<Lease>(&lease_path).unwrap().invalidated);
    }
}
