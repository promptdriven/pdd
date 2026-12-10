// Prompt: prompts/cli/pdd-agy.prompt.md

use super::agy_profile::{Profile, ResumeIndex, TOKEN_PATH};
use super::agy_proxy::{LeaseInvalidator, ProxyQuotaSignal, SessionProxy, PLACEHOLDER};
use super::agy_selection::{
    build_agy_resume_args, compute_group_cooldown_until_ms, detect_model_group_in_text,
    extract_group_quota, format_gemini_fallback_notice, format_pinned_depleted_warning,
    inspect_agy_invocation, is_agy_quota_exhaustion_text, parse_requested_model_group,
    select_agy_candidate_with_cooling, select_agy_rotation_candidate,
    shared_lease_decision_with_cooling, should_report_account_wide_exhaustion, AgyModelGroup,
    GroupCoolingStore, SharedLeaseDisposition,
};
use super::session::{
    assert_safe_runtime_dir, is_safe_readable_dir, metadata_uid, parse_wrapper_leading_args,
    read_safe_json_regular_file, spawn_session_binary, sweep_live_pids, HeartbeatConfig,
    HeartbeatHandle, SpawnWrappedResult, WrapperInvocation, WrapperSignalGuard,
    DEFAULT_HEARTBEAT_INTERVAL_MS, MIN_REUSABLE_LEASE_REMAINING_MS,
};
use crate::cli::import_auth::strip_ansi_text;
use crate::cloud::classify::extract_rate_limit_report;
use crate::cloud::client::{
    heartbeat_cloud_lease, list_cloud_accounts, release_cloud_lease, report_cloud_account_usage,
};
use crate::cloud::state::{
    read_cloud_accounts_state, resolve_home_dir_opt, AgySessionMetadata, AGY_SESSION_METADATA_FILE,
};
use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
use crate::core::pty::{run_command_in_pty, PtyRunRequest};
use crate::core::types::{
    iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError,
};
use crate::leases::{lease_cloud_account, LeaseRequest};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, current_uid, read_json_object_quiet, resolve_absolute,
    resolve_pdd_state_base, unlink_quiet, write_atomic_private,
};
use pdd_infra::redact::{redact_secrets, remember_secret};
use pdd_infra::subprocess::{default_is_pid_alive, signal_to_exit_code};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, IsTerminal, Read, Write};
#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::time::Duration;
use url::Url;
use uuid::Uuid;

const CLEANUP_FLAG: &str = "--pdd-internal-agy-cleanup";
const LOCK_LABEL: &str = "pdd-agy runtime";
const GROUP_COOLING_FILE: &str = "group-cooling.json";
const REUSE_PROBE_TIMEOUT_MS: i64 = 2500;
const MAX_AGY_ROTATIONS: usize = 8;
const PTY_ROTATE_SETTLE_MS: u64 = 150;
const CAPTURE_TAIL_MAX_BYTES: usize = 16_384;

const HELP: &str = "\
pdd agy — Launch Antigravity CLI through your PDD Cloud account pool.

Usage:
  pdd agy [AGY_ARGS...]
  pdd agy --account <label> [AGY_ARGS...]
  pdd agy --pdd-help

Put --account <label> (or --account=<label>) before Antigravity flags such as
--conversation (for example: pdd agy --account <label> --conversation=ID).
The pdd-agy alias also works.

Enroll with pdd accounts add --provider agy or pdd accounts import --provider agy.
";

fn root(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_absolute(&resolve_pdd_state_base(env).join("agy-runtime"))
}

pub(crate) fn invalidate_shared_agy_lease(env: &BTreeMap<String, String>) {
    let root = root(env);
    // A launch holding the lock may still be waiting to publish the pointer.
    if fs::symlink_metadata(&root).is_ok()
        && assert_safe_runtime_dir(&root, true, None, LOCK_LABEL).is_ok()
    {
        let _ = locked(&root, || {
            unlink_quiet(&root.join("shared.json"));
            Ok(())
        });
    }
}

pub(crate) fn invalidate_shared_agy_lease_if_agy(provider: &str, env: &BTreeMap<String, String>) {
    if provider == "agy" {
        invalidate_shared_agy_lease(env);
    }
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
    invalidated: bool,
    expires_at: String,
    last_heartbeat_at: String,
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
            invalidated: false,
            expires_at: expires_at.into(),
            last_heartbeat_at: iso_from_epoch_ms(now_epoch_ms()),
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
        cooling_store: &GroupCoolingStore,
        cwd: &Path,
        env: &BTreeMap<String, String>,
    ) -> (SharedLeaseDisposition, Option<Vec<Value>>) {
        let (disposition, accounts) =
            self.validate_for_reuse(requested, pinned_default_id, cooling_store, cwd, env);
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

    fn refresh(&mut self, beat: &Value) {
        if let Some(expiry) = beat["expires_at"].as_str() {
            self.expires_at = expiry.into();
        }
        if let Some(id) = beat["account_id"].as_str().filter(|id| !id.is_empty()) {
            self.account_id = id.into();
        }
        self.last_heartbeat_at = iso_from_epoch_ms(now_epoch_ms());
    }

    fn validate_for_reuse(
        &mut self,
        requested: Option<AgyModelGroup>,
        pinned_default_id: Option<&str>,
        cooling_store: &GroupCoolingStore,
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
                Some(accounts) => {
                    let cooling =
                        cooling_store.active_cooling_pairs(Some(accounts), now_epoch_ms());
                    (
                        shared_lease_decision_with_cooling(
                            &self.account_id,
                            accounts,
                            requested,
                            pinned_default_id,
                            &cooling,
                        ),
                        Some(accounts.clone()),
                    )
                }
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

fn normalize_route(url: &str, id: &str) -> Option<Url> {
    let mut url = Url::parse(url).ok()?;
    let loopback = url
        .host_str()
        .is_some_and(|h| matches!(h, "localhost" | "127.0.0.1" | "[::1]"));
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

fn read_group_cooling_store(root: &Path) -> GroupCoolingStore {
    read_json::<GroupCoolingStore>(&root.join(GROUP_COOLING_FILE)).unwrap_or_default()
}

fn record_model_group_cooling(
    root: &Path,
    account_id: &str,
    group: AgyModelGroup,
    reason: &str,
    account_summary: Option<&Value>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) {
    if account_id.is_empty() {
        return;
    }
    let now_ms = now_epoch_ms();
    let until_ms = compute_group_cooldown_until_ms(reason, account_summary, group, now_ms);
    let clean_reason = redact_secrets(reason, &[]);
    let should_report_cloud = locked(root, || {
        let mut store = read_group_cooling_store(root);
        store.record(account_id, group, now_ms, until_ms, &clean_reason);
        let _ = write_json(&root.join(GROUP_COOLING_FILE), &store);
        let active_cooling =
            store.active_cooling_pairs(account_summary.map(std::slice::from_ref), now_ms);
        Ok(should_report_account_wide_exhaustion(
            account_summary,
            group,
            &active_cooling,
        ))
    })
    .unwrap_or(false);
    if should_report_cloud {
        let report = extract_rate_limit_report(&clean_reason, account_summary, now_ms);
        let _ = report_cloud_account_usage(account_id, &report, cwd, env, 3500);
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
    cooling_store: &GroupCoolingStore,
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
    let (disposition, accounts) = lease.validate_or_invalidate(
        &lease_path,
        requested,
        pinned_default_id,
        cooling_store,
        cwd,
        env,
    );
    match disposition {
        SharedLeaseDisposition::Reuse => {
            if !has_live_pids() {
                return Ok(SharedLookup {
                    reusable: None,
                    preserve_shared: false,
                    accounts,
                });
            }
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

fn lease_invalidator(root: PathBuf, group: Uuid) -> LeaseInvalidator {
    let lease_path = group_dir(&root, group).join("lease.json");
    Arc::new(move || {
        let _ = locked(&root, || {
            clear_shared_group(&root, group);
            Lease::invalidate_file(&lease_path)
        });
    })
}

fn has_live_shared_group(root: &Path) -> bool {
    let Some(current) = read_json::<SharedGroup>(&root.join("shared.json")) else {
        return false;
    };
    let dir = group_dir(root, current.group);
    read_json::<Lease>(&dir.join("lease.json")).is_some_and(|lease| lease.reusable())
        && !sweep_live_pids(&dir.join("pids"), false, &default_is_pid_alive).is_empty()
}

fn pinned_default_agy_id(env: &BTreeMap<String, String>) -> Option<String> {
    read_cloud_accounts_state(env)
        .active_for("agy")
        .and_then(|entry| entry.get("account_id"))
        .and_then(Value::as_str)
        .filter(|id| !id.is_empty())
        .map(String::from)
}

fn join(
    root: &Path,
    session: &Path,
    preferred: Option<&str>,
    requested: Option<AgyModelGroup>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(Membership, Lease, Option<String>, AgyModelGroup), CloudAccountsError> {
    let pinned_default_id = pinned_default_agy_id(env);

    locked(root, || {
        let shared_path = root.join("shared.json");
        let cooling_store = read_group_cooling_store(root);
        let lookup = if preferred.is_none() {
            find_shared_lease(
                root,
                requested,
                pinned_default_id.as_deref(),
                &cooling_store,
                cwd,
                env,
            )?
        } else {
            SharedLookup {
                reusable: None,
                preserve_shared: false,
                accounts: None,
            }
        };
        let mut notice: Option<String> = None;
        let mut active_group = requested.unwrap_or(AgyModelGroup::Gemini);
        let (group, lease, created) = if let Some((group, lease)) = lookup.reusable {
            if requested.is_none() {
                if let Some(accounts) = lookup.accounts.as_deref() {
                    let cooling =
                        cooling_store.active_cooling_pairs(Some(accounts), now_epoch_ms());
                    let plan = select_agy_candidate_with_cooling(
                        accounts,
                        None,
                        pinned_default_id.as_deref(),
                        &cooling,
                    );
                    if plan.used_gemini_fallback {
                        active_group = AgyModelGroup::ClaudeGpt;
                        notice = Some(lease.gemini_fallback_notice(lease.summary(accounts)));
                    }
                }
            }
            (group, lease, false)
        } else {
            let accounts = lookup
                .accounts
                .or_else(|| fetch_agy_accounts_fail_open(cwd, env));
            let cooling = cooling_store.active_cooling_pairs(accounts.as_deref(), now_epoch_ms());
            let group = Uuid::new_v4();
            let holder = format!("pdd-agy-{group}");
            let (reply, used_gemini_fallback) = if let Some(preferred_label) = preferred {
                let mut request = LeaseRequest::for_provider("agy");
                request.holder_id = &holder;
                request.auto_rotate = Some(false);
                request.preferred_label = Some(preferred_label);
                request.allow_cooling = true;
                request.update_state = false;
                (lease_cloud_account(&request, cwd, env)?, false)
            } else {
                let plan = accounts.as_deref().map(|list| {
                    select_agy_candidate_with_cooling(
                        list,
                        requested,
                        pinned_default_id.as_deref(),
                        &cooling,
                    )
                });
                let mut request = LeaseRequest::for_provider("agy");
                request.holder_id = &holder;
                request.auto_rotate = Some(true);
                request.preferred_label = None;
                request.allow_cooling = false;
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
            let lease = match Lease::from_reply(&reply) {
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
                .or_else(|| reply.get("account").filter(|a| a.is_object()));
            if let Some(pinned_label) = preferred {
                let target_group = requested.unwrap_or(AgyModelGroup::Gemini);
                notice = lease.pinned_depleted_warning(summary, pinned_label, target_group);
            } else if used_gemini_fallback {
                active_group = AgyModelGroup::ClaudeGpt;
                notice = Some(lease.gemini_fallback_notice(summary));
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
        Ok((membership, lease, notice, active_group))
    })
}

fn leave_lease_group(
    root: &Path,
    session: &Path,
    member: &Membership,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) {
    let dir = group_dir(root, member.group);
    let revoke = locked(root, || {
        clear_shared_group(root, member.group);
        let _ = Lease::invalidate_file(&dir.join("lease.json"));
        let pids = dir.join("pids");
        unlink_quiet(&pids.join(member.pid.to_string()));
        unlink_quiet(&session.join("membership.json"));
        if !sweep_live_pids(&pids, false, &default_is_pid_alive).is_empty() {
            return Ok(false);
        }
        match fs::remove_dir_all(&dir) {
            Ok(()) => Ok(true),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(io_error(e)),
        }
    })
    .unwrap_or(false);
    if revoke {
        let _ = release_cloud_lease(&member.lease_id, cwd, env, 2500);
    }
}

enum RotationLeaseOutcome {
    Leased(Membership, Box<Lease>),
    Exhausted(String),
}

#[allow(clippy::too_many_arguments)]
fn join_for_rotation(
    root: &Path,
    session: &Path,
    target_group: AgyModelGroup,
    tried_ids: &[String],
    prefer_also_claude: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<RotationLeaseOutcome, CloudAccountsError> {
    let pinned_default_id = pinned_default_agy_id(env);
    locked(root, || {
        let accounts = fetch_agy_accounts_fail_open(cwd, env);
        let cooling_store = read_group_cooling_store(root);
        let cooling = cooling_store.active_cooling_pairs(accounts.as_deref(), now_epoch_ms());

        let plan = if let Some(list) = accounts.as_deref() {
            match select_agy_rotation_candidate(
                list,
                target_group,
                tried_ids,
                &cooling,
                pinned_default_id.as_deref(),
                prefer_also_claude,
            ) {
                Some(plan) => Some(plan),
                None => {
                    return Ok(RotationLeaseOutcome::Exhausted(format!(
                        "no other ready Antigravity seat has {} quota available.",
                        target_group.display_name()
                    )));
                }
            }
        } else {
            None
        };

        let group = Uuid::new_v4();
        let holder = format!("pdd-agy-{group}");
        let mut request = LeaseRequest::for_provider("agy");
        request.holder_id = &holder;
        request.auto_rotate = Some(true);
        request.preferred_label = None;
        request.allow_cooling = false;
        request.update_state = false;
        if let Some(ref p) = plan {
            request.current_account_id = Some(p.preferred_account_id.as_deref());
            request.skip_account_ids = &p.skip_account_ids;
        } else {
            request.current_account_id = Some(None);
            request.skip_account_ids = tried_ids;
        }

        let mut reply = match lease_cloud_account(&request, cwd, env) {
            Ok(reply) => reply,
            Err(err) => {
                return Ok(RotationLeaseOutcome::Exhausted(format!(
                    "could not lease another Antigravity seat ({}).",
                    redact_secrets(err.message(), &[])
                )));
            }
        };
        if reply["state"] != "leased" {
            if let Some(ref p) = plan {
                if let Some(ref fallback_skips) = p.fallback_skip_account_ids {
                    let mut fb_req = LeaseRequest::for_provider("agy");
                    fb_req.holder_id = &holder;
                    fb_req.auto_rotate = Some(true);
                    fb_req.current_account_id = Some(None);
                    fb_req.skip_account_ids = fallback_skips;
                    fb_req.allow_cooling = false;
                    fb_req.update_state = false;
                    if let Ok(fb_reply) = lease_cloud_account(&fb_req, cwd, env) {
                        if fb_reply["state"] == "leased" {
                            reply = fb_reply;
                        }
                    }
                }
            }
        }

        if reply["state"] != "leased" {
            let msg = if reply["state"] == "all_cooling" {
                let wake = reply
                    .get("wake_at")
                    .and_then(Value::as_str)
                    .map(|w| format!(" until {w}"))
                    .unwrap_or_default();
                format!(
                    "all Antigravity seats are cooling for {}{wake}.",
                    target_group.display_name()
                )
            } else {
                format!(
                    "no other ready Antigravity seat has {} quota available.",
                    target_group.display_name()
                )
            };
            return Ok(RotationLeaseOutcome::Exhausted(msg));
        }

        let lease = match Lease::from_reply(&reply) {
            Ok(lease) => lease,
            Err(_) => {
                if let Some(id) = reply
                    .pointer("/lease/lease_id")
                    .and_then(Value::as_str)
                    .filter(|id| valid_lease_id(id))
                {
                    let _ = release_cloud_lease(id, cwd, env, 2500);
                }
                return Ok(RotationLeaseOutcome::Exhausted(
                    "PDD Cloud returned an invalid replacement agy lease.".to_string(),
                ));
            }
        };

        if !lease.account_id.is_empty() && tried_ids.iter().any(|id| id == &lease.account_id) {
            let _ = release_cloud_lease(&lease.id, cwd, env, 2500);
            return Ok(RotationLeaseOutcome::Exhausted(format!(
                "no other ready Antigravity seat has {} quota available.",
                target_group.display_name()
            )));
        }

        let dir = group_dir(root, group);
        let pid = std::process::id();
        let membership = Membership {
            group,
            lease_id: lease.id.clone(),
            pid,
        };
        let preserve_existing_shared = has_live_shared_group(root);
        let staged = (|| {
            create_private_dir_atomic(&dir, false).map_err(io_error)?;
            write_json(&session.join("membership.json"), &membership)?;
            write_json(&dir.join("lease.json"), &lease)?;
            write_json(
                &dir.join("pids").join(pid.to_string()),
                &json!({ "pid": pid }),
            )?;
            if !preserve_existing_shared {
                write_json(&root.join("shared.json"), &SharedGroup { group })?;
            }
            Ok(())
        })();
        if let Err(error) = staged {
            let _ = fs::remove_dir_all(&dir);
            let _ = release_cloud_lease(&lease.id, cwd, env, 2500);
            unlink_quiet(&session.join("membership.json"));
            return Err(error);
        }
        Ok(RotationLeaseOutcome::Leased(membership, Box::new(lease)))
    })
}

fn clean(
    root: &Path,
    session: &Path,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(), CloudAccountsError> {
    let member = read_json::<Membership>(&session.join("membership.json"));
    // Remove the private profile and CA before attempting a network release.
    match fs::remove_dir_all(session) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(io_error(e)),
    }
    let Some(member) = member else { return Ok(()) };
    let dir = group_dir(root, member.group);
    let revoke = locked(root, || {
        let pids = dir.join("pids");
        unlink_quiet(&pids.join(member.pid.to_string()));
        if !sweep_live_pids(&pids, false, &default_is_pid_alive).is_empty() {
            return Ok(false);
        }
        clear_shared_group(root, member.group);
        // A different cleanup process might already have removed the group.
        match fs::remove_dir_all(&dir) {
            Ok(()) => Ok(true),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(io_error(e)),
        }
    })?;
    if revoke {
        release_cloud_lease(&member.lease_id, cwd, env, 2500)?;
    }
    Ok(())
}

fn heartbeat(
    root: &Path,
    member: &Membership,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> HeartbeatHandle {
    let group = member.group;
    let lease_path = group_dir(root, group).join("lease.json");
    let refresh_path = lease_path.clone();
    let invalid_path = lease_path.clone();
    let invalid_root = root.to_path_buf();
    HeartbeatHandle::start(
        HeartbeatConfig {
            initial_lease_id: member.lease_id.clone(),
            lease_path,
            runtime_dir: root.to_path_buf(),
            shared: true,
            lock_name: ".lock".into(),
            lock_label: LOCK_LABEL.into(),
            timeout_code: "runtime_lock_timeout".into(),
            interval_ms: DEFAULT_HEARTBEAT_INTERVAL_MS,
            min_spacing_ratio: 0.6,
            jitter_cap_ms: 30_000,
            jitter_ratio: 0.15,
            heartbeat_timeout_ms: 5000,
            cwd: cwd.into(),
            env: env.clone(),
        },
        move |id, beat| {
            if let Some(mut lease) =
                read_json::<Lease>(&refresh_path).filter(|lease| lease.id == id)
            {
                lease.refresh(beat);
                let _ = write_json(&refresh_path, &lease);
            }
        },
        move |id| {
            if read_json::<Lease>(&invalid_path).is_some_and(|lease| lease.id == id) {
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
        id: Uuid,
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
            .args([CLEANUP_FLAG, &id.to_string()])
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

/// Caller must hold the runtime lock on `root`.
fn sweep_orphaned_runtime_dirs(
    root: &Path,
    current_session_name: Option<&str>,
    is_pid_alive: &dyn Fn(u32) -> bool,
) {
    let expected_uid = Some(current_uid());
    if !is_safe_readable_dir(root, expected_uid) {
        return;
    }
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let path = root.join(&name);
        if let Some(suffix) = name.strip_prefix("session-") {
            if Uuid::parse_str(suffix).is_err() || current_session_name == Some(name.as_str()) {
                continue;
            }
            if !is_safe_readable_dir(&path, expected_uid) {
                continue;
            }
            let mut pids = Vec::with_capacity(2);
            if let Some(pid) =
                extract_pid_from_json_file(&path.join(AGY_SESSION_METADATA_FILE), expected_uid)
            {
                pids.push(pid);
            }
            if let Some(pid) =
                extract_pid_from_json_file(&path.join("membership.json"), expected_uid)
            {
                pids.push(pid);
            }
            if !pids.is_empty() && !pids.iter().any(|&pid| is_pid_alive(pid)) {
                let _ = fs::remove_dir_all(&path);
            }
        } else if let Some(suffix) = name.strip_prefix("lease-") {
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

fn append_bounded_tail(buf: &mut String, text: &str) {
    if text.is_empty() {
        return;
    }
    buf.push_str(text);
    if buf.len() > CAPTURE_TAIL_MAX_BYTES {
        let mut cut = buf.len() - CAPTURE_TAIL_MAX_BYTES;
        while cut < buf.len() && !buf.is_char_boundary(cut) {
            cut += 1;
        }
        buf.drain(..cut);
    }
}

fn extract_matching_quota_line(text: &str) -> Option<String> {
    let clean = strip_ansi_text(text);
    clean
        .lines()
        .rev()
        .map(str::trim)
        .find(|line| !line.is_empty() && is_agy_quota_exhaustion_text(line))
        .map(|line| line.chars().take(240).collect())
}

fn write_placeholder_token(home: &Path, lease: &Lease) -> Result<(), CloudAccountsError> {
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
    )
}

fn detect_updated_conversation_id(
    before: &ResumeIndex,
    after: &ResumeIndex,
    cwd: &Path,
) -> Option<String> {
    let mut keys = Vec::new();
    keys.push(resolve_absolute(cwd).to_string_lossy().into_owned());
    if let Ok(canon) = fs::canonicalize(cwd) {
        let s = canon.to_string_lossy().into_owned();
        if !keys.contains(&s) {
            keys.push(s);
        }
    }
    for key in &keys {
        if let Some(after_id) = after.get(key).filter(|s| !s.is_empty()) {
            if before.get(key) != Some(after_id) {
                return Some(after_id.clone());
            }
        }
    }
    for (workspace, after_id) in after {
        if !after_id.is_empty() && before.get(workspace) != Some(after_id) {
            return Some(after_id.clone());
        }
    }
    None
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AgyRunMode {
    Passthrough,
    InteractivePty,
    NonInteractiveAutoRotate,
}

struct ChildTurnOutcome {
    exit_code: i32,
    spawn_error: Option<String>,
    aborted_by_parent_signal: Option<String>,
    text_quota_hit: bool,
    text_quota_reason: String,
}

impl From<SpawnWrappedResult> for ChildTurnOutcome {
    fn from(res: SpawnWrappedResult) -> Self {
        Self {
            exit_code: res.exit_code(),
            spawn_error: res.spawn_error().map(String::from),
            aborted_by_parent_signal: None,
            text_quota_hit: false,
            text_quota_reason: String::new(),
        }
    }
}

fn spawn_capturing_session_binary(
    command: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    signals: &WrapperSignalGuard,
) -> ChildTurnOutcome {
    let mut cmd = Command::new(command);
    cmd.args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    #[cfg(target_os = "linux")]
    {
        use std::os::unix::process::CommandExt;
        let parent_pid = std::process::id() as libc::pid_t;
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
            return ChildTurnOutcome {
                exit_code: code,
                spawn_error: Some(msg),
                aborted_by_parent_signal: None,
                text_quota_hit: false,
                text_quota_reason: String::new(),
            };
        }
    };

    let child_stdout = child.stdout.take();
    let child_stderr = child.stderr.take();
    let captured = Arc::new(Mutex::new(String::new()));

    let status = std::thread::scope(|scope| {
        let cap_out = Arc::clone(&captured);
        let out_thread = child_stdout.map(|mut reader| {
            scope.spawn(move || {
                let mut buf = [0u8; 8192];
                let mut out = io::stdout();
                while let Ok(n) = reader.read(&mut buf) {
                    if n == 0 {
                        break;
                    }
                    let slice = &buf[..n];
                    let _ = out.write_all(slice);
                    let _ = out.flush();
                    let clean = strip_ansi_text(&String::from_utf8_lossy(slice));
                    if let Ok(mut guard) = cap_out.lock() {
                        append_bounded_tail(&mut guard, &clean);
                    }
                }
            })
        });
        let cap_err = Arc::clone(&captured);
        let err_thread = child_stderr.map(|mut reader| {
            scope.spawn(move || {
                let mut buf = [0u8; 8192];
                let mut err = io::stderr();
                while let Ok(n) = reader.read(&mut buf) {
                    if n == 0 {
                        break;
                    }
                    let slice = &buf[..n];
                    let _ = err.write_all(slice);
                    let _ = err.flush();
                    let clean = strip_ansi_text(&String::from_utf8_lossy(slice));
                    if let Ok(mut guard) = cap_err.lock() {
                        append_bounded_tail(&mut guard, &clean);
                    }
                }
            })
        });

        let mut forwarded_sig: Option<&'static str> = None;
        let mut ticks = 0u32;
        let status = loop {
            if let Some(sig_name) = signals.received_signal_name() {
                if forwarded_sig != Some(sig_name) {
                    forwarded_sig = Some(sig_name);
                    #[cfg(unix)]
                    {
                        let sig_num = match sig_name {
                            "SIGINT" => libc::SIGINT,
                            "SIGTERM" => libc::SIGTERM,
                            "SIGHUP" => libc::SIGHUP,
                            _ => libc::SIGTERM,
                        };
                        let pid = child.id() as libc::pid_t;
                        if pid > 0 {
                            unsafe {
                                libc::kill(pid, sig_num);
                            }
                        }
                    }
                }
            }
            match child.try_wait() {
                Ok(Some(st)) => break Ok(st),
                Ok(None) => {
                    let sleep_ms = if ticks < 10 { 1 } else { 10 };
                    ticks = ticks.saturating_add(1);
                    std::thread::sleep(Duration::from_millis(sleep_ms));
                }
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(err) => break Err(err),
            }
        };

        if let Some(t) = out_thread {
            let _ = t.join();
        }
        if let Some(t) = err_thread {
            let _ = t.join();
        }
        status
    });

    let captured_text = captured.lock().map(|g| g.clone()).unwrap_or_default();
    let text_quota_reason = extract_matching_quota_line(&captured_text).unwrap_or_default();
    let text_quota_hit = !text_quota_reason.is_empty();

    match status {
        Ok(st) => {
            let exit_code = if let Some(c) = st.code() {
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
            };
            ChildTurnOutcome {
                exit_code,
                spawn_error: None,
                aborted_by_parent_signal: signals.received_signal_name().map(String::from),
                text_quota_hit,
                text_quota_reason,
            }
        }
        Err(err) => ChildTurnOutcome {
            exit_code: 1,
            spawn_error: Some(err.to_string()),
            aborted_by_parent_signal: signals.received_signal_name().map(String::from),
            text_quota_hit,
            text_quota_reason,
        },
    }
}

fn run_agy_turn_in_pty(
    command: &str,
    args: &[String],
    cwd: &Path,
    child_env: &BTreeMap<String, String>,
    proxy_quota_signal: &ProxyQuotaSignal,
) -> ChildTurnOutcome {
    let mut rolling_plain = String::new();
    let pty_quota_hit = AtomicBool::new(false);
    let mut pty_quota_reason = String::new();
    let pty_req = PtyRunRequest {
        command,
        args,
        cwd,
        env: child_env,
        forward_stdout: true,
        settle_ms: PTY_ROTATE_SETTLE_MS,
    };
    let result = run_command_in_pty(
        &pty_req,
        |chunk| {
            let clean = strip_ansi_text(&String::from_utf8_lossy(chunk));
            if !clean.is_empty() {
                append_bounded_tail(&mut rolling_plain, &clean);
                if !pty_quota_hit.load(Ordering::Relaxed) {
                    if let Some(matched) = extract_matching_quota_line(&rolling_plain) {
                        pty_quota_reason = matched;
                        pty_quota_hit.store(true, Ordering::SeqCst);
                    }
                }
            }
        },
        || pty_quota_hit.load(Ordering::SeqCst) || proxy_quota_signal.is_triggered(),
    );
    match result {
        Ok(out) => ChildTurnOutcome {
            exit_code: out.exit_code(),
            spawn_error: None,
            aborted_by_parent_signal: out.aborted_by_parent_signal().map(String::from),
            text_quota_hit: pty_quota_hit.load(Ordering::SeqCst),
            text_quota_reason: pty_quota_reason,
        },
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
            ChildTurnOutcome {
                exit_code: code,
                spawn_error: Some(msg),
                aborted_by_parent_signal: None,
                text_quota_hit: false,
                text_quota_reason: String::new(),
            }
        }
    }
}

fn run_session(
    parsed: super::session::ParsedLeadingArgs,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stderr: &mut impl Write,
    signals: &WrapperSignalGuard,
    invocation: WrapperInvocation,
) -> Result<i32, CloudAccountsError> {
    #[cfg(unix)]
    let _launcher = LauncherWatch::start(env).map_err(io_error)?;
    let root = root(env);
    assert_safe_runtime_dir(&root, true, None, LOCK_LABEL)?;
    let personal = resolve_home_dir_opt(env)
        .ok_or_else(|| io_error("Cannot locate your Antigravity home."))?;
    let personal_path = cwd.join(personal);
    create_private_dir_atomic(&personal_path, true).map_err(io_error)?;
    let canonical_personal = fs::canonicalize(&personal_path).map_err(io_error)?;

    let id = Uuid::new_v4();
    let session_name = format!("session-{id}");
    let session = root.join(&session_name);
    locked(&root, || {
        sweep_orphaned_runtime_dirs(&root, Some(&session_name), &default_is_pid_alive);
        create_private_dir_atomic(&session, false).map_err(io_error)?;
        let meta = AgySessionMetadata::new(&canonical_personal, std::process::id());
        if let Err(error) = write_json(&session.join(AGY_SESSION_METADATA_FILE), &meta) {
            let _ = fs::remove_dir_all(&session);
            return Err(error);
        }
        Ok(())
    })?;
    let _cleanup =
        CleanupProcess::start(id, &root, &session, cwd, env, invocation).map_err(|error| {
            let _ = fs::remove_dir_all(&session);
            io_error(error)
        })?;

    let home = session.join("home");
    let profile = Profile::stage(&canonical_personal, &home).map_err(io_error)?;
    let requested_group = parse_requested_model_group(parsed.rest_args());
    let agy_invocation = inspect_agy_invocation(parsed.rest_args());
    let is_pinned = parsed.preferred_account().is_some();
    let is_tty = io::stdin().is_terminal() && io::stdout().is_terminal();
    let run_mode = if is_pinned || agy_invocation.is_passthrough {
        AgyRunMode::Passthrough
    } else if !agy_invocation.is_print_mode && is_tty {
        AgyRunMode::InteractivePty
    } else {
        AgyRunMode::NonInteractiveAutoRotate
    };

    let (mut member, mut lease, notice, mut active_group) = join(
        &root,
        &session,
        parsed.preferred_account(),
        requested_group,
        cwd,
        env,
    )?;
    if let Some(message) = notice {
        let _ = writeln!(stderr, "{}", redact_secrets(&message, &[]));
    }
    if let Some(signal) = signals.received_signal_name() {
        return Ok(signal_to_exit_code(signal));
    }

    let command = env
        .get("PDD_AGY_BIN")
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or("agy");
    let mut current_args = parsed.rest_args().to_vec();
    let mut tried_account_ids: Vec<String> = Vec::new();
    let mut tracked_conversation_id = agy_invocation.explicit_conversation_id.clone();
    let mut ever_changed_resume_index = false;
    let mut final_exit_code = 0i32;

    for turn in 0..=MAX_AGY_ROTATIONS {
        write_placeholder_token(&home, &lease)?;

        let invalidate = (!is_pinned).then(|| lease_invalidator(root.clone(), member.group));
        let proxy_quota_signal = (!is_pinned).then(ProxyQuotaSignal::new);
        let proxy = SessionProxy::start(
            &session,
            lease.route.clone(),
            lease.grant.clone(),
            invalidate,
            proxy_quota_signal.clone(),
        )
        .map_err(io_error)?;
        let mut child_env = profile.child_env(env);
        proxy.configure_child(&mut child_env);
        let mut beat = heartbeat(&root, &member, cwd, env);
        if let Some(signal) = signals.received_signal_name() {
            drop(proxy);
            beat.stop();
            return Ok(signal_to_exit_code(signal));
        }

        let turn_resume_before = profile
            .resume_index()
            .map_err(io_error)?
            .unwrap_or_default();
        let (outcome, resume_result) = std::thread::scope(|scope| {
            let (stop, wake) = mpsc::channel();
            let profile = &profile;
            let root = &root;
            let resume_initial = turn_resume_before.clone();
            let resume = scope.spawn(move || {
                let mut previous = resume_initial;
                loop {
                    let done = !matches!(
                        wake.recv_timeout(Duration::from_millis(100)),
                        Err(mpsc::RecvTimeoutError::Timeout)
                    );
                    if let Some(latest) = profile.resume_index().map_err(io_error)? {
                        if latest != previous {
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
            let outcome = match run_mode {
                AgyRunMode::Passthrough => ChildTurnOutcome::from(spawn_session_binary(
                    command,
                    &current_args,
                    cwd,
                    &child_env,
                )),
                AgyRunMode::InteractivePty => run_agy_turn_in_pty(
                    command,
                    &current_args,
                    cwd,
                    &child_env,
                    proxy_quota_signal
                        .as_ref()
                        .expect("unpinned interactive session has quota signal"),
                ),
                AgyRunMode::NonInteractiveAutoRotate => {
                    spawn_capturing_session_binary(command, &current_args, cwd, &child_env, signals)
                }
            };
            let _ = stop.send(());
            (
                outcome,
                resume.join().unwrap_or_else(|_| {
                    Err(io_error(
                        "Antigravity resume index worker stopped unexpectedly.",
                    ))
                }),
            )
        });
        drop(proxy);
        beat.stop();

        if let Some(error) = outcome.spawn_error {
            return Err(io_error(error).with_exit_code(outcome.exit_code));
        }
        resume_result?;

        if let Some(sig) = outcome
            .aborted_by_parent_signal
            .as_deref()
            .or_else(|| signals.received_signal_name())
        {
            final_exit_code = signal_to_exit_code(sig);
            break;
        }

        let proxy_event = proxy_quota_signal
            .as_ref()
            .and_then(ProxyQuotaSignal::snapshot);
        let should_rotate = match run_mode {
            AgyRunMode::Passthrough => false,
            AgyRunMode::InteractivePty => outcome.text_quota_hit || proxy_event.is_some(),
            AgyRunMode::NonInteractiveAutoRotate => {
                outcome.exit_code != 0 && (outcome.text_quota_hit || proxy_event.is_some())
            }
        };

        if !should_rotate {
            final_exit_code = outcome.exit_code;
            break;
        }

        let turn_resume_after = profile
            .resume_index()
            .map_err(io_error)?
            .unwrap_or_default();
        if let Some(cid) =
            detect_updated_conversation_id(&turn_resume_before, &turn_resume_after, cwd)
        {
            tracked_conversation_id = Some(cid);
            ever_changed_resume_index = true;
        } else if turn_resume_after != turn_resume_before {
            ever_changed_resume_index = true;
        }

        let quota_reason = proxy_event
            .as_ref()
            .map(|e| e.reason.as_str())
            .filter(|r| !r.is_empty() && *r != "HTTP 429")
            .or_else(|| {
                (!outcome.text_quota_reason.is_empty())
                    .then_some(outcome.text_quota_reason.as_str())
            })
            .or_else(|| proxy_event.as_ref().map(|e| e.reason.as_str()))
            .unwrap_or("Individual quota reached")
            .to_string();
        let exhausted_group = proxy_event
            .as_ref()
            .and_then(|e| e.model_group)
            .or_else(|| detect_model_group_in_text(&quota_reason))
            .or(requested_group)
            .unwrap_or(active_group);
        active_group = exhausted_group;

        let prev_accounts = fetch_agy_accounts_fail_open(cwd, env);
        let prev_summary = prev_accounts
            .as_deref()
            .and_then(|list| lease.summary(list));
        let prev_label = lease.display_label(prev_summary, None).to_string();
        if !lease.account_id.is_empty() && !tried_account_ids.contains(&lease.account_id) {
            tried_account_ids.push(lease.account_id.clone());
        }
        record_model_group_cooling(
            &root,
            &lease.account_id,
            exhausted_group,
            &quota_reason,
            prev_summary,
            cwd,
            env,
        );
        leave_lease_group(&root, &session, &member, cwd, env);

        if turn >= MAX_AGY_ROTATIONS {
            let _ = writeln!(
                stderr,
                "pdd-agy: Reached maximum automatic Antigravity account rotations ({MAX_AGY_ROTATIONS}) for this session."
            );
            let _ = stderr.flush();
            final_exit_code = if outcome.exit_code != 0 {
                outcome.exit_code
            } else {
                1
            };
            break;
        }

        match join_for_rotation(
            &root,
            &session,
            exhausted_group,
            &tried_account_ids,
            requested_group.is_none(),
            cwd,
            env,
        )? {
            RotationLeaseOutcome::Leased(next_member, next_lease) => {
                let next_label = next_lease.display_label(None, None).to_string();
                let group_name = exhausted_group.display_name();
                let notice = match run_mode {
                    AgyRunMode::InteractivePty => format!(
                        "\npdd-agy: Quota reached on \"{prev_label}\" ({group_name}); rotating to \"{next_label}\" and resuming.\n"
                    ),
                    _ => format!(
                        "pdd-agy: Quota reached on \"{prev_label}\" ({group_name}); rotating to \"{next_label}\" and retrying.\n"
                    ),
                };
                let _ = stderr.write_all(redact_secrets(&notice, &[]).as_bytes());
                let _ = stderr.flush();

                member = next_member;
                lease = *next_lease;
                if run_mode == AgyRunMode::InteractivePty {
                    current_args = build_agy_resume_args(
                        parsed.rest_args(),
                        tracked_conversation_id.as_deref(),
                        agy_invocation.has_continue || ever_changed_resume_index,
                    );
                }
            }
            RotationLeaseOutcome::Exhausted(reason) => {
                let group_name = exhausted_group.display_name();
                let notice =
                    format!("pdd-agy: Quota reached on \"{prev_label}\" ({group_name}); {reason}");
                let _ = writeln!(stderr, "{}", redact_secrets(&notice, &[]));
                let _ = stderr.flush();
                final_exit_code = if outcome.exit_code != 0 {
                    outcome.exit_code
                } else {
                    1
                };
                break;
            }
        }
    }

    locked(&root, || profile.write_back().map_err(io_error))?;
    Ok(signals
        .received_signal_name()
        .map_or(final_exit_code, signal_to_exit_code))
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
            let Ok(id) = Uuid::parse_str(id) else {
                return 2;
            };
            let _ = io::stdin().read_to_end(&mut Vec::new());
            let root = root(env);
            return i32::from(clean(&root, &root.join(format!("session-{id}")), cwd, env).is_err());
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
        run_session(
            parsed,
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

        sweep_orphaned_runtime_dirs(&runtime, Some(&current_name), &|pid| pid == live_pid);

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
}
