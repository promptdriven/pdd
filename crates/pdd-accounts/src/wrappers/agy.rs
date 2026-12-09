// Prompt: prompts/cli/pdd-agy.prompt.md

use super::agy_profile::{Profile, TOKEN_PATH};
use super::agy_proxy::{LeaseInvalidator, SessionProxy, PLACEHOLDER};
use super::agy_selection::{
    extract_group_quota, format_gemini_fallback_notice, format_pinned_depleted_warning,
    parse_requested_model_group, select_agy_candidate, shared_lease_decision, AgyModelGroup,
    SharedLeaseDisposition,
};
use super::session::{
    assert_safe_runtime_dir, parse_wrapper_leading_args, spawn_session_binary, sweep_live_pids,
    HeartbeatConfig, HeartbeatHandle, WrapperInvocation, WrapperSignalGuard,
    DEFAULT_HEARTBEAT_INTERVAL_MS, MIN_REUSABLE_LEASE_REMAINING_MS,
};
use crate::cloud::client::{heartbeat_cloud_lease, list_cloud_accounts, release_cloud_lease};
use crate::cloud::state::read_cloud_accounts_state;
use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
use crate::core::types::{
    iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError,
};
use crate::leases::{lease_cloud_account, LeaseRequest};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, read_json_object_quiet, resolve_absolute, resolve_pdd_state_base,
    unlink_quiet, write_atomic_private,
};
use pdd_infra::redact::{redact_secrets, remember_secret};
use pdd_infra::subprocess::{default_is_pid_alive, signal_to_exit_code};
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

fn find_account_summary<'a>(accounts: &'a [Value], id: &str, label: &str) -> Option<&'a Value> {
    accounts.iter().find(|acc| {
        acc["provider"] == "agy"
            && ((!id.is_empty() && acc["account_id"].as_str() == Some(id))
                || (!label.is_empty() && acc["label"].as_str() == Some(label)))
    })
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

fn join(
    root: &Path,
    session: &Path,
    preferred: Option<&str>,
    requested: Option<AgyModelGroup>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(Membership, Lease, Option<String>), CloudAccountsError> {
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
        let mut notice: Option<String> = None;
        let (group, lease, created) = if let Some((group, lease)) = lookup.reusable {
            if requested.is_none() {
                if let Some(accounts) = lookup.accounts.as_deref() {
                    let plan = select_agy_candidate(accounts, None, pinned_default_id.as_deref());
                    if plan.used_gemini_fallback {
                        let summary =
                            find_account_summary(accounts, &lease.account_id, &lease.label);
                        let label = if !lease.label.is_empty() {
                            lease.label.as_str()
                        } else {
                            summary
                                .and_then(|a| a["label"].as_str())
                                .unwrap_or(&lease.account_id)
                        };
                        let pct = summary.and_then(|a| {
                            extract_group_quota(a, AgyModelGroup::ClaudeGpt).effective_left_pct()
                        });
                        notice = Some(format_gemini_fallback_notice(label, pct));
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
            let (reply, used_gemini_fallback) = if let Some(preferred_label) = preferred {
                let mut request = LeaseRequest::for_provider("agy");
                request.holder_id = &holder;
                request.auto_rotate = Some(false);
                request.preferred_label = Some(preferred_label);
                request.model_group = requested.map(AgyModelGroup::as_str);
                request.allow_cooling = true;
                request.update_state = false;
                (lease_cloud_account(&request, cwd, env)?, false)
            } else {
                let plan = accounts.as_deref().map(|list| {
                    select_agy_candidate(list, requested, pinned_default_id.as_deref())
                });
                let primary_model_group = plan
                    .as_ref()
                    .map(|p| p.model_group)
                    .or(requested)
                    .unwrap_or(AgyModelGroup::Gemini);
                let mut request = LeaseRequest::for_provider("agy");
                request.holder_id = &holder;
                request.auto_rotate = Some(true);
                request.preferred_label = None;
                request.model_group = Some(primary_model_group.as_str());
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
                            fb_req.model_group = p
                                .fallback_model_group
                                .map(AgyModelGroup::as_str)
                                .or(Some(primary_model_group.as_str()));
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
                .and_then(|list| find_account_summary(list, &lease.account_id, &lease.label))
                .or_else(|| reply.get("account").filter(|a| a.is_object()));
            if let Some(pinned_label) = preferred {
                let target_group = requested.unwrap_or(AgyModelGroup::Gemini);
                if let Some(acc) = summary {
                    let quota = extract_group_quota(acc, target_group);
                    if quota.is_depleted() {
                        let shown_label = if !lease.label.is_empty() {
                            lease.label.as_str()
                        } else {
                            pinned_label
                        };
                        notice = Some(format_pinned_depleted_warning(
                            shown_label,
                            target_group,
                            quota.effective_left_pct(),
                        ));
                    }
                }
            } else if used_gemini_fallback {
                let shown_label = if !lease.label.is_empty() {
                    lease.label.as_str()
                } else {
                    summary
                        .and_then(|a| a["label"].as_str())
                        .unwrap_or(&lease.account_id)
                };
                let pct = summary.and_then(|a| {
                    extract_group_quota(a, AgyModelGroup::ClaudeGpt).effective_left_pct()
                });
                notice = Some(format_gemini_fallback_notice(shown_label, pct));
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
        Ok((membership, lease, notice))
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
    let id = Uuid::new_v4();
    let session = root.join(format!("session-{id}"));
    create_private_dir_atomic(&session, false).map_err(io_error)?;
    let _cleanup =
        CleanupProcess::start(id, &root, &session, cwd, env, invocation).map_err(|error| {
            let _ = fs::remove_dir_all(&session);
            io_error(error)
        })?;

    let personal = env
        .get("HOME")
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .ok_or_else(|| io_error("Cannot locate your Antigravity home."))?;
    let home = session.join("home");
    let profile = Profile::stage(&cwd.join(personal), &home).map_err(io_error)?;
    let requested_group = parse_requested_model_group(parsed.rest_args());
    let (member, lease, notice) = join(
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

    let invalidate = parsed
        .preferred_account()
        .is_none()
        .then(|| lease_invalidator(root.clone(), member.group));
    let proxy =
        SessionProxy::start(&session, lease.route, lease.grant, invalidate).map_err(io_error)?;
    let mut child_env = profile.child_env(env);
    proxy.configure_child(&mut child_env);
    let command = env
        .get("PDD_AGY_BIN")
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or("agy");
    let mut beat = heartbeat(&root, &member, cwd, env);
    if let Some(signal) = signals.received_signal_name() {
        return Ok(signal_to_exit_code(signal));
    }
    let previous = profile
        .resume_index()
        .map_err(io_error)?
        .unwrap_or_default();
    let (result, resume_result) = std::thread::scope(|scope| {
        let (stop, wake) = mpsc::channel();
        let profile = &profile;
        let root = &root;
        let resume = scope.spawn(move || {
            let mut previous = previous;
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
        let result = spawn_session_binary(command, parsed.rest_args(), cwd, &child_env);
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
    beat.stop();
    if let Some(error) = result.spawn_error() {
        return Err(io_error(error).with_exit_code(result.exit_code()));
    }
    locked(&root, || profile.write_back().map_err(io_error))?;
    resume_result?;
    Ok(signals
        .received_signal_name()
        .map_or(result.exit_code(), signal_to_exit_code))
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
