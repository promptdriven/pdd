// Prompt: prompts/cli/login-pool.prompt.md

//! Layer 4: Cloud account leasing, pool login selection, and exhaustion/rotation reporting
//! matching `src/accounts/cloud-leases.mjs`.

use crate::cloud::classify::{
    classify_lease_failure_text, extract_error_account_id, extract_rate_limit_report,
    is_reauth_required_account, is_reauth_required_error, LeaseFailureKind,
};
use crate::cloud::client::{
    cloud_accounts_request, report_cloud_account_usage, resolve_machine_identity,
    CloudRequestOptions,
};
use crate::cloud::codex_limits::read_codex_usage_windows;
use crate::cloud::state::{
    mark_local_account_reauth_required, read_cloud_accounts_state, save_active_lease_metadata,
    write_cloud_accounts_state, CloudAccountsState, SaveLeaseMetadataOptions, StateUpdate,
};
use crate::config::step_overlay::{prepare_cloud_step_execution, PreparedCloudStep};
use crate::core::types::{
    config_var_for_kind, is_credit_or_reset_json, iso_from_epoch_ms, login_environment,
    now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError, LoginSpec, CLOUD_PROVIDERS,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreferredUnavailableFallback {
    pub label: String,
    pub reason: Option<String>,
}

/// Returns true when a Cloud Accounts lease reply explicitly grants a
/// paid extra-credits lease (`funding.tier == "paid_credits"` or
/// `billing_mode == "paid_credits"`).
pub fn is_paid_credits_lease_reply(reply: &Value) -> bool {
    let billing_mode = reply
        .get("billing_mode")
        .or_else(|| reply.pointer("/lease/billing_mode"))
        .and_then(Value::as_str);
    if billing_mode == Some("paid_credits") {
        return true;
    }
    let funding_tier = reply
        .pointer("/funding/tier")
        .or_else(|| reply.pointer("/lease/funding/tier"))
        .and_then(Value::as_str);
    funding_tier == Some("paid_credits")
}

/// Extract server-reported `preferred_unavailable_fallback` metadata from a
/// lease reply when a preferred account could not be leased and Cloud
/// auto-rotated to another seat.
pub fn extract_preferred_unavailable_fallback(
    reply: &Value,
) -> Option<PreferredUnavailableFallback> {
    let fb = reply
        .get("preferred_unavailable_fallback")
        .or_else(|| reply.pointer("/lease/preferred_unavailable_fallback"))
        .and_then(Value::as_object)?;
    let label = fb
        .get("label")
        .or_else(|| fb.get("account_id"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())?
        .to_string();
    let reason = fb
        .get("reason")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from);
    Some(PreferredUnavailableFallback { label, reason })
}

/// Format a sanitized single-line stderr notice for `preferred_unavailable_fallback`.
pub fn format_preferred_unavailable_fallback_notice(
    fallback: &PreferredUnavailableFallback,
    actual_label: Option<&str>,
) -> String {
    let pref = crate::core::types::sanitize_status_text(Some(&fallback.label));
    let pref = if pref.is_empty() { "?" } else { pref.as_str() };
    let reason_raw = fallback
        .reason
        .as_deref()
        .map(|r| crate::core::types::sanitize_status_text(Some(r)))
        .filter(|s| !s.is_empty());
    let reason_text = match reason_raw.as_deref() {
        Some("cooling") => "cooling".to_string(),
        Some("reauth_required") => "requiring sign-in".to_string(),
        Some(other) => other.replace('_', " "),
        None => "unavailable".to_string(),
    };
    let actual = crate::core::types::sanitize_status_text(actual_label);
    let msg = if actual.is_empty() {
        format!("Account \"{pref}\" is {reason_text}; auto-rotated to a ready seat.")
    } else {
        format!("Account \"{pref}\" is {reason_text}; auto-rotated to \"{actual}\".")
    };
    pdd_infra::redact::redact_secrets(&msg, &[])
}

/// Format a sanitized single-line stderr notice when a session launches on
/// extra credits (`paid_credits`).
pub fn format_paid_credits_launch_notice(actual_label: Option<&str>) -> String {
    let actual = crate::core::types::sanitize_status_text(actual_label);
    let label = if actual.is_empty() {
        "your account"
    } else {
        actual.as_str()
    };
    let msg = format!(
        "Using extra credits on \"{label}\" (will switch back to free quota automatically when available)."
    );
    pdd_infra::redact::redact_secrets(&msg, &[])
}

pub struct LeaseRequest<'a> {
    pub provider: &'a str,
    pub current_account_id: Option<Option<&'a str>>,
    pub preferred_label: Option<&'a str>,
    pub skip_account_ids: &'a [String],
    pub holder_id: &'a str,
    pub update_state: bool,
    pub auto_rotate: Option<bool>,
    pub allow_cooling: bool,
    pub allow_paid_credits: Option<bool>,
    pub requested_pool: Option<String>,
    pub previous_lease_id: Option<String>,
    pub timeout_ms: i64,
    pub max_retries: Option<usize>,
    pub now_ms: Option<i64>,
}

impl<'a> LeaseRequest<'a> {
    pub fn for_provider(provider: &'a str) -> Self {
        Self {
            provider,
            current_account_id: None,
            preferred_label: None,
            skip_account_ids: &[],
            holder_id: "pdd-step",
            update_state: true,
            auto_rotate: None,
            allow_cooling: false,
            allow_paid_credits: None,
            requested_pool: None,
            previous_lease_id: None,
            timeout_ms: 15_000,
            max_retries: None,
            now_ms: None,
        }
    }
    pub(crate) fn pinned(provider: &'a str, label: &'a str) -> Self {
        Self {
            current_account_id: Some(None),
            preferred_label: Some(label),
            auto_rotate: Some(false),
            allow_cooling: true,
            update_state: false,
            ..Self::for_provider(provider)
        }
    }
}

pub fn lease_cloud_account(
    req: &LeaseRequest<'_>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Value, CloudAccountsError> {
    let now_base = req.now_ms.unwrap_or_else(now_epoch_ms);
    let identity = resolve_machine_identity(env, None);
    let saved = read_cloud_accounts_state(env);
    let saved_active = saved.active_for(req.provider);
    let locally_revoked: Vec<String> = saved.reauth().keys().cloned().collect();

    let saved_active_id = saved_active
        .and_then(|a| a.get("account_id"))
        .and_then(Value::as_str);
    let saved_sticky_revoked = req.current_account_id.is_none()
        && saved_active_id.is_some_and(|id| {
            saved_active
                .and_then(|a| a.get("state"))
                .and_then(Value::as_str)
                == Some("reauth_required")
                || locally_revoked.iter().any(|r| r == id)
        });

    let mut active_sticky_id: Option<String> = match req.current_account_id {
        Some(explicit) => explicit.map(String::from),
        None => {
            if saved_sticky_revoked {
                None
            } else {
                saved_active_id.map(String::from)
            }
        }
    };

    let mut skip_set = BTreeSet::new();
    let mut skip: Vec<String> = Vec::new();
    let mut add_skip = |id: &str| {
        if !id.is_empty() && skip_set.insert(id.to_string()) {
            skip.push(id.to_string());
        }
    };
    for id in req.skip_account_ids {
        add_skip(id);
    }
    if saved_sticky_revoked && req.preferred_label.is_none() {
        if let Some(id) = saved_active_id {
            add_skip(id);
        }
    }
    if req.preferred_label.is_none() {
        for id in &locally_revoked {
            add_skip(id);
        }
    }

    let max_reauth_skips = if req.preferred_label.is_some() {
        0
    } else if req.max_retries == Some(0) {
        1
    } else {
        4
    };

    let total_budget = if req.timeout_ms > 0 {
        req.timeout_ms
    } else {
        15_000
    };
    let deadline_ms = now_epoch_ms() + total_budget;
    let mut reply;

    let mut attempt = 0usize;
    let mut omit_requested_pool = false;
    let mut omit_previous_lease_id = false;
    loop {
        let remaining_ms = deadline_ms - now_epoch_ms();
        if remaining_ms <= 0 {
            let url = env
                .get("PDD_ACCOUNTS_URL")
                .or_else(|| env.get("PDD_CLOUD_URL"))
                .map(String::as_str)
                .filter(|s| !s.trim().is_empty())
                .unwrap_or(crate::cloud::client::DEFAULT_CLOUD_URL);
            let diag = crate::cloud::client::diagnose_cloud_transport_error(url, &[], true, &[]);
            return Err(CloudAccountsError::new(diag.message, diag.code));
        }
        let req_current_id = active_sticky_id
            .as_deref()
            .filter(|id| !skip.iter().any(|s| s == id));

        let mut body = json!({
            "provider": req.provider,
            "current_account_id": req_current_id,
            "preferred_label": req.preferred_label,
            "skip_account_ids": skip,
            "machine_label": identity.machine_label(),
            "holder_id": req.holder_id,
        });
        if let Some(auto_rot) = req.auto_rotate {
            if let Some(obj) = body.as_object_mut() {
                obj.insert("auto_rotate".to_string(), Value::Bool(auto_rot));
            }
        }
        if req.allow_cooling && req.preferred_label.is_some() {
            if let Some(obj) = body.as_object_mut() {
                obj.insert("allow_cooling".to_string(), Value::Bool(true));
            }
        }
        if let Some(allow_paid) = req.allow_paid_credits {
            if let Some(obj) = body.as_object_mut() {
                obj.insert("allow_paid_credits".to_string(), Value::Bool(allow_paid));
            }
        }
        if !omit_requested_pool {
            if let Some(pool) = req
                .requested_pool
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                if let Some(obj) = body.as_object_mut() {
                    obj.insert(
                        "requested_pool".to_string(),
                        Value::String(pool.to_string()),
                    );
                }
            }
        }
        if !omit_previous_lease_id {
            if let Some(prev_id) = req
                .previous_lease_id
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                if let Some(obj) = body.as_object_mut() {
                    obj.insert(
                        "previous_lease_id".to_string(),
                        Value::String(prev_id.to_string()),
                    );
                }
            }
        }

        match cloud_accounts_request(
            "POST",
            "/v1/accounts/lease",
            &CloudRequestOptions {
                body: Some(&body),
                cwd,
                env,
                timeout_ms: remaining_ms,
                max_retries: req.max_retries,
                deadline_ms: Some(deadline_ms),
            },
        ) {
            Ok(val) => {
                reply = val;
            }
            Err(err) => {
                let rejected_extra = err.status() == 422
                    && (deadline_ms - now_epoch_ms()) > 0
                    && (err.message().contains("Extra inputs are not permitted")
                        || err.message().contains("requested_pool")
                        || err.message().contains("previous_lease_id"));
                if rejected_extra {
                    let mut retried = false;
                    if !omit_previous_lease_id
                        && req.previous_lease_id.is_some()
                        && (err.message().contains("previous_lease_id")
                            || err.message().contains("Extra inputs are not permitted"))
                    {
                        omit_previous_lease_id = true;
                        retried = true;
                    }
                    if !omit_requested_pool
                        && req.requested_pool.is_some()
                        && (err.message().contains("requested_pool")
                            || (!retried
                                && err.message().contains("Extra inputs are not permitted")))
                    {
                        omit_requested_pool = true;
                        retried = true;
                    }
                    if retried {
                        continue;
                    }
                }
                if attempt < max_reauth_skips
                    && is_reauth_required_error(&err)
                    && (deadline_ms - now_epoch_ms()) > 0
                {
                    let explicit_id = extract_error_account_id(&err);
                    if let Some(ref eid) = explicit_id {
                        mark_local_account_reauth_required(eid, env, Some(now_base));
                    }
                    let skip_cand = explicit_id.or_else(|| req_current_id.map(String::from));
                    if let Some(cand) = skip_cand {
                        if !skip.iter().any(|s| s == &cand) {
                            skip.push(cand);
                            active_sticky_id = None;
                            attempt += 1;
                            continue;
                        }
                    }
                }
                return Err(err);
            }
        }

        if attempt < max_reauth_skips
            && reply.get("state").and_then(Value::as_str) == Some("leased")
            && reply.get("account").is_some_and(is_reauth_required_account)
            && (deadline_ms - now_epoch_ms()) > 0
        {
            if let Some(revoked_id) = reply
                .pointer("/account/account_id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                if !skip.iter().any(|s| s == revoked_id) {
                    mark_local_account_reauth_required(revoked_id, env, Some(now_base));
                    skip.push(revoked_id.to_string());
                    active_sticky_id = None;
                    attempt += 1;
                    continue;
                }
            }
        }
        break;
    }

    let reply_state = reply.get("state").and_then(Value::as_str);
    let reply_acc = reply.get("account");
    if reply_state == Some("leased")
        && req.update_state
        && !reply_acc.is_some_and(is_reauth_required_account)
    {
        save_active_lease_metadata(
            &reply,
            env,
            &SaveLeaseMetadataOptions {
                now_ms: Some(now_base),
                ..Default::default()
            },
        );
    } else if reply_state == Some("leased") && reply_acc.is_some_and(is_reauth_required_account) {
        if let Some(id) = reply.pointer("/account/account_id").and_then(Value::as_str) {
            mark_local_account_reauth_required(id, env, Some(now_base));
        }
    } else if reply_state == Some("all_cooling") && req.update_state {
        let latest = read_cloud_accounts_state(env);
        if latest.enrolled() && latest.providers().iter().any(|p| p == req.provider) {
            let mut next_cooling = latest.cooling().clone();
            next_cooling.insert(
                req.provider.to_string(),
                json!({ "wake_at": reply.get("wake_at").and_then(Value::as_str) }),
            );
            let _ = write_cloud_accounts_state(
                &StateUpdate {
                    enrolled: latest.enrolled(),
                    providers: latest.providers().to_vec(),
                    active: latest.active().clone(),
                    cooling: next_cooling,
                    reauth: Some(latest.reauth().clone()),
                    managed_claude_token_hashes: Some(
                        latest.managed_claude_token_hashes().to_vec(),
                    ),
                },
                env,
                Some(now_base),
            );
        }
    }

    Ok(reply)
}

fn candidate_cloud_providers(
    fallback_agent: Option<&LoginSpec>,
    allowed_kinds: Option<&[&str]>,
    saved: &CloudAccountsState,
) -> Vec<String> {
    let allowed: Vec<&str> = match allowed_kinds {
        Some(kinds) => CLOUD_PROVIDERS
            .iter()
            .copied()
            .filter(|p| kinds.contains(p))
            .collect(),
        None => CLOUD_PROVIDERS.to_vec(),
    };
    let enrolled_allowed: Vec<String> = allowed
        .into_iter()
        .filter(|provider| *provider != "agy")
        .filter(|p| saved.providers().iter().any(|sp| sp == p))
        .map(String::from)
        .collect();
    if enrolled_allowed.is_empty() {
        return Vec::new();
    }
    let preferred = fallback_agent
        .map(LoginSpec::kind)
        .filter(|k| CLOUD_PROVIDERS.contains(k));
    if let Some(pref) = preferred {
        if enrolled_allowed.iter().any(|p| p == pref) {
            let mut out = vec![pref.to_string()];
            out.extend(enrolled_allowed.into_iter().filter(|p| p != pref));
            return out;
        }
    }
    enrolled_allowed
}

#[derive(Debug, Clone)]
pub struct CloudPoolSelection {
    state: String,
    pool_size: usize,
    login: Option<LoginSpec>,
    env: BTreeMap<String, String>,
    account: Option<Value>,
    lease: Option<Value>,
    lease_reply: Option<Value>,
    reset_at: Option<i64>,
    wake_at: Option<String>,
    cooling: Vec<Value>,
    unavailable: Vec<Value>,
}

impl CloudPoolSelection {
    pub fn state(&self) -> &str {
        &self.state
    }

    pub fn pool_size(&self) -> usize {
        self.pool_size
    }

    pub fn login(&self) -> Option<&LoginSpec> {
        self.login.as_ref()
    }

    pub fn env(&self) -> &BTreeMap<String, String> {
        &self.env
    }

    pub fn account(&self) -> Option<&Value> {
        self.account.as_ref()
    }

    pub fn lease(&self) -> Option<&Value> {
        self.lease.as_ref()
    }

    pub fn reset_at(&self) -> Option<i64> {
        self.reset_at
    }

    pub fn wake_at(&self) -> Option<&str> {
        self.wake_at.as_deref()
    }

    pub fn cooling(&self) -> &[Value] {
        &self.cooling
    }

    pub fn unavailable(&self) -> &[Value] {
        &self.unavailable
    }

    pub fn prepare_step(
        &self,
        base_env: &BTreeMap<String, String>,
        tmp_root: Option<&Path>,
        detached: bool,
    ) -> Result<PreparedCloudStep, CloudAccountsError> {
        let reply = self.lease_reply.as_ref().ok_or_else(|| {
            CloudAccountsError::new("No leased account to prepare step.", "invalid_lease")
        })?;
        prepare_cloud_step_execution(reply, base_env, tmp_root, detached, None, None)
    }
}

pub struct SelectCloudPoolOptions<'a> {
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub fallback_agent: Option<&'a LoginSpec>,
    pub allowed_kinds: Option<&'a [&'a str]>,
    pub skip_account_ids: &'a [String],
    pub preferred_account_id: Option<Option<&'a str>>,
    pub holder_id: &'a str,
    pub allow_credits: bool,
    pub probe_codex_limits: bool,
    pub timeout_ms: i64,
    pub now_ms: Option<i64>,
}

pub fn select_cloud_pool_login(opts: &SelectCloudPoolOptions<'_>) -> CloudPoolSelection {
    let saved = read_cloud_accounts_state(opts.env);
    let providers = candidate_cloud_providers(opts.fallback_agent, opts.allowed_kinds, &saved);
    if providers.is_empty() {
        return CloudPoolSelection {
            state: "unavailable".to_string(),
            pool_size: 0,
            login: None,
            env: BTreeMap::new(),
            account: None,
            lease: None,
            lease_reply: None,
            reset_at: None,
            wake_at: None,
            cooling: Vec::new(),
            unavailable: Vec::new(),
        };
    }

    let mut cooling = Vec::new();
    let mut unavailable = Vec::new();
    let mut earliest_wake: Option<String> = None;
    let mut earliest_reset_ms: Option<i64> = None;

    for provider in providers {
        let mut tried: Vec<String> = opts
            .skip_account_ids
            .iter()
            .filter(|s| !s.is_empty())
            .cloned()
            .collect();
        for round in 0..12 {
            let round_current_id = if round == 0 {
                match opts.preferred_account_id {
                    Some(exp) => exp.map(String::from),
                    None => saved
                        .active_for(&provider)
                        .and_then(|a| a.get("account_id"))
                        .and_then(Value::as_str)
                        .map(String::from),
                }
            } else {
                None
            };

            let req = LeaseRequest {
                provider: &provider,
                current_account_id: if round == 0 {
                    opts.preferred_account_id
                } else {
                    None
                },
                preferred_label: None,
                skip_account_ids: &tried,
                holder_id: opts.holder_id,
                update_state: true,
                auto_rotate: None,
                allow_cooling: false,
                allow_paid_credits: if opts.allow_credits { Some(true) } else { None },
                requested_pool: None,
                previous_lease_id: None,
                timeout_ms: opts.timeout_ms,
                max_retries: None,
                now_ms: opts.now_ms,
            };

            let reply = match lease_cloud_account(&req, opts.cwd, opts.env) {
                Ok(v) => v,
                Err(err) => {
                    if is_reauth_required_error(&err) {
                        let failed_id = extract_error_account_id(&err).or_else(|| {
                            round_current_id.filter(|id| !tried.iter().any(|t| t == id))
                        });
                        if let Some(fid) = failed_id {
                            if !tried.iter().any(|t| t == &fid) {
                                mark_local_account_reauth_required(&fid, opts.env, opts.now_ms);
                                unavailable.push(json!({ "id": fid, "reason": "reauth_required" }));
                                tried.push(fid);
                                continue;
                            }
                        }
                        unavailable.push(json!({ "id": provider, "reason": "reauth_required" }));
                        break;
                    }
                    unavailable.push(json!({ "id": provider, "reason": err.code() }));
                    break;
                }
            };

            if reply.get("state").and_then(Value::as_str) == Some("all_cooling") {
                let wake_at = reply
                    .get("wake_at")
                    .and_then(Value::as_str)
                    .map(String::from);
                let valid_ms = wake_at.as_deref().and_then(parse_iso_to_epoch_ms);
                let reason = match &wake_at {
                    Some(w) => format!("Waiting on AI quota until {w}"),
                    None => "all_cooling".to_string(),
                };
                cooling.push(json!({
                    "id": provider,
                    "until": valid_ms,
                    "resetAt": valid_ms,
                    "wakeAt": wake_at,
                    "reason": reason,
                }));
                if let Some(ms) = valid_ms {
                    if earliest_reset_ms.is_none_or(|cur| ms < cur) {
                        earliest_reset_ms = Some(ms);
                        earliest_wake = wake_at;
                    }
                } else if earliest_wake.is_none() {
                    earliest_wake = wake_at;
                }
                break;
            }

            if reply.get("state").and_then(Value::as_str) != Some("leased")
                || !reply.get("account").is_some_and(Value::is_object)
                || !reply.get("lease").is_some_and(Value::is_object)
            {
                unavailable.push(json!({ "id": provider, "reason": "invalid_lease" }));
                break;
            }

            let acc = reply.get("account").expect("checked");
            let lease = reply.get("lease").expect("checked");
            let acc_id = acc
                .get("account_id")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();

            if is_reauth_required_account(acc) {
                mark_local_account_reauth_required(&acc_id, opts.env, opts.now_ms);
                unavailable.push(json!({ "id": acc_id, "reason": "reauth_required" }));
                tried.push(acc_id);
                continue;
            }
            if !opts.allow_credits && is_credit_or_reset_json(acc) {
                unavailable.push(json!({ "id": acc_id, "reason": "credit_or_reset_guarded" }));
                tried.push(acc_id);
                continue;
            }

            let is_paid_credits = is_paid_credits_lease_reply(&reply);

            let five_h = acc.get("five_hour_used_percent").and_then(Value::as_f64);
            let seven_d = acc.get("weekly_used_percent").and_then(Value::as_f64);
            if !is_paid_credits
                && (five_h.is_some_and(|v| v >= 100.0) || seven_d.is_some_and(|v| v >= 100.0))
            {
                let rep = json!({
                    "five_hour_used_percent": five_h,
                    "five_hour_reset_at": acc.get("five_hour_reset_at"),
                    "weekly_used_percent": seven_d,
                    "weekly_reset_at": acc.get("weekly_reset_at"),
                    "limit_reached": true,
                });
                let _ = report_cloud_account_usage(&acc_id, &rep, opts.cwd, opts.env, 4000);
                tried.push(acc_id);
                continue;
            }

            if !is_paid_credits
                && provider == "codex"
                && opts.probe_codex_limits
                && lease.get("delivery_mode").and_then(Value::as_str) != Some("gateway_grant")
            {
                if let Ok(mut probe_step) =
                    prepare_cloud_step_execution(&reply, opts.env, None, false, None, opts.now_ms)
                {
                    let cmd = opts
                        .fallback_agent
                        .filter(|f| f.kind() == "codex")
                        .map(LoginSpec::command)
                        .unwrap_or("codex");
                    let probe_limits = read_codex_usage_windows(
                        cmd,
                        opts.cwd,
                        probe_step.env(),
                        Some(100.0),
                        10_000,
                    );
                    probe_step.cleanup();
                    if probe_limits.state() == "limited" {
                        let _ = report_cloud_account_usage(
                            &acc_id,
                            &probe_limits.to_json_value(),
                            opts.cwd,
                            opts.env,
                            4000,
                        );
                        tried.push(acc_id);
                        continue;
                    }
                }
            }

            let command = opts
                .fallback_agent
                .filter(|f| f.kind() == provider && !f.command().trim().is_empty())
                .map(|f| f.command().trim().to_string())
                .unwrap_or_else(|| provider.clone());
            let model = opts
                .fallback_agent
                .filter(|f| f.kind() == provider)
                .and_then(LoginSpec::model)
                .map(|m| m.trim().to_string())
                .filter(|m| !m.is_empty());

            let login = LoginSpec::new(
                acc_id.clone(),
                provider.clone(),
                command,
                model,
                acc.get("plan").and_then(Value::as_str).map(String::from),
                acc.get("credits").and_then(Value::as_bool) == Some(true),
                acc.get("allowReset").and_then(Value::as_bool) == Some(true)
                    || acc.get("allow_reset").and_then(Value::as_bool) == Some(true),
                false,
                config_var_for_kind(&provider).map(String::from),
                None,
                BTreeMap::new(),
            );
            let pool_size = reply
                .get("pool_size")
                .and_then(Value::as_u64)
                .map(|n| (n as usize).max(8))
                .unwrap_or(8);
            let child_env = login_environment(opts.env, Some(&login));
            return CloudPoolSelection {
                state: "ready".to_string(),
                pool_size,
                login: Some(login),
                env: child_env,
                account: Some(acc.clone()),
                lease: Some(lease.clone()),
                lease_reply: Some(reply),
                reset_at: None,
                wake_at: None,
                cooling,
                unavailable,
            };
        }
    }

    let wake_at = earliest_wake.or_else(|| earliest_reset_ms.map(iso_from_epoch_ms));
    CloudPoolSelection {
        state: "exhausted".to_string(),
        pool_size: 1,
        login: None,
        env: BTreeMap::new(),
        account: None,
        lease: None,
        lease_reply: None,
        reset_at: earliest_reset_ms,
        wake_at,
        cooling,
        unavailable,
    }
}

pub struct ExhaustCloudPoolOptions<'a> {
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub fallback_agent: Option<&'a LoginSpec>,
    pub login_id: Option<&'a str>,
    pub account_windows: Option<&'a Value>,
    pub reason: &'a str,
    pub allowed_kinds: Option<&'a [&'a str]>,
    pub skip_account_ids: &'a [String],
    pub holder_id: &'a str,
    pub allow_credits: bool,
    pub now_ms: Option<i64>,
}

pub fn exhaust_cloud_pool_login(opts: &ExhaustCloudPoolOptions<'_>) -> CloudPoolSelection {
    let now = opts.now_ms.unwrap_or_else(now_epoch_ms);
    if let Some(lid) = opts.login_id.filter(|s| !s.is_empty()) {
        let failure_kind = classify_lease_failure_text(opts.reason);
        if failure_kind == LeaseFailureKind::QuotaExhausted {
            let report = extract_rate_limit_report(opts.reason, opts.account_windows, now);
            let _ = report_cloud_account_usage(lid, &report, opts.cwd, opts.env, 4000);
        } else if failure_kind == LeaseFailureKind::ExplicitReauth {
            mark_local_account_reauth_required(lid, opts.env, Some(now));
        } else if failure_kind == LeaseFailureKind::GatewayGrantRevoked {
            // Revoked borrower lease/share rotates cleanly without tainting reauth_required.
        } else if failure_kind == LeaseFailureKind::AuthFailure {
            let saved = read_cloud_accounts_state(opts.env);
            let cached_active = saved
                .active()
                .values()
                .find(|row| row.get("account_id").and_then(Value::as_str) == Some(lid));
            let is_borrowed = match opts
                .account_windows
                .and_then(|w| w.get("is_owner"))
                .and_then(Value::as_bool)
            {
                Some(owner) => !owner,
                None => {
                    if opts
                        .account_windows
                        .and_then(|w| w.get("shared"))
                        .and_then(Value::as_bool)
                        == Some(true)
                    {
                        true
                    } else {
                        cached_active
                            .and_then(|c| c.get("is_owner"))
                            .and_then(Value::as_bool)
                            == Some(false)
                    }
                }
            };
            if !is_borrowed {
                mark_local_account_reauth_required(lid, opts.env, Some(now));
            }
        } else {
            let report = extract_rate_limit_report(opts.reason, opts.account_windows, now);
            let _ = report_cloud_account_usage(lid, &report, opts.cwd, opts.env, 4000);
        }
    }

    let mut skip: Vec<String> = opts.skip_account_ids.to_vec();
    if let Some(lid) = opts.login_id.filter(|s| !s.is_empty()) {
        if !skip.iter().any(|s| s == lid) {
            skip.push(lid.to_string());
        }
    }

    select_cloud_pool_login(&SelectCloudPoolOptions {
        cwd: opts.cwd,
        env: opts.env,
        fallback_agent: opts.fallback_agent,
        allowed_kinds: opts.allowed_kinds,
        skip_account_ids: &skip,
        preferred_account_id: None,
        holder_id: opts.holder_id,
        allow_credits: opts.allow_credits,
        probe_codex_limits: false,
        timeout_ms: 15_000,
        now_ms: Some(now),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::{Arc, Mutex};
    use std::thread;

    #[test]
    fn lease_cloud_account_retries_without_previous_lease_id_on_legacy_422() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let seen: Arc<Mutex<Vec<Value>>> = Arc::new(Mutex::new(Vec::new()));
        let seen_bg = Arc::clone(&seen);

        let server = thread::spawn(move || {
            for _ in 0..2 {
                let (mut sock, _) = listener.accept().unwrap();
                let mut raw = Vec::new();
                let mut buf = [0u8; 2048];
                let mut content_len = 0usize;
                let mut header_end = None;
                loop {
                    let n = sock.read(&mut buf).unwrap();
                    if n == 0 {
                        break;
                    }
                    raw.extend_from_slice(&buf[..n]);
                    if header_end.is_none() {
                        if let Some(pos) = raw.windows(4).position(|w| w == b"\r\n\r\n") {
                            header_end = Some(pos + 4);
                            let hdr = String::from_utf8_lossy(&raw[..pos]);
                            for line in hdr.lines() {
                                if let Some((k, v)) = line.split_once(':') {
                                    if k.trim().eq_ignore_ascii_case("content-length") {
                                        content_len = v.trim().parse().unwrap_or(0);
                                    }
                                }
                            }
                        }
                    }
                    if let Some(he) = header_end {
                        if raw.len() >= he + content_len {
                            break;
                        }
                    }
                }
                let he = header_end.unwrap();
                let body: Value =
                    serde_json::from_slice(&raw[he..he + content_len]).unwrap_or(Value::Null);
                let has_prev = body.get("previous_lease_id").is_some();
                seen_bg.lock().unwrap().push(body);
                if has_prev {
                    let resp = json!({
                        "detail": [{
                            "type": "extra_forbidden",
                            "loc": ["body", "previous_lease_id"],
                            "msg": "Extra inputs are not permitted"
                        }]
                    })
                    .to_string();
                    let _ = write!(
                        sock,
                        "HTTP/1.1 422 Unprocessable Entity\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                        resp.len(),
                        resp
                    );
                } else {
                    let resp = json!({
                        "state": "leased",
                        "account": {"account_id": "acc_b", "provider": "agy", "label": "b"},
                        "lease": {
                            "lease_id": "lse_new_2",
                            "delivery_mode": "gateway_grant",
                            "gateway_bearer_token": "pddg_tok_2",
                            "agy_gateway_url": "http://127.0.0.1/v1/agy-gateway/lse_new_2",
                            "expires_at": "2099-01-01T00:00:00Z"
                        }
                    })
                    .to_string();
                    let _ = write!(
                        sock,
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                        resp.len(),
                        resp
                    );
                }
            }
        });

        let tmp = tempfile::tempdir().unwrap();
        let env = BTreeMap::from([
            ("HOME".into(), tmp.path().display().to_string()),
            ("PDD_STATE_DIR".into(), tmp.path().display().to_string()),
            ("PDD_ACCOUNTS_URL".into(), origin),
            ("PDD_TOKEN".into(), "fixture-tok".into()),
        ]);
        let mut req = LeaseRequest::for_provider("agy");
        req.requested_pool = Some("gemini".into());
        req.previous_lease_id = Some("lse_old_1".into());
        req.update_state = false;
        req.max_retries = Some(0);

        let reply = lease_cloud_account(&req, tmp.path(), &env).unwrap();
        server.join().unwrap();
        assert_eq!(reply["state"], "leased");
        let calls = seen.lock().unwrap();
        assert_eq!(calls.len(), 2);
        assert_eq!(calls[0]["previous_lease_id"], "lse_old_1");
        assert_eq!(calls[0]["requested_pool"], "gemini");
        assert!(calls[1].get("previous_lease_id").is_none());
        assert_eq!(calls[1]["requested_pool"], "gemini");
    }
}
