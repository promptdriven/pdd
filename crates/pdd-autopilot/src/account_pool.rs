//! Account pool adapter bridging 0.1.57 Autopilot to `pdd-accounts` cloud and local pools
//! matching `src/autopilot/account-pool-adapter.mjs`.

use crate::breaker::{now_ms, parse_ts_ms};
use crate::redaction::{redact_outbound, register_env_secrets};
use crate::workflow::ProviderConfig;
use pdd_accounts::cloud::classify::{extract_rate_limit_report, is_reauth_required_account};
use pdd_accounts::cloud::client::{release_cloud_lease, report_cloud_account_usage};
use pdd_accounts::cloud::state::is_cloud_accounts_active;
use pdd_accounts::config::local_pool::{
    load_login_pool, mark_login_exhausted, read_pool_cooldowns, resolve_pool_path,
    select_pool_login, SelectPoolOptions,
};
use pdd_accounts::config::step_overlay::{prepare_cloud_step_execution, PreparedCloudStep};
use pdd_accounts::core::types::{
    config_var_for_kind, folder_key_for_kind, is_credit_or_reset_json, login_environment,
    LoginSpec, CLOUD_PROVIDERS, KINDS,
};
use pdd_accounts::leases::{lease_cloud_account, LeaseRequest};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

const MAX_CLOUD_ROUNDS: usize = 12;

pub struct AccountLease {
    pub source: String,
    pub provider: String,
    pub account_id: String,
    pub lease_id: Option<String>,
    pub account: Option<Value>,
    pub extra_args: Vec<String>,
    pub overlay_dir: Option<PathBuf>,
    pub released: bool,
    step_cleanup: Option<PreparedCloudStep>,
    cwd: PathBuf,
    env: BTreeMap<String, String>,
    state_root: Option<PathBuf>,
}

pub struct AcquireAccountResult {
    pub env: Option<BTreeMap<String, String>>,
    pub lease: Option<AccountLease>,
    pub skipped_credit_count: usize,
    pub status: String,
    pub reset_at: Option<i64>,
    pub extra_args: Vec<String>,
}

pub struct ReleaseAccountResult {
    pub released: bool,
    pub cleaned_overlay: bool,
    pub recorded_cooldown: bool,
    pub error: Option<String>,
}

fn cooling_until_ms(entry: &Value) -> Option<i64> {
    let obj = entry.as_object()?;
    if let Some(c) = obj.get("cooling").and_then(Value::as_object) {
        if let Some(ts) = c
            .get("until")
            .or_else(|| c.get("wake_at"))
            .and_then(parse_ts_ms)
        {
            return Some(ts);
        }
    }
    obj.get("cooling_until")
        .or_else(|| obj.get("coolingUntil"))
        .or_else(|| obj.get("wake_at"))
        .and_then(parse_ts_ms)
}

fn has_invalid_cooling(entry: &Value) -> bool {
    let Some(obj) = entry.as_object() else {
        return false;
    };
    if let Some(c) = obj.get("cooling").filter(|v| !v.is_null()) {
        let Some(cobj) = c.as_object() else {
            return true;
        };
        if let Some(raw) = cobj
            .get("until")
            .or_else(|| cobj.get("wake_at"))
            .filter(|v| !v.is_null())
        {
            if parse_ts_ms(raw).is_none() {
                return true;
            }
        }
    }
    for k in ["cooling_until", "coolingUntil", "wake_at"] {
        if let Some(v) = obj.get(k).filter(|v| !v.is_null()) {
            if parse_ts_ms(v).is_none() {
                return true;
            }
        }
    }
    false
}

fn min_reset(a: Option<i64>, b: Option<i64>) -> Option<i64> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(x), Some(y)) => Some(x.min(y)),
    }
}

pub struct AcquireProviderAccountOptions<'a> {
    pub provider_config: &'a ProviderConfig,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub state_root: Option<&'a Path>,
    pub pool_path: Option<&'a str>,
    pub holder_id: &'a str,
    pub now_override_ms: Option<i64>,
    pub inline_accounts: Option<&'a [Value]>,
}

fn acquire_inline_accounts(
    pool_kind: &str,
    accounts: &[Value],
    opts: &AcquireProviderAccountOptions<'_>,
    now: i64,
) -> AcquireAccountResult {
    let candidates: Vec<&Value> = accounts
        .iter()
        .filter(|e| {
            e.as_object().is_some_and(|o| {
                o.get("paused").and_then(Value::as_bool) != Some(true)
                    && o.get("kind")
                        .or_else(|| o.get("provider"))
                        .and_then(Value::as_str)
                        .is_some_and(|k| k.trim().eq_ignore_ascii_case(pool_kind))
            })
        })
        .collect();
    if candidates.is_empty() {
        return AcquireAccountResult {
            env: Some(opts.env.clone()),
            lease: None,
            skipped_credit_count: 0,
            status: "none".to_string(),
            reset_at: None,
            extra_args: Vec::new(),
        };
    }
    let mut skipped_credit_count = 0usize;
    let mut non_credit = Vec::new();
    for e in candidates {
        if is_credit_or_reset_json(e) {
            skipped_credit_count += 1;
        } else {
            non_credit.push(e);
        }
    }
    if non_credit.is_empty() {
        return AcquireAccountResult {
            env: None,
            lease: None,
            skipped_credit_count,
            status: "all_cooling".to_string(),
            reset_at: None,
            extra_args: Vec::new(),
        };
    }
    let cooldowns = opts
        .state_root
        .map(|sr| read_pool_cooldowns(sr, now))
        .unwrap_or_default();
    let mut earliest: Option<i64> = None;
    for e in non_credit {
        if has_invalid_cooling(e) {
            continue;
        }
        let id = e
            .get("id")
            .or_else(|| e.get("account_id"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or(pool_kind);
        if let Some(until) = cooling_until_ms(e).filter(|&u| u > now) {
            earliest = min_reset(earliest, Some(until));
            continue;
        }
        if let Some(cd) = cooldowns.get(id).filter(|c| c.until() > now) {
            earliest = min_reset(earliest, Some(cd.until()));
            continue;
        }
        let cmd = e
            .get("command")
            .and_then(Value::as_str)
            .unwrap_or(pool_kind)
            .to_string();
        let cfg_var = e
            .get("configVar")
            .and_then(Value::as_str)
            .map(str::to_string)
            .or_else(|| config_var_for_kind(pool_kind).map(str::to_string));
        let fkey = folder_key_for_kind(pool_kind);
        let cfg_dir = e
            .get("configDir")
            .or_else(|| fkey.and_then(|fk| e.get(fk)))
            .or_else(|| e.get("configHome"))
            .and_then(Value::as_str)
            .map(str::to_string);
        let login = LoginSpec::new(
            id.to_string(),
            pool_kind.to_string(),
            cmd,
            e.get("model").and_then(Value::as_str).map(str::to_string),
            e.get("plan").and_then(Value::as_str).map(str::to_string),
            false,
            false,
            false,
            cfg_var,
            cfg_dir,
            BTreeMap::new(),
        );
        let child_env = login_environment(opts.env, Some(&login));
        register_env_secrets(&child_env, &[]);
        return AcquireAccountResult {
            env: Some(child_env),
            lease: Some(AccountLease {
                source: "local".to_string(),
                provider: pool_kind.to_string(),
                account_id: id.to_string(),
                lease_id: None,
                account: Some(e.clone()),
                extra_args: Vec::new(),
                overlay_dir: None,
                released: false,
                step_cleanup: None,
                cwd: opts.cwd.to_path_buf(),
                env: opts.env.clone(),
                state_root: opts.state_root.map(Path::to_path_buf),
            }),
            skipped_credit_count,
            status: "ok".to_string(),
            reset_at: None,
            extra_args: Vec::new(),
        };
    }
    AcquireAccountResult {
        env: None,
        lease: None,
        skipped_credit_count,
        status: "all_cooling".to_string(),
        reset_at: earliest,
        extra_args: Vec::new(),
    }
}

fn acquire_cloud_account(
    pool_kind: &str,
    opts: &AcquireProviderAccountOptions<'_>,
    now: i64,
) -> Result<AcquireAccountResult, String> {
    let mut skipped_credit_count = 0usize;
    let mut earliest_reset: Option<i64> = None;
    let mut skip_ids: Vec<String> = Vec::new();
    let mut skip_set: BTreeSet<String> = BTreeSet::new();

    for _ in 0..MAX_CLOUD_ROUNDS {
        let mut req = LeaseRequest::for_provider(pool_kind);
        req.skip_account_ids = &skip_ids;
        req.holder_id = opts.holder_id;
        req.update_state = false;
        req.now_ms = Some(now);
        let reply =
            lease_cloud_account(&req, opts.cwd, opts.env).map_err(|e| e.message().to_string())?;
        let state = reply.get("state").and_then(Value::as_str).unwrap_or("");
        if state == "all_cooling" {
            earliest_reset = min_reset(earliest_reset, reply.get("wake_at").and_then(parse_ts_ms));
            break;
        }
        let Some(acc) = reply.get("account").filter(|v| v.is_object()) else {
            break;
        };
        if state != "leased" {
            break;
        }
        let acc_id = acc
            .get("account_id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(str::to_string);
        let lease_id = reply
            .pointer("/lease/lease_id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(str::to_string);
        if let Some(ref id) = acc_id {
            if skip_set.contains(id) {
                if let Some(ref lid) = lease_id {
                    let _ = release_cloud_lease(lid, opts.cwd, opts.env, 10_000);
                }
                break;
            }
        }
        let credit = is_credit_or_reset_json(acc);
        let bad_cool = has_invalid_cooling(acc);
        let cool_until = if bad_cool {
            None
        } else {
            cooling_until_ms(acc)
        };
        if credit
            || bad_cool
            || is_reauth_required_account(acc)
            || cool_until.is_some_and(|u| u > now)
        {
            if credit {
                skipped_credit_count += 1;
            }
            if let Some(u) = cool_until.filter(|&u| u > now) {
                earliest_reset = min_reset(earliest_reset, Some(u));
            }
            if let Some(ref lid) = lease_id {
                let _ = release_cloud_lease(lid, opts.cwd, opts.env, 10_000);
            }
            let Some(id) = acc_id else {
                break;
            };
            skip_set.insert(id.clone());
            skip_ids.push(id);
            continue;
        }
        let step =
            match prepare_cloud_step_execution(&reply, opts.env, None, false, None, Some(now)) {
                Ok(s) => s,
                Err(err) => {
                    if let Some(ref lid) = lease_id {
                        let _ = release_cloud_lease(lid, opts.cwd, opts.env, 10_000);
                    }
                    return Err(err.message().to_string());
                }
            };
        let step_env = step.env().clone();
        let extra_args = step.extra_args().to_vec();
        let overlay_dir = step.overlay_dir().map(Path::to_path_buf);
        register_env_secrets(&step_env, &[]);
        return Ok(AcquireAccountResult {
            env: Some(step_env),
            lease: Some(AccountLease {
                source: "cloud".to_string(),
                provider: pool_kind.to_string(),
                account_id: acc_id.unwrap_or_else(|| pool_kind.to_string()),
                lease_id,
                account: Some(acc.clone()),
                extra_args: extra_args.clone(),
                overlay_dir,
                released: false,
                step_cleanup: Some(step),
                cwd: opts.cwd.to_path_buf(),
                env: opts.env.clone(),
                state_root: opts.state_root.map(Path::to_path_buf),
            }),
            skipped_credit_count,
            status: "ok".to_string(),
            reset_at: None,
            extra_args,
        });
    }
    Ok(AcquireAccountResult {
        env: None,
        lease: None,
        skipped_credit_count,
        status: "all_cooling".to_string(),
        reset_at: earliest_reset,
        extra_args: Vec::new(),
    })
}

fn acquire_local_account(
    pool_kind: &str,
    opts: &AcquireProviderAccountOptions<'_>,
    now: i64,
) -> Result<AcquireAccountResult, String> {
    let resolved_path = resolve_pool_path(opts.cwd, opts.env, opts.pool_path)?;
    if resolved_path.is_none() {
        return Ok(AcquireAccountResult {
            env: Some(opts.env.clone()),
            lease: None,
            skipped_credit_count: 0,
            status: "none".to_string(),
            reset_at: None,
            extra_args: Vec::new(),
        });
    }
    let path_str = resolved_path
        .as_ref()
        .map(|p| p.to_string_lossy().into_owned());
    let loaded = load_login_pool(opts.cwd, opts.env, path_str.as_deref(), None)?;
    let candidates: Vec<&LoginSpec> = loaded
        .logins()
        .iter()
        .filter(|l| !l.paused() && l.kind() == pool_kind)
        .collect();
    if candidates.is_empty() {
        return Ok(AcquireAccountResult {
            env: Some(opts.env.clone()),
            lease: None,
            skipped_credit_count: 0,
            status: "none".to_string(),
            reset_at: None,
            extra_args: Vec::new(),
        });
    }
    let skipped_credit_count = candidates
        .iter()
        .filter(|l| l.credits() || l.allow_reset())
        .count();
    let non_credit: Vec<&LoginSpec> = candidates
        .into_iter()
        .filter(|l| !l.credits() && !l.allow_reset())
        .collect();
    if non_credit.is_empty() {
        return Ok(AcquireAccountResult {
            env: None,
            lease: None,
            skipped_credit_count,
            status: "all_cooling".to_string(),
            reset_at: None,
            extra_args: Vec::new(),
        });
    }
    let state_root = opts
        .state_root
        .map(Path::to_path_buf)
        .unwrap_or_else(|| opts.cwd.join(".pdd-state"));
    let allowed_kinds = [pool_kind];
    let sel = select_pool_login(
        &SelectPoolOptions {
            cwd: opts.cwd,
            env: opts.env,
            pool_path: path_str.as_deref(),
            fallback_agent: None,
            state_root: Some(&state_root),
            allow_limited: false,
            allow_credits: false,
            allowed_kinds: Some(&allowed_kinds),
            now_ms: Some(now),
        },
        None,
        None,
    )?;
    if sel.state() == "ready" {
        if let Some(login) = sel.login() {
            if login.credits() || login.allow_reset() {
                return Ok(AcquireAccountResult {
                    env: None,
                    lease: None,
                    skipped_credit_count: skipped_credit_count + 1,
                    status: "all_cooling".to_string(),
                    reset_at: None,
                    extra_args: Vec::new(),
                });
            }
            let env_out = sel.env().clone();
            register_env_secrets(&env_out, &[]);
            return Ok(AcquireAccountResult {
                env: Some(env_out),
                lease: Some(AccountLease {
                    source: "local".to_string(),
                    provider: pool_kind.to_string(),
                    account_id: login.id().to_string(),
                    lease_id: None,
                    account: None,
                    extra_args: Vec::new(),
                    overlay_dir: None,
                    released: false,
                    step_cleanup: None,
                    cwd: opts.cwd.to_path_buf(),
                    env: opts.env.clone(),
                    state_root: opts.state_root.map(Path::to_path_buf),
                }),
                skipped_credit_count,
                status: "ok".to_string(),
                reset_at: None,
                extra_args: Vec::new(),
            });
        }
    }
    Ok(AcquireAccountResult {
        env: None,
        lease: None,
        skipped_credit_count,
        status: "all_cooling".to_string(),
        reset_at: sel.reset_at(),
        extra_args: Vec::new(),
    })
}

pub fn acquire_provider_account(
    opts: &AcquireProviderAccountOptions<'_>,
) -> Result<AcquireAccountResult, String> {
    let now = opts.now_override_ms.unwrap_or_else(now_ms);
    let pool_kind = opts
        .provider_config
        .account_pool
        .trim()
        .to_ascii_lowercase();
    if pool_kind.is_empty()
        || pool_kind == "none"
        || pool_kind == "off"
        || !KINDS.contains(&pool_kind.as_str())
    {
        return Ok(AcquireAccountResult {
            env: Some(opts.env.clone()),
            lease: None,
            skipped_credit_count: 0,
            status: "none".to_string(),
            reset_at: None,
            extra_args: Vec::new(),
        });
    }
    if let Some(accounts) = opts.inline_accounts {
        return Ok(acquire_inline_accounts(&pool_kind, accounts, opts, now));
    }
    let cloud_active = pool_kind != "agy"
        && CLOUD_PROVIDERS.contains(&pool_kind.as_str())
        && opts.pool_path.is_none()
        && is_cloud_accounts_active(opts.env, None, Some(&pool_kind));
    if cloud_active {
        acquire_cloud_account(&pool_kind, opts, now)
    } else {
        acquire_local_account(&pool_kind, opts, now)
    }
}

pub fn release_provider_account(
    lease: &mut AccountLease,
    rate_limited: bool,
    reason: Option<&str>,
    reset_at: Option<i64>,
    now_override_ms: Option<i64>,
) -> ReleaseAccountResult {
    if lease.released {
        return ReleaseAccountResult {
            released: false,
            cleaned_overlay: false,
            recorded_cooldown: false,
            error: None,
        };
    }
    lease.released = true;
    let now = now_override_ms.unwrap_or_else(now_ms);
    let eff_reason = reason
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("quota");
    let mut released = !(lease.source == "cloud" && lease.lease_id.is_some());
    let mut cleaned_overlay = false;
    let mut recorded_cooldown = false;
    let mut errors: Vec<String> = Vec::new();

    if lease.source == "cloud" {
        if rate_limited && !lease.account_id.is_empty() {
            let report = extract_rate_limit_report(eff_reason, lease.account.as_ref(), now);
            match report_cloud_account_usage(
                &lease.account_id,
                &report,
                &lease.cwd,
                &lease.env,
                10_000,
            ) {
                Ok(_) => recorded_cooldown = true,
                Err(e) => errors.push(redact_outbound(e.message(), &[])),
            }
        }
        if let Some(ref lid) = lease.lease_id {
            match release_cloud_lease(lid, &lease.cwd, &lease.env, 10_000) {
                Ok(_) => released = true,
                Err(e) => errors.push(redact_outbound(e.message(), &[])),
            }
        }
    } else if lease.source == "local" && rate_limited && !lease.account_id.is_empty() {
        if let Some(ref sr) = lease.state_root {
            mark_login_exhausted(Some(sr), &lease.account_id, reset_at, eff_reason, now);
            recorded_cooldown = true;
        }
    }

    if let Some(mut step) = lease.step_cleanup.take() {
        step.cleanup();
        cleaned_overlay = true;
    }

    ReleaseAccountResult {
        released,
        cleaned_overlay,
        recorded_cooldown,
        error: (!errors.is_empty()).then(|| errors.join("; ")),
    }
}
