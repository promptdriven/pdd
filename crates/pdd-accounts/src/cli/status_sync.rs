// Prompt: prompts/cli/accounts-cli.prompt.md

//! Sync, listed-state reconciliation, status report, and removal cleanup
//! matching `src/accounts/cli-status-sync.mjs`.

use super::auto_switch::{has_auto_switch_block, shell_profile_entries};
use super::enroll::{apply_materialized_lease, has_local_materialized_file};
use super::format::{
    account_display_state, account_display_state_with_saved_marks, account_email_metadata,
    account_provider_email, extract_effective_reauth_reason, extract_extra_credits_display,
    extract_reauth_at, extract_reauth_reason, extract_reset_credits_mode, format_expiry_remaining,
    format_seat_access, format_status_quota, format_utc_timestamp, humanize_reauth_reason,
    insert_reauth_json_fields, reauth_reason_action_hint, sanitize_label, sanitize_status_text,
    with_left_percent_active_map, with_left_percent_fields, ExtraCreditsIndicator,
};
use super::listing::sessions::{
    collect_live_local_sessions_with_checker, format_live_local_sessions_section, LiveLocalSession,
};
use super::reset_advisory::{
    extract_account_billing_status, extract_account_reset_credits, summarize_accounts_reset_status,
    AccountBillingStatus, ResetStatusSummary,
};
use super::share::{fetch_accounts_list, is_owned_account};
use crate::cloud::classify::{
    cloud_renewal_at, extract_error_account_id, is_account_reauth_unresolved,
    is_reauth_required_account, is_reauth_required_error, plausible_renewal_ms,
};
use crate::cloud::state::{
    is_cloud_accounts_active, lock_cloud_accounts_state, managed_codex_auth_path,
    managed_codex_config_path, mark_local_account_reauth_required, pdd_managed_codex_home,
    read_cloud_accounts_state, reauth_recorded_since, write_cloud_accounts_state,
    write_locked_cloud_accounts_state, write_locked_cloud_accounts_state_pruning_clearances,
    CloudAccountsState, StateUpdate,
};
use crate::codex_proxy::codex_cache_dir_path;
use crate::config::claude_gateway::restore_local_claude_gateway_config;
use crate::config::codex_gateway::restore_local_codex_gateway_config;
use crate::core::types::{iso_from_epoch_ms, now_epoch_ms, parse_iso_to_epoch_ms};
use crate::leases::{lease_cloud_account, LeaseRequest};
use crate::wrappers::claude::{
    resolve_claude_runtime_root, shared_claude_runtime_dir, SHARED_CLAUDE_RUNTIME_VERSION,
};
use crate::wrappers::codex_session::{resolve_codex_runtime_root, shared_codex_runtime_dir_path};
use crate::wrappers::seat_visibility::summarize_codex_runtime_status;
use crate::wrappers::session::{
    default_is_pid_alive, has_live_pids_readonly, is_safe_readable_dir,
    read_live_codex_runtime_leases_with_options, read_safe_json_regular_file,
    ReadLiveCodexLeasesOptions,
};
use pdd_infra::fs_safe::{current_uid, resolve_absolute, resolve_pdd_state_base};
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub struct SyncCommandInput<'a> {
    pub provider: Option<&'a str>,
    pub quiet: bool,
    pub print_codex_home: bool,
    pub timeout_ms: i64,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub now_ms: Option<i64>,
}

pub fn run_sync_command(input: &SyncCommandInput<'_>) -> (i32, String) {
    let now = input.now_ms.unwrap_or_else(now_epoch_ms);
    let saved = read_cloud_accounts_state(input.env);
    let mut providers: Vec<String> = if let Some(req_p) = input.provider.filter(|s| !s.is_empty()) {
        vec![req_p.to_string()]
    } else if !saved.providers().is_empty() {
        saved.providers().to_vec()
    } else {
        vec!["codex".to_string()]
    };

    if input.quiet || input.print_codex_home {
        let base_list: Vec<String> = if let Some(req_p) = input.provider.filter(|s| !s.is_empty()) {
            vec![req_p.to_string()]
        } else {
            saved.providers().to_vec()
        };
        providers = base_list
            .into_iter()
            .filter(|p| is_cloud_accounts_active(input.env, None, Some(p)))
            .collect();
        if providers.is_empty() {
            return (0, String::new());
        }
    }

    let mut messages = Vec::new();
    let mut codex_healthy_home = String::new();

    for provider in providers.into_iter().filter(|provider| provider != "agy") {
        let cached = saved.active_for(&provider);
        let cached_acc_id = cached
            .and_then(|c| c.get("account_id").and_then(Value::as_str))
            .filter(|s| !s.is_empty());
        let expires_ms = cached
            .and_then(|c| c.get("expires_at").and_then(Value::as_str))
            .and_then(parse_iso_to_epoch_ms);
        let token_expires_ms = cached
            .and_then(|c| c.get("access_token_expires_at").and_then(Value::as_str))
            .and_then(parse_iso_to_epoch_ms);
        let token_fresh_enough = token_expires_ms.is_none_or(|ms| ms - now > 5 * 60 * 1000);
        let five_h = cached
            .and_then(|c| c.get("five_hour_used_percent").and_then(Value::as_f64))
            .unwrap_or(0.0);
        let seven_d = cached
            .and_then(|c| c.get("weekly_used_percent").and_then(Value::as_f64))
            .unwrap_or(0.0);
        let cached_state = cached
            .and_then(|c| c.get("state").and_then(Value::as_str))
            .unwrap_or("ready");
        let is_revoked_cached = cached_state == "reauth_required"
            || cached_acc_id.is_some_and(|id| saved.reauth().contains_key(id));

        let valid_cache = cached_acc_id.is_some()
            && cached.and_then(|c| c.get("materialized_local").and_then(Value::as_bool))
                == Some(true)
            && cached_state == "ready"
            && !is_revoked_cached
            && !saved.cooling().contains_key(&provider)
            && expires_ms.is_some_and(|ms| ms - now > 15 * 60 * 1000)
            && token_fresh_enough
            && five_h < 100.0
            && seven_d < 100.0
            && has_local_materialized_file(&provider, input.env);

        if valid_cache {
            if provider == "codex" {
                codex_healthy_home = pdd_managed_codex_home(input.env)
                    .to_string_lossy()
                    .into_owned();
            }
            if !input.quiet && !input.print_codex_home {
                let lbl = cached
                    .and_then(|c| c.get("label").and_then(Value::as_str))
                    .unwrap_or("");
                messages.push(format!("Active {provider} account \"{lbl}\" is fresh."));
            }
            continue;
        }

        let should_skip_cached =
            (five_h >= 100.0 || seven_d >= 100.0 || is_revoked_cached) && cached_acc_id.is_some();
        let skip_ids: Vec<String> = if should_skip_cached {
            cached_acc_id
                .map(|s| vec![s.to_string()])
                .unwrap_or_default()
        } else {
            Vec::new()
        };
        let req = LeaseRequest {
            provider: &provider,
            current_account_id: Some(if should_skip_cached {
                None
            } else {
                cached_acc_id
            }),
            preferred_label: None,
            skip_account_ids: &skip_ids,
            holder_id: "terminal-sync",
            update_state: false,
            auto_rotate: None,
            allow_cooling: false,
            allow_paid_credits: None,
            requested_pool: None,
            previous_lease_id: None,
            timeout_ms: input.timeout_ms,
            max_retries: if input.quiet || input.print_codex_home {
                Some(0)
            } else {
                None
            },
            now_ms: Some(now),
        };

        match lease_cloud_account(&req, input.cwd, input.env) {
            Ok(reply) => {
                let st = reply.get("state").and_then(Value::as_str);
                let acc = reply.get("account");
                if st == Some("leased") && !acc.is_some_and(is_reauth_required_account) {
                    if apply_materialized_lease(&reply, input.env, Some(now)).is_ok() {
                        if provider == "codex" && has_local_materialized_file("codex", input.env) {
                            codex_healthy_home = pdd_managed_codex_home(input.env)
                                .to_string_lossy()
                                .into_owned();
                        }
                        if !input.quiet && !input.print_codex_home {
                            let lbl = acc
                                .and_then(|a| {
                                    a.get("label")
                                        .or_else(|| a.get("account_id"))
                                        .and_then(Value::as_str)
                                })
                                .unwrap_or("");
                            messages.push(format!("Synced {provider} account \"{lbl}\"."));
                        }
                    } else if !input.quiet && !input.print_codex_home {
                        messages.push(format!(
                            "Cloud sync skipped for {provider}; keeping current local credentials."
                        ));
                    }
                } else if st == Some("leased") && acc.is_some_and(is_reauth_required_account) {
                    if let Some(aid) = acc.and_then(|a| a.get("account_id").and_then(Value::as_str))
                    {
                        mark_local_account_reauth_required(aid, input.env, Some(now));
                    }
                    if !input.quiet && !input.print_codex_home {
                        let lbl = acc
                            .and_then(|a| {
                                a.get("label")
                                    .or_else(|| a.get("account_id"))
                                    .and_then(Value::as_str)
                            })
                            .unwrap_or("");
                        messages.push(format!("Account \"{lbl}\" requires re-authentication."));
                    }
                } else if st == Some("all_cooling") {
                    let latest = read_cloud_accounts_state(input.env);
                    if latest.enrolled() && latest.providers().iter().any(|p| p == &provider) {
                        let mut next_cooling = latest.cooling().clone();
                        next_cooling.insert(
                            provider.clone(),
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
                            input.env,
                            Some(now),
                        );
                    }
                    if !input.quiet && !input.print_codex_home {
                        let wake = reply
                            .get("wake_at")
                            .and_then(Value::as_str)
                            .map(|w| format!(" until {w}"))
                            .unwrap_or_default();
                        messages.push(format!(
                            "All {provider} accounts are cooling{wake}; keeping current local credentials."
                        ));
                    }
                }
            }
            Err(err) => {
                let mut cached_marked_reauth = false;
                if is_reauth_required_error(&err) {
                    if let Some(eid) = extract_error_account_id(&err) {
                        mark_local_account_reauth_required(&eid, input.env, Some(now));
                        if cached_acc_id == Some(eid.as_str()) {
                            cached_marked_reauth = true;
                        }
                    }
                }
                if provider == "codex"
                    && codex_healthy_home.is_empty()
                    && cached_acc_id.is_some()
                    && !is_revoked_cached
                    && !cached_marked_reauth
                    && !is_reauth_required_error(&err)
                    && expires_ms.is_some_and(|ms| ms > now)
                    && fs::metadata(managed_codex_auth_path(input.env))
                        .is_ok_and(|m| m.file_type().is_file())
                {
                    codex_healthy_home = pdd_managed_codex_home(input.env)
                        .to_string_lossy()
                        .into_owned();
                }
                if !input.quiet && !input.print_codex_home {
                    messages.push(format!(
                        "Cloud sync skipped for {provider}; keeping current local credentials."
                    ));
                }
            }
        }
    }

    if input.print_codex_home {
        (0, codex_healthy_home)
    } else if input.quiet {
        (0, String::new())
    } else {
        (0, messages.join("\n"))
    }
}

fn copy_optional_status_cache_fields(
    acc: &Value,
    fallback: &Map<String, Value>,
    now_ms: i64,
    merged: &mut Map<String, Value>,
) {
    let credits = extract_account_reset_credits(acc, now_ms);
    let billing = extract_account_billing_status(acc);
    if let Some(plan) = billing.plan() {
        merged.insert("plan".to_string(), Value::String(plan.to_string()));
    } else if let Some(fb) = fallback
        .get("plan")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    {
        merged.insert("plan".to_string(), Value::String(fb.to_string()));
    }
    if billing.known() {
        if let Some(status) = billing.status() {
            merged.insert(
                "billing_status".to_string(),
                Value::String(status.to_string()),
            );
        } else {
            merged.remove("billing_status");
        }
        if let Some(detail) = billing.detail().filter(|_| billing.has_issue()) {
            merged.insert(
                "billing_issue_message".to_string(),
                Value::String(detail.to_string()),
            );
        } else {
            merged.remove("billing_issue_message");
        }
    } else {
        if let Some(fb) = fallback
            .get("billing_status")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            merged.insert("billing_status".to_string(), Value::String(fb.to_string()));
        }
        if let Some(fb) = fallback
            .get("billing_issue_message")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            merged.insert(
                "billing_issue_message".to_string(),
                Value::String(fb.to_string()),
            );
        }
    }
    if let Some(avail) = credits.available_count().filter(|_| credits.known()) {
        merged.insert("reset_credits_available".to_string(), Value::from(avail));
        if let Some(exp) = credits.earliest_expires_at() {
            merged.insert(
                "next_reset_credit_expires_at".to_string(),
                Value::String(exp.to_string()),
            );
        } else {
            merged.remove("next_reset_credit_expires_at");
        }
    } else if let Some(fb_count) = fallback
        .get("reset_credits_available")
        .and_then(Value::as_i64)
        .filter(|n| *n >= 0)
    {
        merged.insert("reset_credits_available".to_string(), Value::from(fb_count));
        if let Some(fb_exp) = fallback
            .get("next_reset_credit_expires_at")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            merged.insert(
                "next_reset_credit_expires_at".to_string(),
                Value::String(fb_exp.to_string()),
            );
        }
    }
}

pub(crate) fn accessible_accounts(accounts: &[Value]) -> Vec<Value> {
    accounts
        .iter()
        .filter(|a| a.get("revoked").and_then(Value::as_bool) != Some(true))
        .cloned()
        .collect()
}

pub fn reconcile_listed_state(
    accounts: &[Value],
    env: &BTreeMap<String, String>,
    now: i64,
    fetch_started_ms: Option<i64>,
) -> (Vec<Value>, CloudAccountsState) {
    let mut accessible = accessible_accounts(accounts);
    let lock = lock_cloud_accounts_state(env);
    let current = read_cloud_accounts_state(env);
    let Ok(lock) = lock else {
        return (accessible, current);
    };
    let now_iso = iso_from_epoch_ms(now);
    let arrived_during_fetch =
        |mark: &Value| fetch_started_ms.is_some_and(|started| reauth_recorded_since(mark, started));
    if let Some(started) = fetch_started_ms {
        for account in &mut accessible {
            let Some(id) = account["account_id"].as_str() else {
                continue;
            };
            if current.sign_in_supersedes_fetch(id, started) && is_reauth_required_account(account)
            {
                let selected_state = current.active().values().find_map(|active| {
                    (active["account_id"].as_str() == Some(id))
                        .then(|| active["state"].as_str())
                        .flatten()
                });
                discard_superseded_rejection(account, selected_state);
            }
        }
    }
    let valid_ids: BTreeSet<&str> = accessible
        .iter()
        .filter_map(|a| a.get("account_id").and_then(Value::as_str))
        .filter(|s| !s.is_empty())
        .collect();
    let mut next_providers: Vec<String> = Vec::new();
    for a in &accessible {
        if let Some(p) = a
            .get("provider")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            if !next_providers.iter().any(|x| x == p) {
                next_providers.push(p.to_string());
            }
        }
    }

    let mut next_reauth = Map::new();
    for (acc_id, meta) in current.reauth() {
        let acc = accessible
            .iter()
            .find(|a| a["account_id"].as_str() == Some(acc_id.as_str()));
        if arrived_during_fetch(meta)
            || (acc.is_some()
                && is_account_reauth_unresolved(acc_id, acc, None, Some(current.reauth()), now))
        {
            next_reauth.insert(acc_id.clone(), meta.clone());
        }
    }
    for acc in &accessible {
        let Some(id) = acc["account_id"].as_str().filter(|id| !id.is_empty()) else {
            continue;
        };
        if !is_reauth_required_account(acc) {
            continue;
        }
        let mark = next_reauth
            .entry(id.to_string())
            .or_insert_with(|| json!({ "marked_at": now_iso }));
        if current.reauth().get(id).is_some_and(arrived_during_fetch) {
            continue;
        }
        if let Some(renewal) = cloud_renewal_at(acc, now) {
            let old = mark["last_refresh_at"]
                .as_str()
                .and_then(|time| plausible_renewal_ms(time, now));
            if old.is_none_or(|old| parse_iso_to_epoch_ms(renewal).is_some_and(|ms| ms > old)) {
                mark["last_refresh_at"] = json!(renewal);
            }
        }
    }

    let mut next_active = Map::new();
    for (prov, entry_val) in current.active() {
        let Some(entry) = entry_val.as_object() else {
            continue;
        };
        let Some(eid) = entry.get("account_id").and_then(Value::as_str) else {
            continue;
        };
        if !valid_ids.contains(eid) {
            if current.reauth().get(eid).is_some_and(arrived_during_fetch) {
                next_active.insert(prov.clone(), entry_val.clone());
            }
            continue;
        }
        let acc = accessible
            .iter()
            .find(|a| a.get("account_id").and_then(Value::as_str) == Some(eid));
        let was_cleared = current.reauth().contains_key(eid) && !next_reauth.contains_key(eid);
        let mut effective_entry = entry.clone();
        if was_cleared
            && effective_entry.get("state").and_then(Value::as_str) == Some("reauth_required")
        {
            effective_entry.insert("state".to_string(), Value::String("ready".to_string()));
        }

        if let Some(live) = acc {
            let mut merged = entry.clone();
            let label = live
                .get("label")
                .or_else(|| live.get("account_id"))
                .and_then(Value::as_str)
                .unwrap_or(eid);
            merged.insert("label".to_string(), Value::String(label.to_string()));
            let display_state = if next_reauth.contains_key(eid) {
                account_display_state_with_saved_marks(
                    live,
                    Some(&effective_entry),
                    Some(&next_reauth),
                )
            } else {
                account_display_state(live, Some(&effective_entry), None)
            };
            if matches!(entry["state"].as_str(), Some("cooling" | "reauth_required"))
                && live["state"].as_str().is_some_and(|state| {
                    let state = state.trim();
                    !state.is_empty() && state != "cooling"
                })
            {
                merged.remove("pinned_while_cooling");
            }
            merged.insert("state".to_string(), Value::String(display_state));
            let last_ref = live
                .get("last_refresh_at")
                .or_else(|| live.get("refreshed_at"))
                .or_else(|| entry.get("last_refresh_at"))
                .cloned()
                .unwrap_or(Value::Null);
            merged.insert("last_refresh_at".to_string(), last_ref);
            merged.insert(
                "access_token_expires_at".to_string(),
                entry
                    .get("access_token_expires_at")
                    .cloned()
                    .unwrap_or(Value::Null),
            );
            merged.insert(
                "materialized_local".to_string(),
                Value::Bool(
                    !was_cleared
                        && entry.get("materialized_local").and_then(Value::as_bool) == Some(true),
                ),
            );
            if let Some(v) = live.get("five_hour_used_percent").filter(|v| v.is_number()) {
                merged.insert("five_hour_used_percent".to_string(), v.clone());
            }
            if let Some(v) = live.get("five_hour_reset_at").filter(|v| !v.is_null()) {
                merged.insert("five_hour_reset_at".to_string(), v.clone());
            }
            if let Some(v) = live.get("weekly_used_percent").filter(|v| v.is_number()) {
                merged.insert("weekly_used_percent".to_string(), v.clone());
            }
            if let Some(v) = live.get("weekly_reset_at").filter(|v| !v.is_null()) {
                merged.insert("weekly_reset_at".to_string(), v.clone());
            }
            if let Some(email) = account_email_metadata(live) {
                if email.is_string() {
                    merged.insert("is_owner".to_string(), Value::Bool(true));
                }
                merged.insert("provider_email".to_string(), email);
            } else if live["is_owner"] == false || live["shared"] == true {
                merged.remove("provider_email");
            }
            copy_optional_status_cache_fields(live, entry, now, &mut merged);
            next_active.insert(prov.clone(), Value::Object(merged));
        } else {
            next_active.insert(prov.clone(), entry_val.clone());
        }
    }

    if let Some(prev_codex) = current.active_for("codex") {
        let next_codex = next_active.get("codex").and_then(Value::as_object);
        let prev_gw = prev_codex
            .get("managed_codex_gateway")
            .and_then(Value::as_bool)
            == Some(true);
        let next_gw = next_codex
            .and_then(|c| c.get("managed_codex_gateway").and_then(Value::as_bool))
            == Some(true);
        if next_codex.is_none() || (prev_gw && !next_gw) {
            let prev_prov = prev_codex
                .get("previous_codex_model_provider")
                .and_then(Value::as_str);
            let _ = restore_local_codex_gateway_config(env, prev_prov, next_codex.is_none());
        }
    }
    let _ = restore_local_claude_gateway_config(env, None, !next_active.contains_key("claude"));

    let mut next_cooling = Map::new();
    for (prov, val) in current.cooling() {
        if next_providers.iter().any(|p| p == prov) {
            next_cooling.insert(prov.clone(), val.clone());
        }
    }

    let updated = write_locked_cloud_accounts_state(
        &lock,
        &StateUpdate {
            enrolled: !accessible.is_empty(),
            providers: next_providers,
            active: next_active,
            cooling: next_cooling,
            reauth: Some(next_reauth),
            managed_claude_token_hashes: Some(current.managed_claude_token_hashes().to_vec()),
        },
        env,
        Some(now),
        None,
    )
    .unwrap_or_else(|_| current.clone());

    (accessible, updated)
}

fn discard_superseded_rejection(account: &mut Value, selected_state: Option<&str>) {
    let Some(fields) = account.as_object_mut() else {
        return;
    };
    for key in [
        "needs_reauth",
        "reauth_reason",
        "reauth_at",
        "last_refresh_error",
        "auth_error",
        "error_code",
        "reason",
        "code",
        "type",
        "error",
        "detail",
    ] {
        fields.remove(key);
    }
    if fields
        .get("state")
        .and_then(Value::as_str)
        .is_some_and(|state| {
            state.trim().eq_ignore_ascii_case("reauth_required")
                || state.trim().eq_ignore_ascii_case("needs_reauth")
        })
    {
        let state = selected_state
            .filter(|state| *state != "reauth_required")
            .unwrap_or("ready");
        fields.insert("state".to_string(), json!(state));
    }
}

struct StatusRenderContext<'a> {
    current: &'a CloudAccountsState,
    accessible: &'a [Value],
    pending_invites: &'a [Value],
    cloud_reachable: bool,
    active_auto_profiles: &'a [String],
    live_local_sessions: &'a [LiveLocalSession],
    codex_runtime_lines: &'a [String],
    reauth_required: &'a [Value],
    reset_summary: &'a ResetStatusSummary,
    now_ms: i64,
}

fn render_reset_credits_section(reset_summary: &ResetStatusSummary) -> Option<Vec<String>> {
    if !reset_summary.has_any_reset_data() {
        return None;
    }
    let mut lines = vec!["Reset Credits".to_string()];
    struct ResetRow {
        label: String,
        state_tag: String,
        count_str: String,
        exp_str: String,
        billing_note: String,
    }
    let rows: Vec<ResetRow> = reset_summary
        .reset_accounts()
        .iter()
        .map(|item| {
            let count = item
                .get("available_count")
                .and_then(Value::as_i64)
                .unwrap_or(0);
            let count_str = format!("{count} reset{}", if count == 1 { "" } else { "s" });
            let exp_at = item.get("earliest_expires_at").and_then(Value::as_str);
            let exp_utc = format_utc_timestamp(exp_at);
            let exp_in = item.get("earliest_expires_in").and_then(Value::as_str);
            let exp_str = if count > 0 {
                if let Some(in_text) = exp_in {
                    if !exp_utc.is_empty() {
                        format!("expires in {in_text} ({exp_utc})")
                    } else {
                        format!("expires in {in_text}")
                    }
                } else {
                    "no expiry".to_string()
                }
            } else {
                "-".to_string()
            };
            let billing_issue = item
                .get("billing_issue")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let billing_note = if billing_issue {
                let st = item
                    .get("billing_status")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .unwrap_or("issue");
                format!("[billing: {st}]")
            } else if let Some(plan) = item
                .get("plan")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                format!("({plan})")
            } else {
                String::new()
            };
            let label = item
                .get("label")
                .and_then(Value::as_str)
                .unwrap_or("-")
                .to_string();
            let state = item.get("state").and_then(Value::as_str).unwrap_or("ready");
            ResetRow {
                label,
                state_tag: format!("[{state}]"),
                count_str,
                exp_str,
                billing_note,
            }
        })
        .collect();

    if !rows.is_empty() {
        let label_w = rows
            .iter()
            .map(|r| r.label.chars().count())
            .max()
            .unwrap_or(0);
        let state_w = rows
            .iter()
            .map(|r| r.state_tag.chars().count())
            .max()
            .unwrap_or(0);
        let count_w = rows
            .iter()
            .map(|r| r.count_str.chars().count())
            .max()
            .unwrap_or(0);
        for row in &rows {
            let mut parts = vec![
                format!("{:<w$}", row.label, w = label_w),
                format!("{:<w$}", row.state_tag, w = state_w),
                format!("{:<w$}", row.count_str, w = count_w),
                row.exp_str.clone(),
            ];
            if !row.billing_note.is_empty() {
                parts.push(row.billing_note.clone());
            }
            lines.push(format!("  {}", parts.join("  ")).trim_end().to_string());
        }
    }

    if let Some(rec) = reset_summary.recommended_next_reset() {
        let action = rec
            .get("action")
            .and_then(Value::as_str)
            .unwrap_or("wait_until_exhausted");
        let label = rec.get("label").and_then(Value::as_str).unwrap_or("-");
        let reason = rec.get("reason").and_then(Value::as_str).unwrap_or("");
        let command = rec.get("command").and_then(Value::as_str).unwrap_or("");
        let cmd_hint = if action == "wait_until_exhausted" {
            "advisory only".to_string()
        } else {
            format!("advisory only: {command}")
        };
        lines.push(format!(
            "  Recommended next reset: {label} — {reason} ({cmd_hint})"
        ));
    } else {
        lines.push(
            "  Recommended next reset: none (no eligible seats with available reset credits)"
                .to_string(),
        );
    }

    Some(lines)
}

fn format_expiry_alert_tag(tier: &str) -> &'static str {
    match tier {
        "45m" => "[CRITICAL <=45m]",
        "3h" => "[URGENT <=3h]",
        _ => "[WARNING <=24h]",
    }
}

fn render_expiry_alerts_section(expiry_alerts: &[Value]) -> Option<Vec<String>> {
    if expiry_alerts.is_empty() {
        return None;
    }
    let mut lines = vec!["Expiry Alerts".to_string()];
    let tags: Vec<&'static str> = expiry_alerts
        .iter()
        .map(|a| format_expiry_alert_tag(a.get("tier").and_then(Value::as_str).unwrap_or("24h")))
        .collect();
    let tag_w = tags.iter().map(|t| t.len()).max().unwrap_or(0);
    for (idx, alert) in expiry_alerts.iter().enumerate() {
        let count = alert
            .get("available_count")
            .and_then(Value::as_i64)
            .unwrap_or(0);
        let count_str = format!("{count} reset{}", if count == 1 { "" } else { "s" });
        let utc = format_utc_timestamp(alert.get("expires_at").and_then(Value::as_str));
        let exp_in = alert
            .get("expires_in")
            .and_then(Value::as_str)
            .unwrap_or("");
        let when_str = if !utc.is_empty() {
            format!("expires in {exp_in} ({utc})")
        } else {
            format!("expires in {exp_in}")
        };
        let label = alert.get("label").and_then(Value::as_str).unwrap_or("-");
        let advisory = alert.get("advisory").and_then(Value::as_str).unwrap_or("");
        lines.push(format!(
            "  {:<w$}  {label}: {count_str}, {when_str} — {advisory}",
            tags[idx],
            w = tag_w
        ));
    }
    Some(lines)
}

fn render_status_sections(ctx: &StatusRenderContext<'_>) -> String {
    let accessible_ids: BTreeSet<&str> = ctx
        .accessible
        .iter()
        .filter_map(|a| a.get("account_id").and_then(Value::as_str))
        .filter(|s| !s.is_empty())
        .collect();
    let visible_pending_invites: Vec<&Value> = ctx
        .pending_invites
        .iter()
        .filter(|inv| {
            inv.get("account_id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .is_none_or(|id| !accessible_ids.contains(id))
        })
        .collect();

    let status_value = if ctx.current.enrolled() {
        if ctx.cloud_reachable {
            let count_part = format!(
                "{} account{}",
                ctx.accessible.len(),
                if ctx.accessible.len() == 1 { "" } else { "s" }
            );
            let invite_part = if !visible_pending_invites.is_empty() {
                format!(
                    ", {} pending invite{}",
                    visible_pending_invites.len(),
                    if visible_pending_invites.len() == 1 {
                        ""
                    } else {
                        "s"
                    }
                )
            } else {
                String::new()
            };
            format!("enrolled ({count_part}{invite_part})")
        } else {
            "enrolled (offline — cached local state)".to_string()
        }
    } else if ctx.cloud_reachable {
        if !visible_pending_invites.is_empty() {
            format!(
                "not enrolled ({} pending invite{})",
                visible_pending_invites.len(),
                if visible_pending_invites.len() == 1 {
                    ""
                } else {
                    "s"
                }
            )
        } else {
            "not enrolled".to_string()
        }
    } else {
        "not enrolled (offline — cached local state)".to_string()
    };

    let auto_switch_value = if ctx.active_auto_profiles.is_empty() {
        "off"
    } else {
        "on"
    };

    let mut sections: Vec<Vec<String>> = vec![vec![
        "PDD Cloud Accounts".to_string(),
        format!("  {:<12}  {status_value}", "Status:"),
        format!("  {:<12}  {auto_switch_value}", "Auto-switch:"),
    ]];

    if let Some(live_section) = format_live_local_sessions_section(ctx.live_local_sessions) {
        sections.push(live_section);
    }

    if !ctx.codex_runtime_lines.is_empty() {
        let mut rt_section = vec!["Running pdd-codex".to_string()];
        rt_section.extend(ctx.codex_runtime_lines.iter().cloned());
        sections.push(rt_section);
    }

    let mut agy_rows: Vec<(usize, String, String)> = ctx
        .accessible
        .iter()
        .filter(|account| account["provider"] == "agy")
        .filter_map(|account| {
            let label = sanitize_status_text(account["label"].as_str());
            if label.is_empty() {
                return None;
            }
            let raw_state = account_display_state_with_saved_marks(
                account,
                ctx.current.active_for("agy"),
                Some(ctx.current.reauth()),
            );
            let state = sanitize_status_text(Some(&raw_state));
            let state = if state.is_empty() {
                "ready".to_string()
            } else {
                state
            };
            let rank = match state.as_str() {
                "ready" => 0,
                "cooling" => 1,
                "paused" => 2,
                _ => 3,
            };
            Some((rank, label, format!("[{state}]")))
        })
        .collect();
    if !agy_rows.is_empty() {
        agy_rows.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        let label_w = agy_rows
            .iter()
            .map(|(_, label, _)| label.chars().count())
            .max()
            .unwrap_or(0);
        let mut section = vec!["Antigravity Seats".to_string()];
        for (_, label, state_tag) in agy_rows {
            section.push(format!("  {label:<label_w$}  {state_tag}"));
        }
        sections.push(section);
    }

    let active_entries: Vec<(&String, &Map<String, Value>)> = ctx
        .current
        .active()
        .iter()
        .filter_map(|(k, v)| v.as_object().map(|obj| (k, obj)))
        .collect();
    if !active_entries.is_empty() {
        struct ActiveRow {
            prov: String,
            label: String,
            state_tag: String,
            access: String,
            quota: String,
            lease_line: String,
            resets_line: String,
            billing_line: String,
            extra_credits_line: String,
            reset_mode_line: String,
        }
        let rows: Vec<ActiveRow> = active_entries
            .iter()
            .map(|(prov, entry)| {
                let eid = entry
                    .get("account_id")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty());
                let live_acc = eid.and_then(|id| {
                    ctx.accessible
                        .iter()
                        .find(|a| a.get("account_id").and_then(Value::as_str) == Some(id))
                });
                let raw_state = match live_acc {
                    Some(la) => account_display_state_with_saved_marks(
                        la,
                        Some(entry),
                        Some(ctx.current.reauth()),
                    ),
                    None => entry
                        .get("state")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .unwrap_or("ready")
                        .to_string(),
                };
                let disp_state = {
                    let s = sanitize_status_text(Some(&raw_state));
                    if s.is_empty() {
                        "ready".to_string()
                    } else {
                        s
                    }
                };
                let access = {
                    let from_live = live_acc.map(format_seat_access).unwrap_or_default();
                    if !from_live.is_empty() {
                        from_live
                    } else {
                        format_seat_access(&Value::Object((*entry).clone()))
                    }
                };
                let quota = format_status_quota(
                    live_acc
                        .and_then(|a| a.get("five_hour_used_percent").and_then(Value::as_f64))
                        .or_else(|| entry.get("five_hour_used_percent").and_then(Value::as_f64)),
                    live_acc
                        .and_then(|a| a.get("five_hour_reset_at").and_then(Value::as_str))
                        .or_else(|| entry.get("five_hour_reset_at").and_then(Value::as_str)),
                    live_acc
                        .and_then(|a| a.get("weekly_used_percent").and_then(Value::as_f64))
                        .or_else(|| entry.get("weekly_used_percent").and_then(Value::as_f64)),
                    live_acc
                        .and_then(|a| a.get("weekly_reset_at").and_then(Value::as_str))
                        .or_else(|| entry.get("weekly_reset_at").and_then(Value::as_str)),
                );
                let exp_iso = live_acc
                    .and_then(|a| a.get("access_token_expires_at").and_then(Value::as_str))
                    .or_else(|| entry.get("access_token_expires_at").and_then(Value::as_str))
                    .or_else(|| entry.get("expires_at").and_then(Value::as_str));
                let lease_line = format_expiry_remaining(exp_iso, ctx.now_ms);
                let fallback_seat_val = Value::Object((*entry).clone());
                let seat_source = live_acc.unwrap_or(&fallback_seat_val);
                let resets_line =
                    extract_account_reset_credits(seat_source, ctx.now_ms).format_countdown();
                let billing_line = extract_account_billing_status(seat_source).format_line();
                let extra_credits_line = extract_extra_credits_display(seat_source)
                    .map(|ec| {
                        let status_word = match ec.indicator {
                            ExtraCreditsIndicator::Active => "active",
                            ExtraCreditsIndicator::Eligible => "eligible",
                            ExtraCreditsIndicator::Off => "off",
                            ExtraCreditsIndicator::Blocked => "blocked",
                        };
                        match ec.balance {
                            Some(bal) => format!("{status_word} (balance: {bal})"),
                            None => status_word.to_string(),
                        }
                    })
                    .unwrap_or_default();
                let reset_mode_line = match extract_reset_credits_mode(seat_source) {
                    Some("auto") => "auto".to_string(),
                    Some("expiring_only") => "expiring_only".to_string(),
                    _ => String::new(),
                };
                let prov_clean = {
                    let s = sanitize_status_text(Some(prov));
                    if s.is_empty() {
                        "unknown".to_string()
                    } else {
                        s
                    }
                };
                let label_clean = {
                    let s1 = sanitize_status_text(entry.get("label").and_then(Value::as_str));
                    if !s1.is_empty() {
                        s1
                    } else {
                        let s2 =
                            sanitize_status_text(entry.get("account_id").and_then(Value::as_str));
                        if !s2.is_empty() {
                            s2
                        } else {
                            "-".to_string()
                        }
                    }
                };
                ActiveRow {
                    prov: prov_clean,
                    label: label_clean,
                    state_tag: format!("[{disp_state}]"),
                    access,
                    quota,
                    lease_line,
                    resets_line,
                    billing_line,
                    extra_credits_line,
                    reset_mode_line,
                }
            })
            .collect();

        let prov_w = rows
            .iter()
            .map(|r| r.prov.chars().count())
            .max()
            .unwrap_or(0);
        let label_w = rows
            .iter()
            .map(|r| r.label.chars().count())
            .max()
            .unwrap_or(0);
        let state_w = rows
            .iter()
            .map(|r| r.state_tag.chars().count())
            .max()
            .unwrap_or(0);
        let mut seat_lines = vec!["Active Seats".to_string()];
        for (idx, row) in rows.iter().enumerate() {
            if idx > 0 {
                seat_lines.push(String::new());
            }
            let mut header_parts = vec![
                format!("{:<w$}", row.prov, w = prov_w),
                format!("{:<w$}", row.label, w = label_w),
                format!("{:<w$}", row.state_tag, w = state_w),
            ];
            if !row.access.is_empty() {
                header_parts.push(row.access.clone());
            }
            seat_lines.push(
                format!("  {}", header_parts.join("  "))
                    .trim_end()
                    .to_string(),
            );
            seat_lines.push(format!("    {:<10}  {}", "Quota:", row.quota));
            seat_lines.push(format!("    {:<10}  {}", "Lease:", row.lease_line));
            if !row.resets_line.is_empty() {
                seat_lines.push(format!("    {:<10}  {}", "Resets:", row.resets_line));
            }
            if !row.billing_line.is_empty() {
                seat_lines.push(format!("    {:<10}  {}", "Billing:", row.billing_line));
            }
            if !row.extra_credits_line.is_empty() {
                seat_lines.push(format!(
                    "    {:<10}  {}",
                    "Credits:", row.extra_credits_line
                ));
            }
            if !row.reset_mode_line.is_empty() {
                seat_lines.push(format!(
                    "    {:<10}  {}",
                    "Reset mode:", row.reset_mode_line
                ));
            }
        }
        sections.push(seat_lines);
    } else if ctx.current.enrolled() {
        sections.push(vec!["Active Seats".to_string(), "  None".to_string()]);
    }

    if let Some(reset_section) = render_reset_credits_section(ctx.reset_summary) {
        sections.push(reset_section);
    }

    let policy_rows: Vec<(String, Vec<String>)> = ctx
        .accessible
        .iter()
        .filter_map(|acc| {
            let mut tags = Vec::new();
            if let Some(ec) = extract_extra_credits_display(acc) {
                let word = match ec.indicator {
                    ExtraCreditsIndicator::Active => "extra-credits active",
                    ExtraCreditsIndicator::Eligible => "extra-credits eligible",
                    ExtraCreditsIndicator::Off => "extra-credits off",
                    ExtraCreditsIndicator::Blocked => "extra-credits blocked",
                };
                match ec.balance {
                    Some(bal) => tags.push(format!("{word} (balance: {bal})")),
                    None => tags.push(word.to_string()),
                }
            }
            if let Some(mode) = extract_reset_credits_mode(acc) {
                if matches!(mode, "auto" | "expiring_only") {
                    tags.push(format!("reset-credits: {mode}"));
                }
            }
            if tags.is_empty() {
                return None;
            }
            let lbl = sanitize_status_text(
                acc.get("label")
                    .or_else(|| acc.get("account_id"))
                    .and_then(Value::as_str),
            );
            let lbl = if lbl.is_empty() { "-".to_string() } else { lbl };
            Some((lbl, tags))
        })
        .collect();
    if !policy_rows.is_empty() {
        let lbl_w = policy_rows
            .iter()
            .map(|(l, _)| l.chars().count())
            .max()
            .unwrap_or(0);
        let mut pol_lines = vec!["Credits & Reset Policy".to_string()];
        for (lbl, tags) in policy_rows {
            pol_lines.push(format!("  {lbl:<lbl_w$}  {}", tags.join(" · ")));
        }
        sections.push(pol_lines);
    }

    if let Some(alert_section) = render_expiry_alerts_section(ctx.reset_summary.expiry_alerts()) {
        sections.push(alert_section);
    }

    let billing_issues = ctx.reset_summary.billing_issues();
    if !ctx.reauth_required.is_empty() || !billing_issues.is_empty() {
        let mut action_lines = vec!["Action Required".to_string()];
        for item in ctx.reauth_required {
            let prov = {
                let s = sanitize_status_text(item.get("provider").and_then(Value::as_str));
                if s.is_empty() {
                    "codex".to_string()
                } else {
                    s
                }
            };
            let label = {
                let s1 = sanitize_status_text(item.get("label").and_then(Value::as_str));
                if !s1.is_empty() {
                    s1
                } else {
                    let s2 = sanitize_status_text(item.get("account_id").and_then(Value::as_str));
                    if !s2.is_empty() {
                        s2
                    } else {
                        "-".to_string()
                    }
                }
            };
            action_lines.push(format!("  Re-authenticate \"{label}\" ({prov}):"));
            action_lines.push(format!(
                "    pdd accounts add --provider {prov} --label {label} --replace"
            ));
            if let Some(email) = item["provider_email"].as_str() {
                action_lines.push(format!("    Sign-in email: {email}"));
            }
            let item_id = item.get("account_id").and_then(Value::as_str);
            let raw_reason = extract_reauth_reason(item).or_else(|| {
                let acc = item_id.and_then(|id| {
                    ctx.accessible
                        .iter()
                        .find(|a| a.get("account_id").and_then(Value::as_str) == Some(id))
                })?;
                let owned = account_provider_email(acc).is_some() || is_owned_account(acc);
                extract_effective_reauth_reason(acc, owned)
            });
            let since = extract_reauth_at(item)
                .as_deref()
                .map(|iso| format_utc_timestamp(Some(iso)))
                .filter(|s| !s.is_empty());
            if let Some(raw) = raw_reason {
                let human = humanize_reauth_reason(&raw);
                if !human.is_empty() {
                    match since {
                        Some(ts) => action_lines.push(format!("    Reason: {human} (since {ts})")),
                        None => action_lines.push(format!("    Reason: {human}")),
                    }
                    if let Some(hint) = reauth_reason_action_hint(&raw, Some(&prov)) {
                        action_lines.push(format!("    Hint: {hint}"));
                    }
                } else if let Some(ts) = since {
                    action_lines.push(format!("    Re-auth since: {ts}"));
                }
            } else if let Some(ts) = since {
                action_lines.push(format!("    Re-auth since: {ts}"));
            }
        }
        for item in billing_issues {
            let label = item.get("label").and_then(Value::as_str).unwrap_or("-");
            let prov = item
                .get("provider")
                .and_then(Value::as_str)
                .unwrap_or("codex");
            let billing_info = AccountBillingStatus::from_issue_item(item);
            let detail_text = billing_info.format_line();
            action_lines.push(format!(
                "  Billing issue on \"{label}\" ({prov}): {detail_text}"
            ));
            action_lines
                .push("    Update payment method before using or resetting this seat.".to_string());
        }
        sections.push(action_lines);
    }

    sections
        .into_iter()
        .map(|s| s.join("\n"))
        .collect::<Vec<_>>()
        .join("\n\n")
}

/// Optional overrides for `run_status_command_with_options`.
pub struct StatusCommandOptions<'a> {
    pub json_mode: bool,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub now_ms: Option<i64>,
    pub tmp_root: Option<&'a Path>,
    pub uid: Option<u32>,
    pub expected_uid: Option<Option<u32>>,
    pub is_pid_alive: Option<&'a dyn Fn(u32) -> bool>,
}

pub fn run_status_command(
    json_mode: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    now_ms: Option<i64>,
) -> (i32, String) {
    run_status_command_with_options(&StatusCommandOptions {
        json_mode,
        cwd,
        env,
        now_ms,
        tmp_root: None,
        uid: None,
        expected_uid: None,
        is_pid_alive: None,
    })
}

pub fn run_status_command_with_options(opts: &StatusCommandOptions<'_>) -> (i32, String) {
    let fetch_started_ms = now_epoch_ms();
    let listed = fetch_accounts_list(opts.cwd, opts.env, true);
    let now = opts.now_ms.unwrap_or_else(now_epoch_ms);
    let cloud_reachable = listed.is_ok();
    let (accessible, pending_invites, current) = match listed {
        Ok(listed) => {
            let (accounts, invites) = listed.into_parts();
            let (accessible, current) =
                reconcile_listed_state(&accounts, opts.env, now, Some(fetch_started_ms));
            (accessible, invites, current)
        }
        Err(_) => (Vec::new(), Vec::new(), read_cloud_accounts_state(opts.env)),
    };

    let codex_home_path = pdd_managed_codex_home(opts.env);
    let codex_auth_present =
        fs::metadata(managed_codex_auth_path(opts.env)).is_ok_and(|m| m.file_type().is_file());
    let codex_config_present =
        fs::metadata(managed_codex_config_path(opts.env)).is_ok_and(|m| m.file_type().is_file());
    let active_auto_profiles: Vec<String> = shell_profile_entries(opts.env, false)
        .into_iter()
        .filter(|e| {
            fs::read_to_string(e.path())
                .map(|s| has_auto_switch_block(&s))
                .unwrap_or(false)
        })
        .map(|e| e.path().display().to_string())
        .collect();

    let runtime_leases = read_live_codex_runtime_leases_with_options(&ReadLiveCodexLeasesOptions {
        env: opts.env,
        tmp_root: opts.tmp_root,
        uid: opts.uid,
        expected_uid: opts.expected_uid,
        is_pid_alive: opts.is_pid_alive,
    });
    let runtime_summary =
        summarize_codex_runtime_status(&runtime_leases, &accessible, current.active().get("codex"));
    let live_local_sessions = collect_live_local_sessions_with_checker(
        opts.env,
        now,
        opts.is_pid_alive
            .unwrap_or(&crate::wrappers::session::default_is_pid_alive),
    );

    let mut reauth_required: Vec<Value> = Vec::new();
    for acc in &accessible {
        let prov = acc.get("provider").and_then(Value::as_str).unwrap_or("");
        if account_display_state_with_saved_marks(
            acc,
            current.active_for(prov),
            Some(current.reauth()),
        ) == "reauth_required"
        {
            let aid = acc.get("account_id").and_then(Value::as_str).unwrap_or("");
            let lbl = acc.get("label").and_then(Value::as_str).unwrap_or(aid);
            reauth_required.push(json!({
                "account_id": aid,
                "label": lbl,
                "provider": prov,
                "provider_email": account_email_metadata(acc),
                "reauth_reason": extract_reauth_reason(acc),
                "reauth_at": extract_reauth_at(acc),
            }));
        }
    }
    for (prov, entry_val) in current.active() {
        if let Some(entry) = entry_val.as_object() {
            if entry.get("state").and_then(Value::as_str) == Some("reauth_required") {
                let aid = entry
                    .get("account_id")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                if !reauth_required
                    .iter()
                    .any(|r| r.get("account_id").and_then(Value::as_str) == Some(aid))
                {
                    let lbl = entry.get("label").and_then(Value::as_str).unwrap_or(aid);
                    reauth_required.push(json!({
                        "account_id": aid,
                        "label": lbl,
                        "provider": prov,
                        "provider_email": entry.get("provider_email"),
                        "reauth_reason": extract_reauth_reason(entry_val),
                        "reauth_at": extract_reauth_at(entry_val),
                    }));
                }
            }
        }
    }

    let normalized_accounts: Vec<Value> = accessible
        .iter()
        .map(|acc| {
            let prov = acc.get("provider").and_then(Value::as_str).unwrap_or("");
            let disp_state = account_display_state_with_saved_marks(
                acc,
                current.active_for(prov),
                Some(current.reauth()),
            );
            let credits = extract_account_reset_credits(acc, now);
            let billing = extract_account_billing_status(acc);
            let mut obj = acc.as_object().cloned().unwrap_or_default();
            obj.insert("state".to_string(), Value::String(disp_state.clone()));
            let owned = account_provider_email(acc).is_some() || is_owned_account(acc);
            insert_reauth_json_fields(&mut obj, acc, &disp_state, owned);
            if let Some(email) = account_email_metadata(acc) {
                obj.insert("provider_email".to_string(), email);
            }
            obj.insert(
                "reset_credits_available".to_string(),
                credits
                    .available_count()
                    .map(Value::from)
                    .unwrap_or(Value::Null),
            );
            obj.insert(
                "next_reset_credit_expires_at".to_string(),
                credits
                    .earliest_expires_at()
                    .map(|s| Value::String(s.to_string()))
                    .unwrap_or(Value::Null),
            );
            obj.insert(
                "billing_status".to_string(),
                billing
                    .status()
                    .map(|s| Value::String(s.to_string()))
                    .unwrap_or(Value::Null),
            );
            with_left_percent_fields(&Value::Object(obj))
        })
        .collect();

    let offline_summary_accounts: Vec<Value> = if cloud_reachable {
        Vec::new()
    } else {
        current
            .active()
            .iter()
            .filter_map(|(prov, entry)| {
                let mut obj = entry.as_object()?.clone();
                obj.entry("provider".to_string())
                    .or_insert_with(|| Value::String(prov.clone()));
                Some(Value::Object(obj))
            })
            .collect()
    };
    let summary_source: &[Value] = if cloud_reachable {
        &normalized_accounts
    } else {
        &offline_summary_accounts
    };
    let reset_summary = summarize_accounts_reset_status(summary_source, now);

    if opts.json_mode {
        let payload = json!({
            "enrolled": current.enrolled(),
            "cloud_reachable": cloud_reachable,
            "providers": current.providers(),
            "codex_home": {
                "path": codex_home_path.to_string_lossy(),
                "materialized": codex_auth_present && codex_config_present,
                "auth_present": codex_auth_present,
                "config_present": codex_config_present,
            },
            "auto_switch": {
                "enabled": !active_auto_profiles.is_empty(),
                "profiles": active_auto_profiles,
            },
            "codex_runtime": runtime_summary.codex_runtime(),
            "live_sessions": live_local_sessions.iter().map(LiveLocalSession::to_json).collect::<Vec<_>>(),
            "active": with_left_percent_active_map(current.active(), &[]),
            "cooling": current.cooling(),
            "reauth_required": reauth_required,
            "billing_issues": reset_summary.billing_issues(),
            "reset_credits": reset_summary.to_reset_credits_json(),
            "expiry_alerts": reset_summary.expiry_alerts(),
            "recommended_next_reset": reset_summary.recommended_next_reset(),
            "accounts": normalized_accounts,
            "pending_invites": pending_invites,
        });
        let body = serde_json::to_string_pretty(&redact_json_value(&payload, &[]))
            .unwrap_or_else(|_| "{}".to_string());
        return (0, body);
    }

    let message = render_status_sections(&StatusRenderContext {
        current: &current,
        accessible: &accessible,
        pending_invites: &pending_invites,
        cloud_reachable,
        active_auto_profiles: &active_auto_profiles,
        live_local_sessions: &live_local_sessions,
        codex_runtime_lines: runtime_summary.lines(),
        reauth_required: &reauth_required,
        reset_summary: &reset_summary,
        now_ms: now,
    });
    (0, redact_secrets(&message, &[]))
}

pub fn sync_state_after_account_removal(
    account: &Value,
    accounts: &[Value],
    env: &BTreeMap<String, String>,
) -> Result<(), Vec<String>> {
    sync_state_after_account_removal_with_retry(account, accounts, env, false)
}

pub(super) fn sync_state_after_account_removal_with_retry(
    account: &Value,
    accounts: &[Value],
    env: &BTreeMap<String, String>,
    retain_removed_active_for_retry: bool,
) -> Result<(), Vec<String>> {
    let mut failures = Vec::new();
    let lock = match lock_cloud_accounts_state(env) {
        Ok(lock) => lock,
        Err(_) => {
            failures.push("accounts state lock".to_string());
            return Err(failures);
        }
    };
    let current = read_cloud_accounts_state(env);
    let removed_id = account
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("");
    let removed_provider = account
        .get("provider")
        .and_then(Value::as_str)
        .unwrap_or("");
    let remaining: Vec<&Value> = accounts
        .iter()
        .filter(|a| {
            a.get("account_id").and_then(Value::as_str) != Some(removed_id)
                && a.get("revoked").and_then(Value::as_bool) != Some(true)
        })
        .collect();
    let remaining_ids: BTreeSet<&str> = remaining
        .iter()
        .filter_map(|a| a.get("account_id").and_then(Value::as_str))
        .collect();
    let mut next_providers = Vec::new();
    for a in &remaining {
        if let Some(p) = a
            .get("provider")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            if !next_providers.iter().any(|x| x == p) {
                next_providers.push(p.to_string());
            }
        }
    }

    let mut next_active = Map::new();
    for (prov, entry) in current.active() {
        if let Some(aid) = entry.get("account_id").and_then(Value::as_str) {
            if aid != removed_id && remaining_ids.contains(aid) {
                next_active.insert(prov.clone(), entry.clone());
            }
        }
    }

    let mut retained_uncleaned_active = false;
    let make_retry_entry = |provider: &str| {
        let mut obj = Map::new();
        obj.insert(
            "account_id".to_string(),
            Value::String(removed_id.to_string()),
        );
        let lbl = account
            .get("label")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .unwrap_or(removed_id);
        obj.insert("label".to_string(), Value::String(lbl.to_string()));
        obj.insert("provider".to_string(), Value::String(provider.to_string()));
        if let Some(owner) = account.get("is_owner").and_then(Value::as_bool) {
            obj.insert("is_owner".to_string(), Value::Bool(owner));
        }
        Value::Object(obj)
    };
    let prev_codex = current.active_for("codex");
    let prev_codex_matches_removed =
        prev_codex.and_then(|c| c.get("account_id").and_then(Value::as_str)) == Some(removed_id);
    let next_codex = next_active.get("codex").and_then(Value::as_object);
    let prev_gw = prev_codex.and_then(|c| c.get("managed_codex_gateway").and_then(Value::as_bool))
        == Some(true);
    let next_gw = next_codex.and_then(|c| c.get("managed_codex_gateway").and_then(Value::as_bool))
        == Some(true);
    if (next_codex.is_none() && (removed_provider == "codex" || prev_codex_matches_removed))
        || (prev_gw && !next_gw && (removed_provider == "codex" || prev_codex_matches_removed))
    {
        let prev_prov = prev_codex.and_then(|c| {
            c.get("previous_codex_model_provider")
                .and_then(Value::as_str)
        });
        if restore_local_codex_gateway_config(env, prev_prov, next_codex.is_none()).is_err() {
            failures.push("managed Codex credentials".to_string());
            if !next_active.contains_key("codex") {
                let retained = prev_codex
                    .map(|p| Value::Object(p.clone()))
                    .unwrap_or_else(|| make_retry_entry("codex"));
                next_active.insert("codex".to_string(), retained);
                if !next_providers.iter().any(|p| p == "codex") {
                    next_providers.push("codex".to_string());
                }
                retained_uncleaned_active = true;
            }
        }
    }
    let prev_claude = current.active_for("claude");
    let prev_claude_matches_removed =
        prev_claude.and_then(|c| c.get("account_id").and_then(Value::as_str)) == Some(removed_id);
    if !next_active.contains_key("claude")
        && (removed_provider == "claude" || prev_claude_matches_removed)
        && restore_local_claude_gateway_config(env, None, true).is_err()
    {
        failures.push("managed Claude credentials".to_string());
        let retained = prev_claude
            .map(|p| Value::Object(p.clone()))
            .unwrap_or_else(|| make_retry_entry("claude"));
        next_active.insert("claude".to_string(), retained);
        if !next_providers.iter().any(|p| p == "claude") {
            next_providers.push("claude".to_string());
        }
        retained_uncleaned_active = true;
    }

    if retain_removed_active_for_retry
        && !removed_provider.is_empty()
        && !next_active.contains_key(removed_provider)
    {
        if let Some(prev) = current.active_for(removed_provider) {
            if prev.get("account_id").and_then(Value::as_str) == Some(removed_id) {
                next_active.insert(removed_provider.to_string(), Value::Object(prev.clone()));
                if !next_providers.iter().any(|p| p == removed_provider) {
                    next_providers.push(removed_provider.to_string());
                }
                retained_uncleaned_active = true;
            }
        }
    }

    let mut next_cooling = Map::new();
    for (prov, val) in current.cooling() {
        if next_providers.iter().any(|p| p == prov) {
            next_cooling.insert(prov.clone(), val.clone());
        }
    }
    let mut next_reauth = Map::new();
    for (aid, val) in current.reauth() {
        if aid != removed_id && remaining_ids.contains(aid.as_str()) {
            next_reauth.insert(aid.clone(), val.clone());
        }
    }

    let update = StateUpdate {
        enrolled: !remaining.is_empty() || retained_uncleaned_active,
        providers: next_providers,
        active: next_active,
        cooling: next_cooling,
        reauth: Some(next_reauth),
        managed_claude_token_hashes: Some(current.managed_claude_token_hashes().to_vec()),
    };
    if write_locked_cloud_accounts_state_pruning_clearances(&lock, &update, env, &remaining_ids)
        .is_err()
    {
        failures.push("accounts state".to_string());
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures)
    }
}

fn target_matches_local_seat(target: &str, account_id: Option<&str>, label: Option<&str>) -> bool {
    let target = target.trim();
    if target.is_empty() {
        return false;
    }
    if account_id.is_some_and(|id| id == target) {
        return true;
    }
    let Some(lbl) = label.filter(|s| !s.is_empty()) else {
        return false;
    };
    if lbl == target || lbl.eq_ignore_ascii_case(target) {
        return true;
    }
    let sanitized = sanitize_label(target, "");
    !sanitized.is_empty()
        && (lbl.to_ascii_lowercase() == sanitized || sanitize_label(lbl, "") == sanitized)
}

fn collect_local_stale_candidates(
    target: &str,
    provider_filter: Option<&str>,
    env: &BTreeMap<String, String>,
) -> Vec<Value> {
    let mut out = Vec::new();
    let uid = Some(current_uid());
    let state = read_cloud_accounts_state(env);

    for (prov, entry) in state.active() {
        if provider_filter.is_some_and(|p| p != prov) {
            continue;
        }
        let aid = entry.get("account_id").and_then(Value::as_str);
        let lbl = entry.get("label").and_then(Value::as_str);
        if target_matches_local_seat(target, aid, lbl) {
            let mut val = entry.clone();
            if let Some(obj) = val.as_object_mut() {
                obj.entry("provider".to_string())
                    .or_insert_with(|| Value::String(prov.clone()));
            }
            out.push(val);
        }
    }

    if out.is_empty()
        && (state.reauth().contains_key(target) || state.sign_in_clearances().contains_key(target))
    {
        out.push(json!({
            "account_id": target,
            "label": target,
            "provider": provider_filter.unwrap_or(""),
        }));
    }

    let mut push_from_lease = |provider: &str, meta: &Map<String, Value>| {
        if provider_filter.is_some_and(|p| p != provider) {
            return;
        }
        let aid = meta.get("account_id").and_then(Value::as_str);
        let lbl = meta.get("label").and_then(Value::as_str);
        if target_matches_local_seat(target, aid, lbl) {
            let id = aid.unwrap_or(target);
            let already = out.iter().any(|existing| {
                existing.get("provider").and_then(Value::as_str) == Some(provider)
                    && existing.get("account_id").and_then(Value::as_str) == Some(id)
            });
            if !already {
                let mut obj = Map::new();
                obj.insert("account_id".to_string(), Value::String(id.to_string()));
                obj.insert(
                    "label".to_string(),
                    Value::String(lbl.unwrap_or(id).to_string()),
                );
                obj.insert("provider".to_string(), Value::String(provider.to_string()));
                if let Some(owner) = meta.get("is_owner").and_then(Value::as_bool) {
                    obj.insert("is_owner".to_string(), Value::Bool(owner));
                }
                out.push(Value::Object(obj));
            }
        }
    };

    if provider_filter.is_none_or(|p| p == "codex") {
        let codex_root = resolve_absolute(&resolve_codex_runtime_root(env, None));
        let codex_shared = shared_codex_runtime_dir_path(env, None, uid);
        if is_safe_readable_dir(&codex_root, uid) && is_safe_readable_dir(&codex_shared, uid) {
            if let Some(meta) = read_safe_json_regular_file(&codex_shared.join("lease.json"), uid) {
                push_from_lease("codex", &meta);
            }
        }
        let cache_dir = codex_cache_dir_path(env);
        if is_safe_readable_dir(&cache_dir, uid) {
            if let Ok(entries) = fs::read_dir(&cache_dir) {
                for ent in entries.flatten() {
                    let name = ent.file_name().to_string_lossy().into_owned();
                    if !name.ends_with(".json") || name == "epochs.json" {
                        continue;
                    }
                    if let Some(meta) = read_safe_json_regular_file(&ent.path(), uid) {
                        if meta.get("account_id").and_then(Value::as_str) == Some(target) {
                            push_from_lease("codex", &meta);
                            break;
                        }
                    }
                }
            }
        }
    }

    if provider_filter.is_none_or(|p| p == "claude") {
        let claude_root = resolve_claude_runtime_root(env);
        let claude_shared = shared_claude_runtime_dir(env, None);
        if is_safe_readable_dir(&claude_root, uid) && is_safe_readable_dir(&claude_shared, uid) {
            for path in [
                claude_shared
                    .join(SHARED_CLAUDE_RUNTIME_VERSION)
                    .join("lease.json"),
                claude_shared.join("lease.json"),
            ] {
                if let Some(meta) = read_safe_json_regular_file(&path, uid) {
                    push_from_lease("claude", &meta);
                }
            }
        }
    }

    if provider_filter.is_none_or(|p| p == "agy") {
        let agy_root = resolve_absolute(&resolve_pdd_state_base(env).join("agy-runtime"));
        if is_safe_readable_dir(&agy_root, uid) {
            let shared_group = read_safe_json_regular_file(&agy_root.join("shared.json"), uid)
                .and_then(|m| {
                    m.get("group")
                        .and_then(Value::as_str)
                        .map(|g| format!("lease-{g}"))
                });
            if let Ok(entries) = fs::read_dir(&agy_root) {
                for ent in entries.flatten() {
                    let name = ent.file_name().to_string_lossy().into_owned();
                    if !name.starts_with("lease-") {
                        continue;
                    }
                    let dir = ent.path();
                    if !is_safe_readable_dir(&dir, uid) {
                        continue;
                    }
                    let is_shared_ptr = shared_group.as_deref() == Some(name.as_str());
                    let is_live = matches!(
                        has_live_pids_readonly(&dir.join("pids"), &default_is_pid_alive),
                        Ok(true)
                    );
                    if !is_shared_ptr && is_live {
                        continue;
                    }
                    if let Some(meta) = read_safe_json_regular_file(&dir.join("lease.json"), uid) {
                        push_from_lease("agy", &meta);
                    }
                }
            }
        }
    }

    out
}

pub(super) fn find_local_stale_account_for_cleanup(
    target: &str,
    provider_filter: Option<&str>,
    env: &BTreeMap<String, String>,
) -> Option<Value> {
    let candidates = collect_local_stale_candidates(target, provider_filter, env);
    if candidates.len() == 1 {
        return candidates.into_iter().next();
    }
    None
}

pub(super) fn has_local_reference_to_account(
    account: &Value,
    env: &BTreeMap<String, String>,
) -> bool {
    let provider = account
        .get("provider")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty());
    let aid = account
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("");
    let lbl = account.get("label").and_then(Value::as_str).unwrap_or("");
    (!aid.is_empty() && !collect_local_stale_candidates(aid, provider, env).is_empty())
        || (!lbl.is_empty() && !collect_local_stale_candidates(lbl, provider, env).is_empty())
}
