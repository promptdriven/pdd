// Prompt: prompts/cli/accounts-cli.prompt.md

//! Top-level `pdd accounts ...` subcommand dispatch matching `src/accounts/cli-dispatch.mjs`.

pub mod agy_auth;
pub mod auto_switch;
pub mod enroll;
mod enroll_upload;
pub mod format;
pub mod import_auth;
mod listing;
pub mod policy;
pub mod reset;
pub mod reset_advisory;
pub mod share;
pub mod status_sync;
pub mod why;

use auto_switch::{cleanup_installed_auto_switch_blocks, format_auto_switch_cleanup_notice};
use enroll::{
    apply_materialized_lease, apply_materialized_lease_with_selection, enroll_or_import_account,
    has_local_materialized_file, EnrollCommandInput,
};
use format::{
    account_display_state, account_display_state_with_saved_marks, account_email_metadata,
    account_provider_email, format_account_quota_summary, format_reauth_show_lines,
    insert_reauth_json_fields, quote_shell_arg_portable, sanitize_label, sanitize_status_text,
    with_left_percent_active_map, with_left_percent_fields, SeatCheckAges,
};
use listing::render_accounts_table_with_usage;
use listing::sessions::{
    collect_live_local_sessions, run_whoami_command, selection_state_for_seat,
    summarize_live_seats, LiveLocalSession,
};
use policy::{run_policy_command, PolicyCommandInput};
use reset::{run_reset_command, ResetCommandInput};
use share::{
    apply_share_payloads_to_accounts, build_unshare_payloads, confirm_seat_absent_remotely,
    fetch_accounts_list, format_cleanup_failure_message, format_non_owner_remove_hint,
    is_non_owner_account, is_non_owner_delete_error, is_owned_account, parse_with_targets,
    resolve_account, resolve_account_from_listed, resolve_share_payloads,
};
use status_sync::{
    accessible_accounts, find_local_stale_account_for_cleanup, has_local_reference_to_account,
    reconcile_listed_state, run_status_command, sync_state_after_account_removal_with_retry,
};
use why::render_accounts_why;

use crate::cloud::classify::{
    extract_error_account_id, is_account_reauth_unresolved, is_reauth_required_account,
    is_reauth_required_error,
};
use crate::cloud::client::{
    cloud_accounts_request, encode_path_segment, get_cloud_account, set_cloud_account_interpreter,
    should_retry_cloud_failure, CloudRequestOptions,
};
use crate::cloud::state::{
    lock_cloud_accounts_state, mark_local_account_reauth_required, read_cloud_accounts_state,
    write_cloud_accounts_state, write_locked_cloud_accounts_state, SaveLeaseMetadataOptions,
    StateUpdate,
};
use crate::codex_proxy::purge_codex_catalog_cache_for_account_checked;
use crate::config::claude_gateway::restore_local_claude_gateway_config;
use crate::config::codex_gateway::restore_local_codex_gateway_config;
use crate::core::types::{now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError};
use crate::leases::{lease_cloud_account, LeaseRequest};
use crate::wrappers::agy::{invalidate_shared_agy_lease, purge_idle_agy_leases_for_account};
use crate::wrappers::claude::invalidate_shared_claude_lease;
use crate::wrappers::codex_session::invalidate_shared_codex_lease;
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{self, Read};
use std::path::Path;

const AUTO_CLEANUP_SUBCOMMANDS: &[&str] =
    &["list", "status", "add", "import", "use", "next", "accept"];

#[derive(Debug, Clone)]
pub enum AccountsOptionValue {
    Flag(bool),
    Text(String),
}

impl AccountsOptionValue {
    pub fn is_true(&self) -> bool {
        matches!(self, Self::Flag(true))
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Text(s) => Some(s.as_str()),
            Self::Flag(_) => None,
        }
    }
}

pub struct AccountsCliInput<'a> {
    pub command_id: &'a str,
    pub operands: &'a [String],
    pub options: &'a BTreeMap<String, AccountsOptionValue>,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub stdin_is_tty: bool,
    pub stdout_is_tty: bool,
    pub stdin_text: Option<&'a str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccountsCliResult {
    exit_code: i32,
    message: String,
    is_json_report: bool,
}

impl AccountsCliResult {
    pub fn new(exit_code: i32, message: impl Into<String>) -> Self {
        Self {
            exit_code,
            message: message.into(),
            is_json_report: false,
        }
    }

    /// A JSON report that a script reads from stdout, whatever the exit code is.
    fn json_report(exit_code: i32, message: impl Into<String>) -> Self {
        Self {
            is_json_report: true,
            ..Self::new(exit_code, message)
        }
    }

    /// The message goes to stdout after a success and for a JSON report, else to stderr.
    pub fn goes_to_stdout(&self) -> bool {
        self.exit_code == 0 || self.is_json_report
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

fn opt_flag(options: &BTreeMap<String, AccountsOptionValue>, key: &str) -> bool {
    options.get(key).is_some_and(AccountsOptionValue::is_true)
}

fn invalidate_seat_runtime(provider: &str, env: &BTreeMap<String, String>) {
    let result = match provider {
        "agy" => invalidate_shared_agy_lease(env),
        "claude" => invalidate_shared_claude_lease(env),
        "codex" => invalidate_shared_codex_lease(env),
        _ => return,
    };
    if result.is_err() {
        eprintln!("Warning: could not clear the shared {provider} lease cache.");
    }
}

fn invalidate_all_seat_runtimes(env: &BTreeMap<String, String>) {
    for provider in crate::core::types::CLOUD_PROVIDERS {
        invalidate_seat_runtime(provider, env);
    }
}

fn cleanup_local_state_after_account_removal(
    account: &Value,
    accounts: &[Value],
    env: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut provider_failures = Vec::new();
    let provider = account["provider"].as_str().unwrap_or("");
    let acc_id = account["account_id"].as_str().unwrap_or("");
    let lease_res = match provider {
        "agy" => invalidate_shared_agy_lease(env),
        "claude" => invalidate_shared_claude_lease(env),
        "codex" => invalidate_shared_codex_lease(env),
        _ => Ok(()),
    };
    if lease_res.is_err() {
        provider_failures.push(format!("shared {provider} lease cache"));
    }
    if provider == "codex" && purge_codex_catalog_cache_for_account_checked(env, acc_id).is_err() {
        provider_failures.push("Codex catalog cache".to_string());
    } else if provider == "agy" && purge_idle_agy_leases_for_account(env, acc_id).is_err() {
        provider_failures.push("idle Antigravity lease cache".to_string());
    }
    let mut failures = Vec::new();
    if let Err(mut state_failures) = sync_state_after_account_removal_with_retry(
        account,
        accounts,
        env,
        !provider_failures.is_empty(),
    ) {
        failures.append(&mut state_failures);
    }
    failures.append(&mut provider_failures);
    failures
}

fn finish_removal_cleanup(
    action: &str,
    already_remote: bool,
    account: &Value,
    accounts: &[Value],
    provider_filter: Option<&str>,
    env: &BTreeMap<String, String>,
) -> AccountsCliResult {
    let acc_id = account
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("");
    let lbl = account
        .get("label")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or(acc_id);
    let failures = cleanup_local_state_after_account_removal(account, accounts, env);
    if !failures.is_empty() {
        let force_id = find_local_stale_account_for_cleanup(lbl, provider_filter, env).is_none()
            && !acc_id.is_empty()
            && find_local_stale_account_for_cleanup(acc_id, provider_filter, env).is_some();
        return AccountsCliResult::new(
            1,
            format_cleanup_failure_message(
                action,
                already_remote,
                account,
                accounts,
                provider_filter,
                &failures,
                force_id,
            ),
        );
    }
    let msg = match (action, already_remote) {
        ("leave", true) => {
            format!(
                "Account \"{lbl}\" was already left in PDD Cloud; cleared remaining local state."
            )
        }
        ("leave", false) => format!("Left shared account \"{lbl}\"."),
        (_, true) => {
            format!("Account \"{lbl}\" was already removed from PDD Cloud; cleared remaining local state.")
        }
        (_, false) => format!("Removed account \"{lbl}\"."),
    };
    AccountsCliResult::new(0, msg)
}

fn opt_str<'a>(options: &'a BTreeMap<String, AccountsOptionValue>, key: &str) -> Option<&'a str> {
    options.get(key).and_then(AccountsOptionValue::as_str)
}

fn read_piped_stdin_bounded(stdin_is_tty: bool, override_text: Option<&str>) -> String {
    if let Some(t) = override_text {
        return t.to_string();
    }
    if stdin_is_tty {
        return String::new();
    }
    let mut buf = Vec::new();
    let mut limited = io::stdin().take(1_048_576);
    let _ = limited.read_to_end(&mut buf);
    String::from_utf8_lossy(&buf).into_owned()
}

fn handle_use(input: &AccountsCliInput<'_>) -> Result<AccountsCliResult, CloudAccountsError> {
    let provider_filter = opt_str(input.options, "--provider").filter(|s| !s.is_empty());
    let resolved = resolve_account(
        input.operands.first().map(String::as_str),
        input.cwd,
        input.env,
        provider_filter,
    )?;
    let account = resolved.account();
    let acc_id = account
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("");
    let acc_label = account
        .get("label")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or(acc_id);
    let acc_provider = account
        .get("provider")
        .and_then(Value::as_str)
        .unwrap_or("codex");
    let reauth_msg = format!(
        "Account \"{acc_label}\" requires re-authentication (state: reauth_required). Run pdd accounts add --provider {acc_provider} --label {acc_label}."
    );
    if is_reauth_required_account(account) {
        mark_local_account_reauth_required(acc_id, input.env, None);
        return Ok(AccountsCliResult::new(1, reauth_msg));
    }

    if acc_provider == "agy" {
        if account.get("state").and_then(Value::as_str) == Some("paused") {
            return Ok(AccountsCliResult::new(
                1,
                redact_secrets(
                    &format!(
                        "Account \"{acc_label}\" is paused. Run pdd accounts unpause {acc_label} --provider agy first."
                    ),
                    &[],
                ),
            ));
        }
        let mut current = read_cloud_accounts_state(input.env);
        current.resolve_account_reauth(account, None);
        let mut next_active = current.active().clone();
        let mut entry = serde_json::Map::new();
        entry.insert("account_id".to_string(), Value::String(acc_id.to_string()));
        entry.insert("label".to_string(), Value::String(acc_label.to_string()));
        entry.insert("provider".to_string(), Value::String("agy".to_string()));
        if let Some(owner) = account.get("is_owner").and_then(Value::as_bool) {
            entry.insert("is_owner".to_string(), Value::Bool(owner));
        }
        let explicit_pin = opt_flag(input.options, "--pin");
        let acc_state = account
            .get("state")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .unwrap_or("ready");
        let hard_pin = explicit_pin || acc_state == "cooling";
        entry.insert("state".to_string(), Value::String(acc_state.to_string()));
        entry.insert("auto_rotate".to_string(), Value::Bool(!hard_pin));
        entry.insert("pinned_while_cooling".to_string(), Value::Bool(hard_pin));
        entry.insert("materialized_local".to_string(), Value::Bool(false));
        for key in [
            "five_hour_used_percent",
            "five_hour_reset_at",
            "weekly_used_percent",
            "weekly_reset_at",
            "last_refresh_at",
        ] {
            if let Some(val) = account.get(key) {
                entry.insert(key.to_string(), val.clone());
            }
        }
        if let Some(email) = account_email_metadata(account) {
            entry.insert("provider_email".to_string(), email);
        }
        next_active.insert("agy".to_string(), Value::Object(entry));

        let mut all_providers: Vec<String> = Vec::new();
        for a in resolved.accounts() {
            if a.get("revoked").and_then(Value::as_bool) != Some(true) {
                if let Some(p) = a
                    .get("provider")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                {
                    if !all_providers.iter().any(|x| x == p) {
                        all_providers.push(p.to_string());
                    }
                }
            }
        }
        if !all_providers.iter().any(|p| p == "agy") {
            all_providers.push("agy".to_string());
        }
        let _ = write_cloud_accounts_state(
            &StateUpdate {
                enrolled: !all_providers.is_empty(),
                providers: all_providers,
                active: next_active,
                cooling: current.cooling().clone(),
                reauth: Some(current.reauth().clone()),
                managed_claude_token_hashes: Some(current.managed_claude_token_hashes().to_vec()),
            },
            input.env,
            None,
        );
        invalidate_seat_runtime("agy", input.env);
        let cooling_note = if acc_state == "cooling" {
            " (pinned while cooling)"
        } else if explicit_pin {
            " (pinned)"
        } else {
            ""
        };
        let quoted = quote_shell_arg_portable(acc_label);
        return Ok(AccountsCliResult::new(
            0,
            redact_secrets(
                &format!(
                    "Default agy account set to \"{acc_label}\"{}{cooling_note}.\nRun pdd agy to use it, or pdd agy --account {quoted} for a single pinned session.",
                    format_account_quota_summary(account)
                ),
                &[],
            ),
        ));
    }
    let explicit_pin = opt_flag(input.options, "--pin");
    let resolved_state = account
        .get("state")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let is_cooling_selection = resolved_state == Some("cooling");
    let hard_pin = explicit_pin || is_cooling_selection;

    let mut req = LeaseRequest::for_provider(acc_provider);
    req.preferred_label = Some(acc_label);
    req.current_account_id = Some(Some(acc_id));
    req.holder_id = "local-cli";
    req.update_state = false;
    req.auto_rotate = Some(!hard_pin);
    req.allow_cooling = hard_pin;

    let reply = match lease_cloud_account(&req, input.cwd, input.env) {
        Ok(v) => v,
        Err(err) => {
            if is_reauth_required_error(&err) {
                if let Some(attr_id) = extract_error_account_id(&err) {
                    mark_local_account_reauth_required(&attr_id, input.env, None);
                    return Ok(AccountsCliResult::new(1, reauth_msg));
                }
            }
            return Err(err);
        }
    };

    if reply.get("state").and_then(Value::as_str) == Some("all_cooling") {
        let wake = reply
            .get("wake_at")
            .and_then(Value::as_str)
            .map(|w| format!(" until {w}"))
            .unwrap_or_default();
        return Ok(AccountsCliResult::new(
            1,
            format!("All {acc_provider} accounts are cooling{wake}."),
        ));
    }

    let current_before = read_cloud_accounts_state(input.env);
    let reply_acc = reply.get("account");
    let lease_refresh = reply
        .pointer("/lease/last_refresh_at")
        .and_then(Value::as_str);
    let reply_acc_id = reply_acc
        .and_then(|a| a.get("account_id").and_then(Value::as_str))
        .unwrap_or(acc_id);
    if reply_acc.is_some_and(is_reauth_required_account)
        || is_account_reauth_unresolved(
            reply_acc_id,
            reply_acc,
            lease_refresh,
            Some(current_before.reauth()),
            now_epoch_ms(),
        )
    {
        mark_local_account_reauth_required(acc_id, input.env, None);
        return Ok(AccountsCliResult::new(1, reauth_msg));
    }

    let mut normalized_reply = reply.clone();
    if let Some(lease_obj) = normalized_reply
        .get_mut("lease")
        .and_then(Value::as_object_mut)
    {
        if !lease_obj.contains_key("auto_rotate")
            || lease_obj.get("auto_rotate") == Some(&Value::Null)
        {
            lease_obj.insert("auto_rotate".to_string(), Value::Bool(!hard_pin));
        }
    }
    let selection_state = if reply_acc_id == acc_id {
        resolved_state
    } else {
        None
    };
    let selection = SaveLeaseMetadataOptions {
        selection_state: selection_state.map(str::to_string),
        cooling_pin: selection_state.map(|state| explicit_pin || state == "cooling"),
        explicit_pin: explicit_pin && reply_acc_id == acc_id,
        ..Default::default()
    };
    apply_materialized_lease_with_selection(&normalized_reply, input.env, None, &selection)?;
    let synced = read_cloud_accounts_state(input.env);
    let mut all_providers: Vec<String> = Vec::new();
    for a in resolved.accounts() {
        if a.get("revoked").and_then(Value::as_bool) != Some(true) {
            if let Some(p) = a
                .get("provider")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                if !all_providers.iter().any(|x| x == p) {
                    all_providers.push(p.to_string());
                }
            }
        }
    }
    let _ = write_cloud_accounts_state(
        &StateUpdate {
            enrolled: !all_providers.is_empty(),
            providers: all_providers,
            active: synced.active().clone(),
            cooling: synced.cooling().clone(),
            reauth: Some(synced.reauth().clone()),
            managed_claude_token_hashes: Some(synced.managed_claude_token_hashes().to_vec()),
        },
        input.env,
        None,
    );

    invalidate_seat_runtime(acc_provider, input.env);
    let final_acc = normalized_reply.get("account").unwrap_or(account);
    let final_label = final_acc
        .get("label")
        .and_then(Value::as_str)
        .unwrap_or(acc_label);
    let final_state = final_acc
        .get("state")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .or(selection_state)
        .unwrap_or("");
    let cooling_note = if final_state == "cooling" {
        " (pinned while cooling)"
    } else if explicit_pin {
        " (pinned)"
    } else {
        ""
    };
    Ok(AccountsCliResult::new(
        0,
        format!(
            "Active {acc_provider} account set to \"{final_label}\"{}{cooling_note}.",
            format_account_quota_summary(final_acc)
        ),
    ))
}

fn handle_next(input: &AccountsCliInput<'_>) -> Result<AccountsCliResult, CloudAccountsError> {
    let saved = read_cloud_accounts_state(input.env);
    let provider: String = opt_str(input.options, "--provider")
        .filter(|s| !s.is_empty())
        .map(String::from)
        .unwrap_or_else(|| {
            if saved.providers().len() == 1 {
                saved.providers()[0].clone()
            } else {
                "codex".to_string()
            }
        });
    if !matches!(provider.as_str(), "codex" | "claude" | "agy") {
        return Ok(AccountsCliResult::new(
            2,
            redact_secrets(
                &format!("Unsupported provider \"{provider}\". Choose one of: codex, claude, agy."),
                &[],
            ),
        ));
    }
    let current_id = saved
        .active_for(&provider)
        .and_then(|a| a.get("account_id").and_then(Value::as_str))
        .map(String::from);
    let mut skip_ids: Vec<String> = current_id.into_iter().collect();
    let mut reply: Option<Value> = None;

    for _attempt in 0..8 {
        let req = LeaseRequest {
            provider: &provider,
            current_account_id: Some(None),
            preferred_label: None,
            skip_account_ids: &skip_ids,
            holder_id: "local-cli",
            update_state: false,
            auto_rotate: None,
            allow_cooling: false,
            allow_paid_credits: None,
            requested_pool: None,
            previous_lease_id: None,
            timeout_ms: 15_000,
            max_retries: None,
            now_ms: None,
        };
        let res = match lease_cloud_account(&req, input.cwd, input.env) {
            Ok(v) => v,
            Err(err) => {
                if is_reauth_required_error(&err) {
                    if let Some(fid) = extract_error_account_id(&err) {
                        mark_local_account_reauth_required(&fid, input.env, None);
                    }
                    return Ok(AccountsCliResult::new(
                        1,
                        format!(
                            "All remaining {provider} accounts require re-authentication (state: reauth_required). Run pdd accounts add --provider {provider}."
                        ),
                    ));
                }
                return Err(err);
            }
        };
        if res.get("state").and_then(Value::as_str) == Some("leased")
            && res.get("account").is_some_and(is_reauth_required_account)
        {
            if let Some(aid) = res
                .pointer("/account/account_id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                if !skip_ids.iter().any(|s| s == aid) {
                    mark_local_account_reauth_required(aid, input.env, None);
                    skip_ids.push(aid.to_string());
                    reply = Some(res);
                    continue;
                }
            }
        }
        reply = Some(res);
        break;
    }

    let Some(rep) = reply else {
        return Ok(AccountsCliResult::new(
            1,
            format!(
                "All remaining {provider} accounts require re-authentication (state: reauth_required). Run pdd accounts add --provider {provider}."
            ),
        ));
    };

    if rep.get("state").and_then(Value::as_str) == Some("all_cooling") {
        let wake_at = rep.get("wake_at").and_then(Value::as_str);
        let latest = read_cloud_accounts_state(input.env);
        if latest.enrolled() && latest.providers().iter().any(|p| p == &provider) {
            let mut next_cooling = latest.cooling().clone();
            next_cooling.insert(provider.clone(), json!({ "wake_at": wake_at }));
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
                None,
            );
        }
        let wake_str = wake_at.map(|w| format!(" until {w}")).unwrap_or_default();
        return Ok(AccountsCliResult::new(
            1,
            format!("All {provider} accounts are cooling{wake_str}."),
        ));
    }

    let rep_acc = rep.get("account");
    if rep.get("state").and_then(Value::as_str) != Some("leased")
        || rep_acc.is_some_and(is_reauth_required_account)
    {
        if let Some(aid) = rep_acc.and_then(|a| a.get("account_id").and_then(Value::as_str)) {
            mark_local_account_reauth_required(aid, input.env, None);
        }
        return Ok(AccountsCliResult::new(
            1,
            format!(
                "All remaining {provider} accounts require re-authentication (state: reauth_required). Run pdd accounts add --provider {provider}."
            ),
        ));
    }

    apply_materialized_lease(&rep, input.env, None)?;
    invalidate_seat_runtime(&provider, input.env);
    let acc_val = rep_acc.unwrap_or(&Value::Null);
    let label = acc_val
        .get("label")
        .or_else(|| acc_val.get("account_id"))
        .and_then(Value::as_str)
        .unwrap_or("");
    Ok(AccountsCliResult::new(
        0,
        redact_secrets(
            &format!(
                "Switched {provider} account to \"{label}\"{}.",
                format_account_quota_summary(acc_val)
            ),
            &[],
        ),
    ))
}

fn handle_share(input: &AccountsCliInput<'_>) -> Result<AccountsCliResult, CloudAccountsError> {
    let label_arg = input.operands.first().map(|s| s.trim()).unwrap_or("");
    let all_flag = opt_flag(input.options, "--all");
    let provider_filter = opt_str(input.options, "--provider").filter(|s| !s.is_empty());

    if (!label_arg.is_empty()) == all_flag {
        return Ok(AccountsCliResult::new(
            2,
            "Specify either LABEL or --all on pdd accounts share, not both.",
        ));
    }
    let raw_with = opt_str(input.options, "--with").unwrap_or("");
    let parsed_targets = match parse_with_targets(raw_with) {
        Ok(t) => t,
        Err(msg) => return Ok(AccountsCliResult::new(2, msg)),
    };
    if parsed_targets.is_empty() {
        return Ok(AccountsCliResult::new(
            2,
            "Use pdd accounts share LABEL --with USER|ORG/TEAM[,...] or pdd accounts share --all --with USER|ORG/TEAM[,...].",
        ));
    }
    let share_payloads = resolve_share_payloads(&parsed_targets, input.cwd, input.env)?;

    let (target_accounts, pending_invites) = if all_flag {
        let listed = fetch_accounts_list(input.cwd, input.env, false)?;
        let (accs, invs) = listed.into_parts();
        let owned: Vec<Value> = accs
            .into_iter()
            .filter(|a| {
                is_owned_account(a)
                    && provider_filter
                        .is_none_or(|p| a.get("provider").and_then(Value::as_str) == Some(p))
            })
            .collect();
        if owned.is_empty() {
            let msg = match provider_filter {
                Some(p) => format!("No owned {p} Cloud accounts found."),
                None => "No owned Cloud accounts found.".to_string(),
            };
            return Ok(AccountsCliResult::new(1, msg));
        }
        (owned, invs)
    } else {
        let res = resolve_account(Some(label_arg), input.cwd, input.env, provider_filter)?;
        (vec![res.account().clone()], res.pending_invites().to_vec())
    };

    let notes = apply_share_payloads_to_accounts(
        &target_accounts,
        &share_payloads,
        input.cwd,
        input.env,
        &pending_invites,
        None,
    )?;

    if target_accounts.len() == 1 && share_payloads.len() == 1 {
        let lbl = target_accounts[0]
            .get("label")
            .and_then(Value::as_str)
            .unwrap_or("");
        if let Some(note) = notes.first() {
            if note.already_shared() {
                return Ok(AccountsCliResult::new(
                    0,
                    format!(
                        "Account \"{lbl}\" is already shared with {}.",
                        note.display()
                    ),
                ));
            }
            let inv_note = note
                .invite_id()
                .map(|id| format!(" (invite {id})"))
                .unwrap_or_default();
            return Ok(AccountsCliResult::new(
                0,
                format!("Shared \"{lbl}\" with {}{inv_note}.", note.display()),
            ));
        }
    }

    let acct_names: Vec<String> = target_accounts
        .iter()
        .map(|a| {
            format!(
                "\"{}\"",
                a.get("label").and_then(Value::as_str).unwrap_or("")
            )
        })
        .collect();
    let target_names: Vec<String> = share_payloads
        .iter()
        .map(|payload| {
            let matching: Vec<_> = notes
                .iter()
                .filter(|r| r.display() == payload.display())
                .collect();
            let invites: Vec<&str> = matching.iter().filter_map(|r| r.invite_id()).collect();
            if !invites.is_empty() {
                format!("{} (invite {})", payload.display(), invites.join(", "))
            } else if !matching.is_empty() && matching.iter().all(|r| r.already_shared()) {
                format!("{} (already shared)", payload.display())
            } else {
                payload.display().to_string()
            }
        })
        .collect();

    Ok(AccountsCliResult::new(
        0,
        format!(
            "Shared {} with {}.",
            acct_names.join(", "),
            target_names.join(", ")
        ),
    ))
}

fn handle_accept(input: &AccountsCliInput<'_>) -> Result<AccountsCliResult, CloudAccountsError> {
    let raw_invite = input.operands.first().map(|s| s.trim()).unwrap_or("");
    let mut invite_id = raw_invite.to_string();
    if !raw_invite.starts_with("inv_") {
        let listed = fetch_accounts_list(input.cwd, input.env, false)?;
        let sanitized = sanitize_label(raw_invite, "");
        if let Some(matched) = listed.pending_invites().iter().find(|inv| {
            inv.get("invite_id").and_then(Value::as_str) == Some(raw_invite)
                || inv.get("label").and_then(Value::as_str) == Some(raw_invite)
                || inv.get("account_id").and_then(Value::as_str) == Some(raw_invite)
                || (!sanitized.is_empty()
                    && inv
                        .get("label")
                        .and_then(Value::as_str)
                        .is_some_and(|l| sanitize_label(l, "") == sanitized))
        }) {
            if let Some(id) = matched.get("invite_id").and_then(Value::as_str) {
                invite_id = id.to_string();
            }
        }
    }

    let accept_started_ms = now_epoch_ms();
    let empty_body = json!({});
    let res = cloud_accounts_request(
        "POST",
        &format!(
            "/v1/accounts/invites/{}/accept",
            encode_path_segment(&invite_id)
        ),
        &CloudRequestOptions {
            body: Some(&empty_body),
            cwd: input.cwd,
            env: input.env,
            timeout_ms: 20_000,
            max_retries: None,
            deadline_ms: None,
        },
    )?;

    let accepted_acc = res.get("account").filter(|v| v.is_object());
    let provider = accepted_acc
        .and_then(|a| a.get("provider").and_then(Value::as_str))
        .or_else(|| res.get("provider").and_then(Value::as_str))
        .filter(|p| matches!(*p, "codex" | "claude" | "agy"))
        .map(String::from);
    let listed = if provider.is_none() {
        fetch_accounts_list(input.cwd, input.env, false).ok()
    } else {
        None
    };
    let (current, next_providers) = {
        let lock = lock_cloud_accounts_state(input.env);
        let current = read_cloud_accounts_state(input.env);
        let mut next_providers = current.providers().to_vec();
        if let Some(ref p) = provider {
            if !next_providers.iter().any(|x| x == p) {
                next_providers.push(p.clone());
            }
        } else if let Some(listed) = listed {
            next_providers.clear();
            for a in listed.accounts() {
                if a.get("revoked").and_then(Value::as_bool) != Some(true) {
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
            }
        }

        let mut reconciled = current.clone();
        if let Some(account) = accepted_acc {
            reconciled.resolve_account_reauth(account, Some(accept_started_ms));
        }
        if let Ok(lock) = lock {
            let _ = write_locked_cloud_accounts_state(
                &lock,
                &StateUpdate {
                    enrolled: true,
                    providers: next_providers.clone(),
                    active: reconciled.active().clone(),
                    cooling: current.cooling().clone(),
                    reauth: Some(reconciled.reauth().clone()),
                    managed_claude_token_hashes: Some(
                        current.managed_claude_token_hashes().to_vec(),
                    ),
                },
                input.env,
                None,
                None,
            );
        }
        (current, next_providers)
    };

    let now_ms = now_epoch_ms();
    let mut sync_warning = String::new();
    if let Some(prov) = provider
        .as_ref()
        .filter(|provider| provider.as_str() != "agy")
    {
        let existing_active = current.active_for(prov);
        let existing_id = existing_active.and_then(|e| e.get("account_id").and_then(Value::as_str));
        let existing_exp = existing_active
            .and_then(|e| e.get("expires_at").and_then(Value::as_str))
            .and_then(parse_iso_to_epoch_ms);
        let needs_activation = existing_id.is_none()
            || existing_active.and_then(|e| e.get("state").and_then(Value::as_str))
                == Some("reauth_required")
            || existing_id.is_some_and(|id| current.reauth().contains_key(id))
            || existing_exp.is_none_or(|ms| ms <= now_ms)
            || !has_local_materialized_file(prov, input.env);

        if needs_activation {
            let mut req = LeaseRequest::for_provider(prov);
            req.preferred_label = accepted_acc.and_then(|a| a.get("label").and_then(Value::as_str));
            req.current_account_id =
                Some(accepted_acc.and_then(|a| a.get("account_id").and_then(Value::as_str)));
            req.holder_id = "local-cli";
            req.update_state = false;
            match lease_cloud_account(&req, input.cwd, input.env) {
                Ok(leased) => {
                    let st = leased.get("state").and_then(Value::as_str);
                    let lacc = leased.get("account");
                    if st == Some("leased") && !lacc.is_some_and(is_reauth_required_account) {
                        if let Err(err) = apply_materialized_lease(&leased, input.env, None) {
                            let reason = err.redacted_message();
                            let hint = accepted_acc
                                .and_then(|a| a.get("label").and_then(Value::as_str))
                                .map(|l| format!("pdd accounts use {l}"))
                                .unwrap_or_else(|| format!("pdd {prov}"));
                            sync_warning = format!(
                                " Warning: initial local sync failed ({reason}) — run {hint}."
                            );
                        } else {
                            if let Ok(lock) = lock_cloud_accounts_state(input.env) {
                                let refreshed = read_cloud_accounts_state(input.env);
                                let mut merged_provs = refreshed.providers().to_vec();
                                for p in &next_providers {
                                    if !merged_provs.iter().any(|x| x == p) {
                                        merged_provs.push(p.clone());
                                    }
                                }
                                let _ = write_locked_cloud_accounts_state(
                                    &lock,
                                    &StateUpdate {
                                        enrolled: true,
                                        providers: merged_provs,
                                        active: refreshed.active().clone(),
                                        cooling: refreshed.cooling().clone(),
                                        reauth: Some(refreshed.reauth().clone()),
                                        managed_claude_token_hashes: Some(
                                            refreshed.managed_claude_token_hashes().to_vec(),
                                        ),
                                    },
                                    input.env,
                                    None,
                                    None,
                                );
                            }
                        }
                    } else if st == Some("leased") && lacc.is_some_and(is_reauth_required_account) {
                        if let Some(aid) =
                            lacc.and_then(|a| a.get("account_id").and_then(Value::as_str))
                        {
                            mark_local_account_reauth_required(aid, input.env, None);
                        }
                        sync_warning =
                            " Warning: account requires re-authentication before local sync."
                                .to_string();
                    } else if st == Some("all_cooling") {
                        let wake = leased
                            .get("wake_at")
                            .and_then(Value::as_str)
                            .map(|w| format!(" until {w}"))
                            .unwrap_or_default();
                        sync_warning = format!(
                            " Warning: all {prov} accounts are currently cooling{wake}; run pdd {prov} once quota resets."
                        );
                    }
                }
                Err(err) => {
                    let reason = err.redacted_message();
                    let hint = accepted_acc
                        .and_then(|a| a.get("label").and_then(Value::as_str))
                        .map(|l| format!("pdd accounts use {l}"))
                        .unwrap_or_else(|| format!("pdd {prov}"));
                    sync_warning = format!(
                        " Warning: initial local sync failed ({}) — run {hint}.",
                        reason.trim()
                    );
                }
            }
        }
    }

    if let Some(provider) = provider.as_deref() {
        invalidate_seat_runtime(provider, input.env);
    } else {
        invalidate_all_seat_runtimes(input.env);
    }
    let desc = match accepted_acc.and_then(|a| a.get("label").and_then(Value::as_str)) {
        Some(lbl) => format!(" \"{lbl}\""),
        None => format!(" invite {invite_id}"),
    };
    Ok(AccountsCliResult::new(
        0,
        redact_secrets(
            &format!("Accepted shared account{desc}.{sync_warning}"),
            &[],
        ),
    ))
}

/// Shown after `pdd accounts` falls back to the saved Cloud list.
pub const STALE_LIST_NOTE: &str =
    "Note: PDD Cloud could not refresh live quota, so this is the last saved list. The numbers may be old.";

fn select_saved_list_fallback_error(
    primary: CloudAccountsError,
    fallback: CloudAccountsError,
) -> CloudAccountsError {
    if fallback.code() == "tls_error" {
        fallback
    } else {
        primary
    }
}

/// A failed live refresh falls back to the saved Cloud list when the failure is a short server
/// problem. The `bool` is true when the list is the saved one.
fn fetch_accounts_list_or_saved(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(share::ListedAccounts, bool), CloudAccountsError> {
    let err = match fetch_accounts_list(cwd, env, true) {
        Ok(listed) => return Ok((listed, false)),
        Err(err) => err,
    };
    // A body code such as "timeout" on an HTTP reply is not a transport failure.
    let status = Some(err.status()).filter(|s| *s != 0);
    let failure = match (status, err.code()) {
        (None, "timeout") => Some("timeout"),
        (None, "network_error") => Some("network"),
        _ => None,
    };
    if !should_retry_cloud_failure("GET", "/v1/accounts", status, err.payload(), failure) {
        return Err(err);
    }
    let listed = share::fetch_saved_accounts_list(cwd, env)
        .map_err(|fallback_err| select_saved_list_fallback_error(err, fallback_err))?;
    Ok((listed, true))
}

fn show_account(input: &AccountsCliInput<'_>) -> Result<AccountsCliResult, CloudAccountsError> {
    let resolved = resolve_account(
        input.operands.first().map(String::as_str),
        input.cwd,
        input.env,
        opt_str(input.options, "--provider"),
    )?;
    let account_id = resolved.account()["account_id"]
        .as_str()
        .filter(|id| !id.is_empty())
        .ok_or_else(|| CloudAccountsError::new("Cloud account has no ID.", "invalid_account"))?;
    let mut details = get_cloud_account(account_id, input.cwd, input.env)?;
    let account = details
        .get_mut("account")
        .filter(|account| account["account_id"].as_str() == Some(account_id))
        .ok_or_else(|| {
            CloudAccountsError::new("Invalid Cloud account details.", "invalid_account")
        })?;
    if let Some(email) = account_email_metadata(account) {
        account["provider_email"] = email;
    }
    let interpreter_enabled = account
        .get("interpreter_enabled")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    account["interpreter_enabled"] = Value::Bool(interpreter_enabled);
    let checked = SeatCheckAges::of(account, now_epoch_ms());
    let disp_state = account_display_state(account, None, None);
    let email = account_provider_email(account);
    let owned = email.is_some()
        || account["is_owner"]
            .as_bool()
            .unwrap_or_else(|| is_owned_account(resolved.account()));
    if opt_flag(input.options, "--json") {
        let source = account.clone();
        if let Some(obj) = account.as_object_mut() {
            checked.insert_json_fields(obj);
            insert_reauth_json_fields(obj, &source, &disp_state, owned);
        }
        let payload = serde_json::to_string_pretty(&redact_json_value(&details, &[]))
            .unwrap_or_else(|_| "{}".to_string());
        return Ok(AccountsCliResult::new(0, payload));
    }

    let label = sanitize_status_text(account["label"].as_str().or(Some(account_id)));
    let provider = sanitize_status_text(account["provider"].as_str());
    let status = sanitize_status_text(Some(&disp_state));
    let owner = if owned {
        "you".to_string()
    } else {
        let login = sanitize_status_text(account["owner_login"].as_str());
        if login.is_empty() {
            "—".to_string()
        } else {
            login
        }
    };
    let display_email =
        email
            .as_deref()
            .unwrap_or(if owned { "unavailable" } else { "owner only" });
    let mut message = format!(
        "Label:         {label}\nProvider:      {provider}\nOwner:         {owner}\nStatus:        {status}{}\nSign-in email: {display_email}",
        format_reauth_show_lines(account, &disp_state, owned)
    );
    if account["provider"].as_str() == Some("codex") {
        let interpreter_state = if interpreter_enabled { "on" } else { "off" };
        message.push_str(&format!("\nInterpreter:   {interpreter_state}"));
    }
    message.push_str(&format!("\nChecked:       {}", checked.text()));
    if email.is_none() && owned {
        message
            .push_str("\nThe next successful sign-in fills it in when the provider supplies it.");
    }
    Ok(AccountsCliResult::new(0, redact_secrets(&message, &[])))
}

fn handle_interpreter(
    input: &AccountsCliInput<'_>,
) -> Result<AccountsCliResult, CloudAccountsError> {
    let (enabled, label) = match input.operands {
        [mode, label] if matches!(mode.as_str(), "on" | "off") && !label.trim().is_empty() => {
            (mode == "on", label.trim())
        }
        _ => {
            return Ok(AccountsCliResult::new(
                2,
                "Usage: pdd accounts interpreter on|off LABEL [--provider codex] [--json]",
            ))
        }
    };
    if opt_str(input.options, "--provider").unwrap_or("codex") != "codex" {
        return Ok(AccountsCliResult::new(
            2,
            "Prompt Interpreter access supports only --provider codex.",
        ));
    }

    let resolved = resolve_account(Some(label), input.cwd, input.env, Some("codex"))?;
    let account_id = resolved.account()["account_id"]
        .as_str()
        .filter(|id| !id.is_empty())
        .ok_or_else(|| {
            CloudAccountsError::new("The Codex account has no ID.", "missing_account_id")
        })?;
    let mut reply = set_cloud_account_interpreter(account_id, enabled, input.cwd, input.env)
        .map_err(|err| {
            let message = match err.status() {
                403 => "Only the account owner or an authorized org admin can change Prompt Interpreter access.",
                404 => "The Codex account is unavailable. Check the label with pdd accounts list.",
                400 => "Prompt Interpreter access requires a Codex account.",
                _ => return err,
            };
            CloudAccountsError::new(message, err.code()).with_status(err.status())
        })?;
    let account = reply
        .get_mut("account")
        .and_then(Value::as_object_mut)
        .ok_or_else(|| {
            CloudAccountsError::new(
                "Cloud Accounts returned no account summary.",
                "invalid_response",
            )
        })?;
    let is_enabled = account
        .get("interpreter_enabled")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    account.insert("interpreter_enabled".to_string(), Value::Bool(is_enabled));
    if opt_flag(input.options, "--json") {
        return Ok(AccountsCliResult::new(
            0,
            serde_json::to_string_pretty(&redact_json_value(&reply, &[]))
                .unwrap_or_else(|_| "{}".to_string()),
        ));
    }

    let label = sanitize_status_text(account.get("label").and_then(Value::as_str).or(Some(label)));
    let message = if is_enabled {
        format!(
            "Prompt Interpreter for \"{label}\" is ON — PDD can use this subscription for Interpreter runs. Turn off anytime: pdd accounts interpreter off {label}"
        )
    } else {
        format!(
            "Prompt Interpreter for \"{label}\" is OFF. Turn on anytime: pdd accounts interpreter on {label}"
        )
    };
    Ok(AccountsCliResult::new(0, redact_secrets(&message, &[])))
}

fn dispatch_accounts_inner(
    sub: &str,
    input: &AccountsCliInput<'_>,
) -> Result<AccountsCliResult, CloudAccountsError> {
    match sub {
        "interpreter" => handle_interpreter(input),
        "list" => {
            let fetch_started_ms = now_epoch_ms();
            let (listed, stale) = fetch_accounts_list_or_saved(input.cwd, input.env)?;
            // Read the clock after the fetch so fresh checks do not look like they are in the future.
            let now_ms = now_epoch_ms();
            let json_output = opt_flag(input.options, "--json");
            let (accounts, pending_invites) = listed.into_parts();
            let (accessible, updated) = if stale {
                (
                    accessible_accounts(&accounts),
                    read_cloud_accounts_state(input.env),
                )
            } else {
                reconcile_listed_state(&accounts, input.env, now_ms, Some(fetch_started_ms))
            };
            let live_sessions = collect_live_local_sessions(input.env, now_ms);
            let live_usage = summarize_live_seats(&live_sessions);
            let normalized_accounts: Vec<Value> = accessible
                .iter()
                .map(|acc| {
                    let prov = acc.get("provider").and_then(Value::as_str).unwrap_or("");
                    let disp_state = account_display_state_with_saved_marks(
                        acc,
                        updated.active_for(prov),
                        Some(updated.reauth()),
                    );
                    let mut obj = acc.as_object().cloned().unwrap_or_default();
                    obj.insert("state".to_string(), Value::String(disp_state.clone()));
                    let owned = account_provider_email(acc).is_some() || is_owned_account(acc);
                    insert_reauth_json_fields(&mut obj, acc, &disp_state, owned);
                    if let Some(email) = account_email_metadata(acc) {
                        obj.insert("provider_email".to_string(), email);
                    }
                    let interpreter_enabled = obj
                        .get("interpreter_enabled")
                        .and_then(Value::as_bool)
                        .unwrap_or(false);
                    obj.insert(
                        "interpreter_enabled".to_string(),
                        Value::Bool(interpreter_enabled),
                    );
                    if json_output {
                        SeatCheckAges::of(acc, now_ms).insert_json_fields(&mut obj);
                        let acc_id = acc
                            .get("account_id")
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty());
                        let usage = acc_id.and_then(|id| live_usage.get(prov)?.get(id));
                        let active_count = usage.map_or(0, |u| u.count);
                        let active_pids: Vec<u32> = usage.map_or_else(Vec::new, |u| u.pids.clone());
                        let active_entry = updated.active().get(prov).filter(|entry| {
                            acc_id.is_some()
                                && entry.get("account_id").and_then(Value::as_str) == acc_id
                        });
                        let sel_state =
                            selection_state_for_seat(&disp_state, active_entry, active_count);
                        obj.insert("active_sessions".to_string(), json!(active_count));
                        obj.insert("active_pids".to_string(), json!(active_pids));
                        obj.insert("selection_state".to_string(), json!(sel_state));
                    }
                    with_left_percent_fields(&Value::Object(obj))
                })
                .collect();
            if stale && json_output {
                eprintln!("{STALE_LIST_NOTE}");
            }
            let mut msg = if json_output {
                let payload = json!({
                    "accounts": normalized_accounts,
                    "pending_invites": pending_invites,
                    "active": with_left_percent_active_map(updated.active(), &normalized_accounts),
                    "live_sessions": live_sessions.iter().map(LiveLocalSession::to_json).collect::<Vec<_>>(),
                    "list_source": if stale { "saved" } else { "live" },
                });
                serde_json::to_string_pretty(&redact_json_value(&payload, &[]))
                    .unwrap_or_else(|_| "{}".to_string())
            } else {
                render_accounts_table_with_usage(
                    &normalized_accounts,
                    &pending_invites,
                    updated.active(),
                    &live_usage,
                    now_ms,
                    input.stdout_is_tty && input.env.get("NO_COLOR").is_none_or(String::is_empty),
                )
            };
            if stale && !json_output {
                msg = format!("{msg}\n\n{STALE_LIST_NOTE}");
            }
            Ok(AccountsCliResult::new(0, msg))
        }
        "show" => show_account(input),
        "status" => {
            let (code, msg) = run_status_command(
                opt_flag(input.options, "--json"),
                input.cwd,
                input.env,
                None,
            );
            Ok(AccountsCliResult::new(code, msg))
        }
        "whoami" | "current" => Ok(run_whoami_command(
            opt_str(input.options, "--provider"),
            opt_flag(input.options, "--json"),
            input.env,
            now_epoch_ms(),
        )),
        "add" => {
            let provider_opt = opt_str(input.options, "--provider");
            let device_auth = opt_flag(input.options, "--device-auth");
            let no_interpreter = opt_flag(input.options, "--no-interpreter");
            let piped = if provider_opt == Some("claude") && !device_auth && !no_interpreter {
                read_piped_stdin_bounded(input.stdin_is_tty, input.stdin_text)
            } else {
                input.stdin_text.unwrap_or("").to_string()
            };
            let (code, msg) = enroll_or_import_account(&EnrollCommandInput {
                mode: "add",
                provider: provider_opt,
                label: opt_str(input.options, "--label"),
                replace: opt_flag(input.options, "--replace"),
                from_option: None,
                loop_mode: opt_flag(input.options, "--loop"),
                device_auth,
                no_interpreter,
                with_targets: opt_str(input.options, "--with"),
                cwd: input.cwd,
                env: input.env,
                stdin_is_tty: input.stdin_is_tty,
                stdout_is_tty: input.stdout_is_tty,
                piped_stdin: &piped,
            })?;
            Ok(AccountsCliResult::new(code, msg))
        }
        "import" => {
            let provider_opt = opt_str(input.options, "--provider");
            let from_opt = opt_str(input.options, "--from");
            let no_interpreter = opt_flag(input.options, "--no-interpreter");
            let piped = if provider_opt == Some("claude") && from_opt.is_none() && !no_interpreter {
                read_piped_stdin_bounded(input.stdin_is_tty, input.stdin_text)
            } else {
                input.stdin_text.unwrap_or("").to_string()
            };
            let (code, msg) = enroll_or_import_account(&EnrollCommandInput {
                mode: "import",
                provider: provider_opt,
                label: opt_str(input.options, "--label"),
                replace: opt_flag(input.options, "--replace"),
                from_option: from_opt,
                loop_mode: false,
                device_auth: false,
                no_interpreter,
                with_targets: opt_str(input.options, "--with"),
                cwd: input.cwd,
                env: input.env,
                stdin_is_tty: input.stdin_is_tty,
                stdout_is_tty: input.stdout_is_tty,
                piped_stdin: &piped,
            })?;
            Ok(AccountsCliResult::new(code, msg))
        }
        "use" => handle_use(input),
        "next" => handle_next(input),
        "policy" => {
            if let Some(unknown) = input.options.keys().find(|k| {
                !matches!(
                    k.as_str(),
                    "--all"
                        | "--provider"
                        | "--extra-credits"
                        | "--shared-extra-credits"
                        | "--reset-credits"
                        | "--free-credits-until"
                        | "--json"
                )
            }) {
                let clean_opt = sanitize_status_text(Some(unknown));
                return Ok(AccountsCliResult::new(
                    2,
                    redact_secrets(
                        &format!("Unknown option \"{clean_opt}\" for pdd accounts policy."),
                        &[],
                    ),
                ));
            }
            run_policy_command(&PolicyCommandInput {
                label: input.operands.first().map(String::as_str),
                all: opt_flag(input.options, "--all"),
                provider: opt_str(input.options, "--provider"),
                extra_credits: opt_str(input.options, "--extra-credits"),
                shared_extra_credits: opt_str(input.options, "--shared-extra-credits"),
                reset_credits: opt_str(input.options, "--reset-credits"),
                free_credits_until: opt_str(input.options, "--free-credits-until"),
                json: opt_flag(input.options, "--json"),
                cwd: input.cwd,
                env: input.env,
            })
        }
        "why" => {
            let (listed, stale) = fetch_accounts_list_or_saved(input.cwd, input.env)?;
            let is_json = opt_flag(input.options, "--json");
            let rendered = render_accounts_why(
                listed.accounts(),
                opt_str(input.options, "--provider"),
                is_json,
                input.env,
            );
            if stale && !is_json {
                Ok(AccountsCliResult::new(
                    0,
                    format!("{rendered}\n\n{STALE_LIST_NOTE}"),
                ))
            } else {
                if stale {
                    eprintln!("{STALE_LIST_NOTE}");
                }
                Ok(AccountsCliResult::new(0, rendered))
            }
        }
        "reset" => {
            let (code, msg) = run_reset_command(&ResetCommandInput {
                label: input.operands.first().map(String::as_str),
                provider: opt_str(input.options, "--provider"),
                credit_id: opt_str(input.options, "--credit-id"),
                reset_type: opt_str(input.options, "--reset-type"),
                dry_run: opt_flag(input.options, "--dry-run"),
                yes: opt_flag(input.options, "--yes"),
                json: opt_flag(input.options, "--json"),
                cwd: input.cwd,
                env: input.env,
                stdin_is_tty: input.stdin_is_tty,
                stdout_is_tty: input.stdout_is_tty,
                stdin_text: input.stdin_text,
            })?;
            Ok(AccountsCliResult::new(code, msg))
        }
        "codex" => Ok(AccountsCliResult::new(
            2,
            "pdd accounts codex was removed. Run pdd codex instead.",
        )),
        "sync" => Ok(AccountsCliResult::new(
            2,
            "pdd accounts sync was removed. pdd codex, pdd claude, and pdd agy lease and refresh seats automatically on launch; run pdd accounts --verify (or pdd accounts) to inspect seats.",
        )),
        "auto" => Ok(AccountsCliResult::new(
            2,
            "pdd accounts auto was removed. PDD does not override stock codex or claude commands; use pdd codex / pdd claude, or remove any `# >>> pdd accounts auto >>>` block from your shell profile (or run pdd uninstall).",
        )),
        "pause" => {
            let provider_filter = opt_str(input.options, "--provider").filter(|s| !s.is_empty());
            if let Some(p) = provider_filter {
                if !matches!(p, "codex" | "claude" | "agy") {
                    return Ok(AccountsCliResult::new(
                        2,
                        redact_secrets(
                            &format!(
                                "Unsupported provider \"{p}\". Choose one of: codex, claude, agy."
                            ),
                            &[],
                        ),
                    ));
                }
            }
            let resolved = resolve_account(
                input.operands.first().map(String::as_str),
                input.cwd,
                input.env,
                provider_filter,
            )?;
            let account = resolved.account();
            let acc_id = account
                .get("account_id")
                .and_then(Value::as_str)
                .unwrap_or("");
            let lbl = account
                .get("label")
                .and_then(Value::as_str)
                .unwrap_or(acc_id);
            let prov = account
                .get("provider")
                .and_then(Value::as_str)
                .unwrap_or("");
            let empty_body = json!({});
            cloud_accounts_request(
                "POST",
                &format!("/v1/accounts/{}/pause", encode_path_segment(acc_id)),
                &CloudRequestOptions {
                    body: Some(&empty_body),
                    cwd: input.cwd,
                    env: input.env,
                    timeout_ms: 20_000,
                    max_retries: None,
                    deadline_ms: None,
                },
            )?;
            let saved = read_cloud_accounts_state(input.env);
            if !prov.is_empty()
                && saved
                    .active_for(prov)
                    .and_then(|e| e.get("account_id").and_then(Value::as_str))
                    == Some(acc_id)
            {
                let prev_prov = saved
                    .active_for(prov)
                    .and_then(|e| {
                        e.get("previous_codex_model_provider")
                            .and_then(Value::as_str)
                    })
                    .map(String::from);
                let mut next_active = saved.active().clone();
                next_active.remove(prov);
                let _ = write_cloud_accounts_state(
                    &StateUpdate {
                        enrolled: saved.enrolled(),
                        providers: saved.providers().to_vec(),
                        active: next_active,
                        cooling: saved.cooling().clone(),
                        reauth: Some(saved.reauth().clone()),
                        managed_claude_token_hashes: Some(
                            saved.managed_claude_token_hashes().to_vec(),
                        ),
                    },
                    input.env,
                    None,
                );
                if prov == "claude" {
                    let _ = restore_local_claude_gateway_config(input.env, None, true);
                } else if prov == "codex" {
                    let _ =
                        restore_local_codex_gateway_config(input.env, prev_prov.as_deref(), true);
                }
            } else if prov == "claude" {
                let _ = restore_local_claude_gateway_config(input.env, None, false);
            }
            invalidate_seat_runtime(prov, input.env);
            Ok(AccountsCliResult::new(
                0,
                redact_secrets(&format!("Paused account \"{lbl}\"."), &[]),
            ))
        }
        "unpause" => {
            let provider_filter = opt_str(input.options, "--provider").filter(|s| !s.is_empty());
            if let Some(p) = provider_filter {
                if !matches!(p, "codex" | "claude" | "agy") {
                    return Ok(AccountsCliResult::new(
                        2,
                        redact_secrets(
                            &format!(
                                "Unsupported provider \"{p}\". Choose one of: codex, claude, agy."
                            ),
                            &[],
                        ),
                    ));
                }
            }
            let resolved = resolve_account(
                input.operands.first().map(String::as_str),
                input.cwd,
                input.env,
                provider_filter,
            )?;
            let account = resolved.account();
            let acc_id = account
                .get("account_id")
                .and_then(Value::as_str)
                .unwrap_or("");
            let lbl = account
                .get("label")
                .and_then(Value::as_str)
                .unwrap_or(acc_id);
            let empty_body = json!({});
            cloud_accounts_request(
                "POST",
                &format!("/v1/accounts/{}/unpause", encode_path_segment(acc_id)),
                &CloudRequestOptions {
                    body: Some(&empty_body),
                    cwd: input.cwd,
                    env: input.env,
                    timeout_ms: 20_000,
                    max_retries: None,
                    deadline_ms: None,
                },
            )?;
            invalidate_seat_runtime(account["provider"].as_str().unwrap_or(""), input.env);
            Ok(AccountsCliResult::new(
                0,
                redact_secrets(&format!("Unpaused account \"{lbl}\"."), &[]),
            ))
        }
        "share" => handle_share(input),
        "accept" => handle_accept(input),
        "unshare" => {
            let label_arg = input.operands.first().map(|s| s.trim()).unwrap_or("");
            let all_flag = opt_flag(input.options, "--all");
            let provider_filter = opt_str(input.options, "--provider").filter(|s| !s.is_empty());
            if (!label_arg.is_empty()) == all_flag {
                return Ok(AccountsCliResult::new(
                    2,
                    "Specify either LABEL or --all on pdd accounts unshare, not both.",
                ));
            }
            let payloads = match build_unshare_payloads(
                opt_str(input.options, "--user"),
                opt_str(input.options, "--with"),
            ) {
                Ok(p) => p,
                Err(msg) => return Ok(AccountsCliResult::new(2, msg)),
            };
            if payloads.is_empty() {
                return Ok(AccountsCliResult::new(
                    2,
                    "Use pdd accounts unshare LABEL --user USER or pass --with USER|ORG/TEAM[,...].",
                ));
            }
            let target_accounts: Vec<Value> = if all_flag {
                let listed = fetch_accounts_list(input.cwd, input.env, false)?;
                let owned: Vec<Value> = listed
                    .into_parts()
                    .0
                    .into_iter()
                    .filter(|a| {
                        is_owned_account(a)
                            && provider_filter.is_none_or(|p| {
                                a.get("provider").and_then(Value::as_str) == Some(p)
                            })
                    })
                    .collect();
                if owned.is_empty() {
                    let msg = match provider_filter {
                        Some(p) => format!("No owned {p} Cloud accounts found."),
                        None => "No owned Cloud accounts found.".to_string(),
                    };
                    return Ok(AccountsCliResult::new(1, msg));
                }
                owned
            } else {
                vec![
                    resolve_account(Some(label_arg), input.cwd, input.env, provider_filter)?
                        .account()
                        .clone(),
                ]
            };

            for acc in &target_accounts {
                let aid = acc.get("account_id").and_then(Value::as_str).unwrap_or("");
                for item in &payloads {
                    cloud_accounts_request(
                        "POST",
                        &format!("/v1/accounts/{}/unshare", encode_path_segment(aid)),
                        &CloudRequestOptions {
                            body: Some(item.body()),
                            cwd: input.cwd,
                            env: input.env,
                            timeout_ms: 20_000,
                            max_retries: None,
                            deadline_ms: None,
                        },
                    )?;
                }
            }
            if target_accounts.len() == 1 && payloads.len() == 1 {
                let lbl = target_accounts[0]
                    .get("label")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                return Ok(AccountsCliResult::new(
                    0,
                    format!("Revoked \"{lbl}\" access for {}.", payloads[0].display()),
                ));
            }
            let accts: Vec<String> = target_accounts
                .iter()
                .map(|a| {
                    format!(
                        "\"{}\"",
                        a.get("label").and_then(Value::as_str).unwrap_or("")
                    )
                })
                .collect();
            let targets: Vec<&str> = payloads.iter().map(|p| p.display()).collect();
            Ok(AccountsCliResult::new(
                0,
                format!(
                    "Revoked {} access for {}.",
                    accts.join(", "),
                    targets.join(", ")
                ),
            ))
        }
        "leave" => {
            let provider_filter = opt_str(input.options, "--provider").filter(|s| !s.is_empty());
            let target = input.operands.first().map(|s| s.trim()).unwrap_or("");
            if target.is_empty() {
                return Err(
                    CloudAccountsError::new("Account label is required.", "missing_label")
                        .with_exit_code(2),
                );
            }
            let listed = fetch_accounts_list(input.cwd, input.env, false)?;
            let remaining_snapshot = listed.accounts().to_vec();
            let resolved = match resolve_account_from_listed(Some(target), listed, provider_filter)
            {
                Ok(resolved) => resolved,
                Err(err) if err.code() == "not_found" => {
                    if let Some(local_account) =
                        find_local_stale_account_for_cleanup(target, provider_filter, input.env)
                    {
                        return Ok(finish_removal_cleanup(
                            "leave",
                            true,
                            &local_account,
                            &remaining_snapshot,
                            provider_filter,
                            input.env,
                        ));
                    }
                    return Err(err);
                }
                Err(err) => return Err(err),
            };
            let account = resolved.account();
            let acc_id = account
                .get("account_id")
                .and_then(Value::as_str)
                .unwrap_or("");
            let empty_body = json!({});
            match cloud_accounts_request(
                "POST",
                &format!("/v1/accounts/{}/leave", encode_path_segment(acc_id)),
                &CloudRequestOptions {
                    body: Some(&empty_body),
                    cwd: input.cwd,
                    env: input.env,
                    timeout_ms: 20_000,
                    max_retries: None,
                    deadline_ms: None,
                },
            ) {
                Ok(_) => Ok(finish_removal_cleanup(
                    "leave",
                    false,
                    account,
                    resolved.accounts(),
                    provider_filter,
                    input.env,
                )),
                Err(err)
                    if (err.status() == 404 || err.code() == "not_found")
                        && has_local_reference_to_account(account, input.env) =>
                {
                    if let Some(remaining) =
                        confirm_seat_absent_remotely(acc_id, input.cwd, input.env)
                    {
                        return Ok(finish_removal_cleanup(
                            "leave",
                            true,
                            account,
                            &remaining,
                            provider_filter,
                            input.env,
                        ));
                    }
                    Err(err)
                }
                Err(err) => Err(err),
            }
        }
        "remove" => {
            let provider_filter = opt_str(input.options, "--provider").filter(|s| !s.is_empty());
            let target = input.operands.first().map(|s| s.trim()).unwrap_or("");
            if target.is_empty() {
                return Err(
                    CloudAccountsError::new("Account label is required.", "missing_label")
                        .with_exit_code(2),
                );
            }
            let listed = fetch_accounts_list(input.cwd, input.env, false)?;
            let remaining_snapshot = listed.accounts().to_vec();
            let resolved = match resolve_account_from_listed(Some(target), listed, provider_filter)
            {
                Ok(resolved) => resolved,
                Err(err) if err.code() == "not_found" => {
                    if let Some(local_account) =
                        find_local_stale_account_for_cleanup(target, provider_filter, input.env)
                    {
                        if is_non_owner_account(&local_account) {
                            return Ok(AccountsCliResult::new(
                                1,
                                format_non_owner_remove_hint(
                                    &local_account,
                                    &remaining_snapshot,
                                    provider_filter,
                                ),
                            ));
                        }
                        return Ok(finish_removal_cleanup(
                            "remove",
                            true,
                            &local_account,
                            &remaining_snapshot,
                            provider_filter,
                            input.env,
                        ));
                    }
                    return Err(err);
                }
                Err(err) => return Err(err),
            };
            let account = resolved.account();
            if is_non_owner_account(account) {
                return Ok(AccountsCliResult::new(
                    1,
                    format_non_owner_remove_hint(account, resolved.accounts(), provider_filter),
                ));
            }
            let acc_id = account
                .get("account_id")
                .and_then(Value::as_str)
                .unwrap_or("");
            match cloud_accounts_request(
                "DELETE",
                &format!("/v1/accounts/{}", encode_path_segment(acc_id)),
                &CloudRequestOptions {
                    body: None,
                    cwd: input.cwd,
                    env: input.env,
                    timeout_ms: 20_000,
                    max_retries: None,
                    deadline_ms: None,
                },
            ) {
                Ok(_) => Ok(finish_removal_cleanup(
                    "remove",
                    false,
                    account,
                    resolved.accounts(),
                    provider_filter,
                    input.env,
                )),
                Err(err) if is_non_owner_delete_error(&err, account) => Ok(AccountsCliResult::new(
                    1,
                    format_non_owner_remove_hint(account, resolved.accounts(), provider_filter),
                )),
                Err(err)
                    if (err.status() == 404 || err.code() == "not_found")
                        && has_local_reference_to_account(account, input.env) =>
                {
                    if let Some(remaining) =
                        confirm_seat_absent_remotely(acc_id, input.cwd, input.env)
                    {
                        return Ok(finish_removal_cleanup(
                            "remove",
                            true,
                            account,
                            &remaining,
                            provider_filter,
                            input.env,
                        ));
                    }
                    Err(err)
                }
                Err(err) => Err(err),
            }
        }
        "log" => {
            let provider_filter = opt_str(input.options, "--provider").filter(|s| !s.is_empty());
            let resolved = resolve_account(
                input.operands.first().map(String::as_str),
                input.cwd,
                input.env,
                provider_filter,
            )?;
            let account = resolved.account();
            let acc_id = account
                .get("account_id")
                .and_then(Value::as_str)
                .unwrap_or("");
            let lbl = account
                .get("label")
                .and_then(Value::as_str)
                .unwrap_or(acc_id);
            let data = cloud_accounts_request(
                "GET",
                &format!("/v1/accounts/{}/log", encode_path_segment(acc_id)),
                &CloudRequestOptions {
                    body: None,
                    cwd: input.cwd,
                    env: input.env,
                    timeout_ms: 20_000,
                    max_retries: None,
                    deadline_ms: None,
                },
            )?;
            let entries = data
                .get("entries")
                .or_else(|| data.get("events"))
                .or_else(|| data.get("log"))
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            if opt_flag(input.options, "--json") {
                let payload = json!({
                    "account_id": acc_id,
                    "label": lbl,
                    "entries": entries,
                });
                let body = serde_json::to_string_pretty(&redact_json_value(&payload, &[]))
                    .unwrap_or_else(|_| "{}".to_string());
                return Ok(AccountsCliResult::new(0, body));
            }
            if entries.is_empty() {
                return Ok(AccountsCliResult::new(
                    0,
                    format!("No audit events recorded for \"{lbl}\"."),
                ));
            }
            let lines: Vec<String> = entries
                .iter()
                .map(|r| {
                    let ts = r
                        .get("created_at")
                        .or_else(|| r.get("at"))
                        .or_else(|| r.get("timestamp"))
                        .and_then(Value::as_str)
                        .unwrap_or("-");
                    let ev = r
                        .get("event")
                        .or_else(|| r.get("action"))
                        .and_then(Value::as_str)
                        .unwrap_or("event");
                    let actor = r
                        .get("actor_login")
                        .or_else(|| r.get("actor"))
                        .or_else(|| r.get("machine_label"))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(|a| format!("  ({a})"))
                        .unwrap_or_default();
                    let detail = r
                        .get("detail")
                        .or_else(|| r.get("note"))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(|d| format!("  {d}"))
                        .unwrap_or_default();
                    format!("{ts}  {ev}{actor}{detail}")
                })
                .collect();
            Ok(AccountsCliResult::new(
                0,
                redact_secrets(&lines.join("\n"), &[]),
            ))
        }
        _ => Ok(AccountsCliResult::new(
            2,
            "Unsupported accounts command. Run pdd accounts --help.",
        )),
    }
}

pub fn run_accounts_cli(input: &AccountsCliInput<'_>) -> AccountsCliResult {
    let sub = if input.command_id == "accounts" {
        "list"
    } else {
        input
            .command_id
            .strip_prefix("accounts.")
            .unwrap_or(input.command_id)
    };
    if sub == "list" && opt_flag(input.options, "--verify") {
        return listing::verify::run_verify(input);
    }
    let is_json = opt_flag(input.options, "--json");
    if !is_json && AUTO_CLEANUP_SUBCOMMANDS.contains(&sub) {
        let ver = env!("CARGO_PKG_VERSION");
        let marker_path = pdd_infra::fs_safe::resolve_pdd_state_base(input.env)
            .join("pdd-auto-switch-cleanup.version");
        let already_cleaned = std::fs::read_to_string(&marker_path)
            .map(|s| s.trim() == ver)
            .unwrap_or(false);
        if !already_cleaned {
            let removed = cleanup_installed_auto_switch_blocks(input.env);
            if !removed.is_empty() || marker_path.parent().is_some_and(|p| p.is_dir()) {
                let _ = pdd_infra::fs_safe::write_atomic_private(
                    &marker_path,
                    format!("{ver}\n").as_bytes(),
                    0o700,
                    0o600,
                );
            }
            let is_quiet = opt_flag(input.options, "--quiet");
            if !is_quiet {
                if let Some(notice) = format_auto_switch_cleanup_notice(&removed) {
                    pdd_infra::subprocess::write_stderr_safe(&format!("{notice}\n"));
                }
            }
        }
    }
    match dispatch_accounts_inner(sub, input) {
        Ok(res) => res,
        Err(err) => AccountsCliResult::new(err.exit_code(), err.redacted_message()),
    }
}

#[cfg(test)]
mod saved_list_fallback_tests {
    use super::*;

    #[test]
    fn transport_diagnosis_error_preserves_remediation_prose_against_short_known_secret() {
        let diag = pdd_infra::http::diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai",
            &["certificate not valid for name".to_string()],
            false,
            &["etc".to_string()],
        );
        let err = CloudAccountsError::from_transport_diagnosis(diag);
        // Simulate a short ambient secret remembered globally; `redacted_message()` must still
        // preserve the fixed `Check /etc/hosts` remediation prose intact.
        assert!(
            err.redacted_message().contains("Check /etc/hosts"),
            "fixed remediation prose must stay intact: {}",
            err.redacted_message()
        );
    }

    #[test]
    fn saved_list_fallback_preserves_tls_error_over_prior_transient_error() {
        let primary = CloudAccountsError::new("HTTP 503", "http_error").with_status(503);
        let tls_fallback = CloudAccountsError::new("wrong TLS certificate", "tls_error");
        let chosen = select_saved_list_fallback_error(primary, tls_fallback);
        assert_eq!(chosen.code(), "tls_error");
        assert!(chosen.message().contains("wrong TLS certificate"));

        let primary2 = CloudAccountsError::new("HTTP 503", "http_error").with_status(503);
        let net_fallback = CloudAccountsError::new("timed out", "timeout");
        let chosen2 = select_saved_list_fallback_error(primary2, net_fallback);
        assert_eq!(chosen2.code(), "http_error");
        assert_eq!(chosen2.status(), 503);
    }
}
