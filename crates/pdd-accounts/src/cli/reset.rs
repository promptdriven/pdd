// Prompt: prompts/cli/accounts-cli.prompt.md

//! Safe `pdd accounts reset` implementation for Codex and Claude seats (#3791 / #3784).

use super::format::{format_account_quota_summary, sanitize_status_text};
use super::share::resolve_account;
use crate::cloud::classify::is_reauth_required_account;
use crate::cloud::client::reset_cloud_account_usage_with_type;
use crate::cloud::state::{
    mark_local_account_reauth_required, read_cloud_accounts_state, write_cloud_accounts_state,
    StateUpdate,
};
use crate::config::local_pool::load_login_pool;
use crate::core::types::CloudAccountsError;
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::path::Path;

pub struct ResetCommandInput<'a> {
    pub label: Option<&'a str>,
    pub provider: Option<&'a str>,
    pub credit_id: Option<&'a str>,
    pub reset_type: Option<&'a str>,
    pub dry_run: bool,
    pub yes: bool,
    pub json: bool,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub stdin_is_tty: bool,
    pub stdout_is_tty: bool,
    pub stdin_text: Option<&'a str>,
}

fn normalize_reset_type(raw: &str) -> Result<&'static str, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "general" => Ok("general"),
        "fable_opus" | "fable" | "opus" => Ok("fable_opus"),
        _ => Err(format!(
            "Invalid --reset-type value \"{raw}\": expected \"general\", \"fable_opus\", \"fable\", or \"opus\"."
        )),
    }
}

pub fn is_autopilot_reset_blocked(cwd: &Path, env: &BTreeMap<String, String>) -> bool {
    let has_non_empty = |key: &str| env.get(key).is_some_and(|s| !s.trim().is_empty());
    let in_automated_run = env.get("PDD_AUTOPILOT_RUN").map(String::as_str) == Some("1")
        || env.get("PDD_AUTOPILOT_WORKER").map(String::as_str) == Some("1")
        || env.get("PDD_CLOUD_STEP_ISOLATED").map(String::as_str) == Some("1")
        || has_non_empty("PDD_AUTOPILOT_CONTEXT")
        || has_non_empty("PDD_AGENT_SESSION")
        || has_non_empty("CLAUDECODE")
        || has_non_empty("CODEX_CI")
        || has_non_empty("CODEX_THREAD_ID")
        || has_non_empty("CODEX_MANAGED_BY_NPM");
    if !in_automated_run {
        return false;
    }
    if env.get("PDD_ACCOUNTS_ALLOW_RESET").map(String::as_str) == Some("1") {
        return false;
    }
    if let Ok(pool) = load_login_pool(cwd, env, None, None) {
        if pool.reset() == "allow" {
            return false;
        }
    }
    true
}

fn read_confirmation_answer(question: &str, stdin_text: Option<&str>) -> Option<String> {
    if let Some(injected) = stdin_text {
        return Some(
            injected
                .lines()
                .next()
                .unwrap_or("")
                .trim_end_matches(['\r', '\n'])
                .to_string(),
        );
    }
    let mut stdout = io::stdout();
    let _ = write!(stdout, "{question}");
    let _ = stdout.flush();
    let mut line = String::new();
    match io::stdin().lock().read_line(&mut line) {
        Ok(0) | Err(_) => None,
        Ok(_) => Some(line.trim_end_matches(['\r', '\n']).to_string()),
    }
}

fn count_credits_array(credits: &[Value]) -> i64 {
    credits
        .iter()
        .filter(|item| item.get("paused").and_then(Value::as_bool) != Some(true))
        .map(
            |item| match item.get("resets_left").filter(|v| !v.is_null()) {
                Some(v) => v.as_i64().filter(|n| *n > 0).unwrap_or(0),
                None => 1,
            },
        )
        .sum()
}

pub fn run_reset_command(
    input: &ResetCommandInput<'_>,
) -> Result<(i32, String), CloudAccountsError> {
    let reset_type = match input.reset_type.map(str::trim).filter(|s| !s.is_empty()) {
        Some(raw) => match normalize_reset_type(raw) {
            Ok(norm) => Some(norm),
            Err(msg) => return Ok((2, redact_secrets(&msg, &[]))),
        },
        None => None,
    };

    let provider_filter = input.provider.filter(|s| !s.is_empty());
    let resolved = resolve_account(input.label, input.cwd, input.env, provider_filter)?;
    let account = resolved.account();
    let acc_id = account
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("");
    let acc_label = account
        .get("label")
        .and_then(Value::as_str)
        .unwrap_or(acc_id);
    let acc_provider = account
        .get("provider")
        .and_then(Value::as_str)
        .unwrap_or("codex");

    if !matches!(acc_provider, "codex" | "claude") {
        return Ok((
            2,
            redact_secrets(
                &format!(
                    "Usage limit resets are only supported for Codex and Claude accounts (\"{acc_label}\" is {acc_provider})."
                ),
                &[],
            ),
        ));
    }
    if reset_type.is_some() && acc_provider != "claude" {
        return Ok((
            2,
            "--reset-type is only supported for Claude accounts.".to_string(),
        ));
    }
    if is_reauth_required_account(account) {
        mark_local_account_reauth_required(acc_id, input.env, None);
        return Ok((
            1,
            redact_secrets(
                &format!(
                    "Account \"{acc_label}\" requires re-authentication (state: reauth_required). Run pdd accounts add --provider {acc_provider} --label {acc_label}."
                ),
                &[],
            ),
        ));
    }
    if account.get("state").and_then(Value::as_str) == Some("paused") {
        return Ok((
            1,
            redact_secrets(
                &format!(
                    "Account \"{acc_label}\" is paused. Run pdd accounts unpause {acc_label} first."
                ),
                &[],
            ),
        ));
    }

    let credit_id = input.credit_id.map(str::trim).filter(|s| !s.is_empty());
    if !input.dry_run {
        if is_autopilot_reset_blocked(input.cwd, input.env) {
            return Ok((
                1,
                "Usage limit reset blocked by local Autopilot policy (reset: \"never\"). Set reset: \"allow\" in pool.json or PDD_ACCOUNTS_ALLOW_RESET=1 to override locally.".to_string(),
            ));
        }
        if !input.yes {
            let has_injected_input = input.stdin_text.is_some();
            if !has_injected_input && !(input.stdin_is_tty && input.stdout_is_tty) {
                return Ok((
                    2,
                    redact_secrets(
                        &format!(
                            "Confirmation required to spend a reset credit on \"{acc_label}\". Re-run interactively, pass --yes, or pass --dry-run to inspect available resets."
                        ),
                        &[],
                    ),
                ));
            }
            let question = format!("Spend 1 usage-limit reset credit on \"{acc_label}\"? [y/N] ");
            let answer = read_confirmation_answer(&question, input.stdin_text).unwrap_or_default();
            let normalized = answer.trim().to_ascii_lowercase();
            if normalized != "y" && normalized != "yes" {
                return Ok((
                    0,
                    redact_secrets(
                        &format!("Cancelled usage limit reset for \"{acc_label}\"."),
                        &[],
                    ),
                ));
            }
        }
    }

    let reply = reset_cloud_account_usage_with_type(
        acc_id,
        credit_id,
        reset_type,
        None,
        input.dry_run,
        input.cwd,
        input.env,
        20_000,
    )?;

    if input.dry_run {
        if input.json {
            let body = serde_json::to_string_pretty(&redact_json_value(&reply, &[]))
                .unwrap_or_else(|_| "{}".to_string());
            return Ok((0, body));
        }
        let count = reply
            .get("available_count")
            .and_then(Value::as_i64)
            .or_else(|| {
                reply
                    .get("credits")
                    .and_then(Value::as_array)
                    .map(|a| count_credits_array(a))
            })
            .unwrap_or(0);
        if count <= 0 {
            let msg = match reset_type {
                Some(rt) => format!(
                    "Account \"{acc_label}\" has 0 available {rt} usage-limit reset credits."
                ),
                None => {
                    format!("Account \"{acc_label}\" has 0 available usage-limit reset credits.")
                }
            };
            return Ok((0, redact_secrets(&msg, &[])));
        }
        let sel = reply
            .get("selected_credit")
            .filter(|v| v.is_object())
            .or_else(|| {
                reply
                    .get("credits")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
            });
        let exp_part = sel
            .and_then(|s| s.get("expires_at").and_then(Value::as_str))
            .map(|e| sanitize_status_text(Some(e)))
            .filter(|s| !s.is_empty())
            .map(|e| format!(", earliest expires {e}"))
            .unwrap_or_default();
        let type_part = if acc_provider == "claude" {
            sel.and_then(|s| s.get("reset_type").and_then(Value::as_str))
                .map(|rt| sanitize_status_text(Some(rt)))
                .filter(|rt| !rt.is_empty())
                .map(|rt| format!(" [{rt}]"))
                .unwrap_or_default()
        } else {
            String::new()
        };
        let id_part = sel
            .and_then(|s| s.get("id").and_then(Value::as_str))
            .map(|id| sanitize_status_text(Some(id)))
            .filter(|s| !s.is_empty())
            .map(|id| format!(" ({id})"))
            .unwrap_or_default();
        let title = sel
            .and_then(|s| {
                s.get("title")
                    .or_else(|| s.get("label"))
                    .and_then(Value::as_str)
            })
            .map(|t| sanitize_status_text(Some(t)))
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "usage limit reset".to_string());
        let plural = if count == 1 { "" } else { "s" };
        let mut msg = format!(
            "Account \"{acc_label}\" has {count} reset credit{plural} available{exp_part}; next selected: {title}{type_part}{id_part}."
        );
        if sel.and_then(|s| s.get("usable_now").and_then(Value::as_bool)) == Some(false) {
            msg.push_str(
                "\nNote: selected reset credit is not currently usable (usable_now: false).",
            );
        }
        if reply
            .get("programmatic_redemption_enabled")
            .and_then(Value::as_bool)
            == Some(false)
        {
            msg.push_str("\nNote: programmatic Claude reset redemption is disabled on PDD Cloud; redeem manually in Claude Settings > Usage -> Reset for free.");
        }
        return Ok((0, redact_secrets(&msg, &[])));
    }

    let updated_account = reply.get("account").filter(|v| v.is_object());
    if let Some(updated_id) =
        updated_account.and_then(|a| a.get("account_id").and_then(Value::as_str))
    {
        let saved = read_cloud_accounts_state(input.env);
        let matches_active = saved
            .active_for(acc_provider)
            .and_then(|c| c.get("account_id").and_then(Value::as_str))
            == Some(updated_id);
        if matches_active {
            let upd = updated_account.unwrap();
            let next_state = upd.get("state").and_then(Value::as_str).unwrap_or("ready");
            let mut next_cooling = saved.cooling().clone();
            if next_state != "cooling" {
                next_cooling.remove(acc_provider);
            }
            let mut next_active = saved.active().clone();
            let mut seat_obj = saved
                .active_for(acc_provider)
                .cloned()
                .unwrap_or_else(Map::new);
            seat_obj.insert("state".to_string(), Value::String(next_state.to_string()));
            seat_obj.insert(
                "five_hour_used_percent".to_string(),
                upd.get("five_hour_used_percent")
                    .filter(|v| v.is_number())
                    .cloned()
                    .unwrap_or_else(|| Value::from(0)),
            );
            seat_obj.insert(
                "five_hour_reset_at".to_string(),
                upd.get("five_hour_reset_at")
                    .cloned()
                    .unwrap_or(Value::Null),
            );
            seat_obj.insert(
                "weekly_used_percent".to_string(),
                upd.get("weekly_used_percent")
                    .filter(|v| v.is_number())
                    .cloned()
                    .unwrap_or_else(|| Value::from(0)),
            );
            seat_obj.insert(
                "weekly_reset_at".to_string(),
                upd.get("weekly_reset_at").cloned().unwrap_or(Value::Null),
            );
            if let Some(rem) = upd
                .get("reset_credits_available")
                .and_then(Value::as_i64)
                .or_else(|| reply.get("remaining_credits").and_then(Value::as_i64))
                .filter(|n| *n >= 0)
            {
                seat_obj.insert("reset_credits_available".to_string(), Value::from(rem));
                if rem == 0 {
                    seat_obj.remove("next_reset_credit_expires_at");
                }
            }
            if let Some(next_exp) = upd
                .get("next_reset_credit_expires_at")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                seat_obj.insert(
                    "next_reset_credit_expires_at".to_string(),
                    Value::String(next_exp.to_string()),
                );
            }
            next_active.insert(acc_provider.to_string(), Value::Object(seat_obj));
            let _ = write_cloud_accounts_state(
                &StateUpdate {
                    enrolled: saved.enrolled(),
                    providers: saved.providers().to_vec(),
                    active: next_active,
                    cooling: next_cooling,
                    reauth: Some(saved.reauth().clone()),
                    managed_claude_token_hashes: Some(saved.managed_claude_token_hashes().to_vec()),
                },
                input.env,
                None,
            );
        }
    }
    super::invalidate_seat_runtime(acc_provider, input.env);

    if input.json {
        let body = serde_json::to_string_pretty(&redact_json_value(&reply, &[]))
            .unwrap_or_else(|_| "{}".to_string());
        return Ok((0, body));
    }
    let rem = reply
        .get("remaining_credits")
        .and_then(Value::as_i64)
        .map(|n| {
            let plural = if n == 1 { "" } else { "s" };
            format!(" ({n} reset credit{plural} remaining)")
        })
        .unwrap_or_default();
    let fallback_quota = serde_json::json!({
        "five_hour_used_percent": 0,
        "weekly_used_percent": 0
    });
    let quota_src = updated_account.unwrap_or(&fallback_quota);
    let eff_label = updated_account
        .and_then(|a| a.get("label").and_then(Value::as_str))
        .unwrap_or(acc_label);
    let msg = format!(
        "Reset usage limits for \"{eff_label}\"{}{rem}.",
        format_account_quota_summary(quota_src)
    );
    Ok((0, redact_secrets(&msg, &[])))
}
