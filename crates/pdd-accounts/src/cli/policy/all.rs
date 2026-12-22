// Prompt: prompts/cli/accounts-cli.prompt.md

//! `pdd accounts policy --all --reset-credits MODE` — one saved-reset choice for every
//! Codex account that the person owns. It only saves the choice.

use crate::cli::share::{fetch_accounts_list, is_owned_account};
use crate::cli::AccountsCliResult;
use crate::cloud::client::update_cloud_account_policy;
use crate::core::types::{sanitize_inline_text, CloudAccountsError};
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

const NOT_CONFIRMED: &str = "PDD Cloud did not confirm the mode";

enum Outcome {
    Set,
    Failed(String),
    /// The owner login of a borrowed account, when Cloud gives it.
    Skipped(Option<String>),
}

struct Row<'a> {
    account_id: &'a str,
    label: &'a str,
    outcome: Outcome,
}

impl Row<'_> {
    fn line(&self, mode: &str) -> String {
        let label = sanitize_inline_text(Some(self.label));
        match &self.outcome {
            Outcome::Set => format!("\"{label}\": reset credits mode {mode}"),
            Outcome::Failed(reason) => format!("\"{label}\": failed, {reason}"),
            Outcome::Skipped(owner) => format!(
                "\"{label}\": skipped, owned by {}",
                owner.as_deref().unwrap_or("unknown owner")
            ),
        }
    }

    fn json(&self) -> Value {
        let mut row = json!({
            "account_id": self.account_id,
            "label": self.label,
            "provider": "codex",
        });
        match &self.outcome {
            Outcome::Set => row["result"] = json!("set"),
            Outcome::Failed(reason) => {
                row["result"] = json!("failed");
                row["error"] = json!(reason);
            }
            Outcome::Skipped(owner) => {
                row["result"] = json!("skipped");
                row["owner_login"] = json!(owner);
            }
        }
        row
    }
}

fn set_mode(
    account_id: &str,
    mode: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let patch = json!({ "reset_credits_mode": mode });
    let reply = update_cloud_account_policy(account_id, &patch, cwd, env, 20_000)
        .map_err(|err| sanitize_inline_text(Some(err.message())))?;
    let saved = reply
        .pointer("/account/reset_credits_mode")
        .and_then(Value::as_str);
    if saved == Some(mode) {
        Ok(())
    } else {
        Err(NOT_CONFIRMED.to_string())
    }
}

pub(super) fn run_policy_all(
    mode: &str,
    as_json: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<AccountsCliResult, CloudAccountsError> {
    let text = |account: &Value, key: &str| -> String {
        let value = account.get(key).and_then(Value::as_str).unwrap_or("");
        value.trim().to_string()
    };
    let (accounts, _) = fetch_accounts_list(cwd, env, false)?.into_parts();
    let codex: Vec<(String, String, &Value)> = accounts
        .iter()
        .filter(|account| {
            account.get("provider").and_then(Value::as_str) == Some("codex")
                && account.get("revoked").and_then(Value::as_bool) != Some(true)
        })
        .map(|account| {
            let id = text(account, "account_id");
            let label = text(account, "label");
            let label = if label.is_empty() { id.clone() } else { label };
            (id, label, account)
        })
        .collect();
    if !codex
        .iter()
        .any(|(_, _, account)| is_owned_account(account))
    {
        return Ok(AccountsCliResult::new(
            1,
            "No owned codex Cloud accounts found.",
        ));
    }

    let rows: Vec<Row<'_>> = codex
        .iter()
        .map(|(account_id, label, account)| {
            let outcome = if is_owned_account(account) {
                match set_mode(account_id, mode, cwd, env) {
                    Ok(()) => Outcome::Set,
                    Err(reason) => Outcome::Failed(reason),
                }
            } else {
                let owner = sanitize_inline_text(Some(&text(account, "owner_login")));
                Outcome::Skipped((!owner.is_empty()).then_some(owner))
            };
            Row {
                account_id,
                label,
                outcome,
            }
        })
        .collect();

    let count = |wanted: fn(&Outcome) -> bool| rows.iter().filter(|r| wanted(&r.outcome)).count();
    let set = count(|o| matches!(o, Outcome::Set));
    let failed = count(|o| matches!(o, Outcome::Failed(_)));
    let skipped = count(|o| matches!(o, Outcome::Skipped(_)));
    let exit_code = i32::from(failed > 0);

    if as_json {
        let report = json!({
            "reset_credits_mode": mode,
            "accounts": rows.iter().map(Row::json).collect::<Vec<_>>(),
            "set": set,
            "failed": failed,
            "skipped": skipped,
        });
        let body = serde_json::to_string_pretty(&redact_json_value(&report, &[]))
            .unwrap_or_else(|_| "{}".to_string());
        return Ok(AccountsCliResult::json_report(exit_code, body));
    }

    let mut summary = format!(
        "Set {set} of {} owned Codex accounts to {mode}.",
        set + failed
    );
    if failed > 0 {
        summary.push_str(&format!(" {failed} failed."));
    }
    if skipped > 0 {
        let noun = if skipped == 1 { "account" } else { "accounts" };
        summary.push_str(&format!(" Skipped {skipped} shared {noun}."));
    }
    let mut lines: Vec<String> = rows.iter().map(|row| row.line(mode)).collect();
    lines.push(summary);
    Ok(AccountsCliResult::new(
        exit_code,
        redact_secrets(&lines.join("\n"), &[]),
    ))
}
