// Prompt: prompts/cli/accounts-cli.prompt.md

use crate::cli::format::{
    account_email_metadata, extract_effective_reauth_reason, humanize_reauth_reason,
    insert_reauth_json_fields, reauth_reason_action_hint, sanitize_status_text,
    with_left_percent_fields, SeatCheckAges,
};
use crate::cli::share::is_owned_account;
use crate::cli::{opt_flag, AccountsCliInput, AccountsCliResult};
use crate::cloud::client::{cloud_accounts_request_with_status, CloudRequestOptions};
use crate::core::types::{now_epoch_ms, parse_iso_to_epoch_ms};
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{json, Value};

const VERIFY_FAILED: &str = "Could not verify Cloud accounts.";
const VERIFY_HEADING: &str = "Live quota and sign-in check";

pub(in crate::cli) fn run_verify(input: &AccountsCliInput<'_>) -> AccountsCliResult {
    let response = cloud_accounts_request_with_status(
        "POST",
        "/v1/accounts/verify",
        &CloudRequestOptions {
            body: Some(&json!({})),
            cwd: input.cwd,
            env: input.env,
            timeout_ms: 30_000,
            max_retries: Some(0),
            deadline_ms: None,
        },
    );
    let payload = match response {
        Ok((200, payload)) => payload,
        Err(err) if err.status() == 401 => {
            // The HTTP client appends its local recovery hint after the server diagnostic.
            let hint = err.message().rsplit_once('\n').map_or("", |(_, hint)| hint);
            return AccountsCliResult::new(1, format!("{VERIFY_FAILED}\n{hint}"));
        }
        _ => return AccountsCliResult::new(1, VERIFY_FAILED),
    };

    let now_ms = now_epoch_ms();
    let Some(seats) = payload
        .get("accounts")
        .and_then(Value::as_array)
        .and_then(|accounts| {
            accounts
                .iter()
                .map(|account| VerifiedSeat::from_reply(account, now_ms))
                .collect::<Option<Vec<_>>>()
        })
    else {
        return AccountsCliResult::new(1, VERIFY_FAILED);
    };

    let message = if opt_flag(input.options, "--json") {
        let accounts: Vec<_> = seats.into_iter().map(VerifiedSeat::into_json).collect();
        let payload = redact_json_value(&json!({ "accounts": accounts }), &[]);
        serde_json::to_string_pretty(&payload).expect("JSON value serializes")
    } else {
        let mut lines = vec![VERIFY_HEADING.to_string()];
        if seats.is_empty() {
            lines.push("No enrolled seats to verify.".to_string());
        }
        lines.extend(seats.iter().map(VerifiedSeat::line));
        redact_secrets(&lines.join("\n"), &[])
    };
    AccountsCliResult::new(0, message)
}

/// One Cloud result, with shared age formatting and a static diagnostic for both output forms.
struct VerifiedSeat<'a> {
    account: &'a Value,
    provider: &'a str,
    label: &'a str,
    ages: SeatCheckAges,
    stale: bool,
    outcome: &'static str,
    diagnostic: Option<&'static str>,
}

impl<'a> VerifiedSeat<'a> {
    fn from_reply(account: &'a Value, now_ms: i64) -> Option<Self> {
        let text = |key| account.get(key)?.as_str().filter(|s| !s.trim().is_empty());
        text("account_id")?;
        text("state")?;
        account.get("is_owner")?.as_bool()?;
        let provider = text("provider")?;
        let label = text("label")?;
        for key in ["quota_checked_at", "signin_verified_at"] {
            match account.get(key)? {
                Value::Null => (),
                Value::String(raw) => {
                    parse_iso_to_epoch_ms(raw)?;
                }
                _ => return None,
            }
        }
        let stale = account.get("stale")?.as_bool()?;
        let code = account.get("verify_error_code")?;
        let (outcome, diagnostic) = match (text("verify_status")?, code.as_str()) {
            ("verified", None) if code.is_null() => ("verified", None),
            ("cooldown", Some("quota_cooldown")) => {
                ("cooldown", Some("Provider quota or rate limit is active."))
            }
            ("unverifiable", Some("verification_unavailable")) => {
                ("unverifiable", Some("Could not complete the live check."))
            }
            ("unverifiable", Some("verification_skipped")) => (
                "unverifiable",
                Some("This seat is unavailable for a live check."),
            ),
            (
                "refused",
                Some("agy_oauth_invalid_grant" | "codex_invalid_grant" | "credential_refused"),
            ) => ("sign in", Some("Provider rejected sign-in. Sign in again.")),
            _ => return None,
        };
        Some(Self {
            account,
            provider,
            label,
            ages: SeatCheckAges::of(account, now_ms),
            stale,
            outcome,
            diagnostic,
        })
    }

    fn into_json(self) -> Value {
        let mut fields = self.account.as_object().expect("validated seat").clone();
        let owned = is_owned_account(self.account);
        if !owned {
            fields.insert("provider_email".into(), Value::Null);
            fields.remove("last_refresh_error");
            fields.remove("shared_with");
        } else if let Some(email) = account_email_metadata(self.account) {
            fields.insert("provider_email".into(), email);
        }
        let effective_state = if self.outcome == "sign in" {
            "reauth_required"
        } else {
            self.account
                .get("state")
                .and_then(Value::as_str)
                .unwrap_or("")
        };
        insert_reauth_json_fields(&mut fields, self.account, effective_state, owned);
        fields.insert("verify_error_message".into(), json!(self.diagnostic));
        self.ages.insert_json_fields(&mut fields);
        fields.insert("stale".into(), json!(self.stale));
        with_left_percent_fields(&Value::Object(fields))
    }

    fn line(&self) -> String {
        let provider = sanitize_status_text(Some(self.provider));
        let label = sanitize_status_text(Some(self.label));
        let mut line = format!(
            "{provider} {label}: {} · {}",
            self.outcome,
            self.ages.text()
        );
        if self.stale {
            line.push_str(" · cached quota");
        }
        if self.outcome == "sign in" {
            let owned = is_owned_account(self.account);
            if let Some(raw_reason) = extract_effective_reauth_reason(self.account, owned) {
                let human = humanize_reauth_reason(&raw_reason);
                if !human.is_empty() {
                    line.push_str(&format!(
                        " — Provider rejected sign-in ({human}). Sign in again."
                    ));
                    if let Some(hint) = reauth_reason_action_hint(&raw_reason, Some(self.provider))
                    {
                        line.push(' ');
                        line.push_str(&hint);
                    }
                    return line;
                }
            }
        }
        if let Some(diagnostic) = self.diagnostic {
            line.push_str(" — ");
            line.push_str(diagnostic);
        }
        line
    }
}
