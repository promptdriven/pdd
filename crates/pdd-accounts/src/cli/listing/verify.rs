// Prompt: prompts/cli/accounts-cli.prompt.md

use crate::cli::format::{
    account_email_metadata, extract_effective_reauth_reason, humanize_reauth_reason,
    insert_reauth_json_fields, reauth_reason_action_hint, sanitize_status_text,
    with_left_percent_fields, SeatCheckAges,
};
use crate::cli::listing::sessions::{collect_live_local_sessions, summarize_live_seats};
use crate::cli::share::is_owned_account;
use crate::cli::{opt_flag, opt_str, AccountsCliInput, AccountsCliResult};
use crate::cloud::client::{cloud_accounts_request_with_status, CloudRequestOptions};
use crate::core::types::{now_epoch_ms, parse_iso_to_epoch_ms, CloudAccountsError};
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{json, Value};

const VERIFY_FAILED: &str = "Could not verify Cloud accounts.";
const VERIFY_HEADING: &str = "Live quota and sign-in check";

pub(in crate::cli) fn format_verify_error(err: &CloudAccountsError) -> AccountsCliResult {
    if err.status() == 401 {
        // Only emit the locally generated recovery hint attached by the HTTP client;
        // never parse or forward arbitrary untrusted text from a 401 server body.
        if let Some(hint) = err.local_hint().map(str::trim).filter(|h| !h.is_empty()) {
            let safe_hint = redact_secrets(hint, &[]);
            return AccountsCliResult::new(1, format!("{VERIFY_FAILED}\n{safe_hint}"));
        }
        return AccountsCliResult::new(1, VERIFY_FAILED);
    }
    // Preserve locally diagnosed, pre-redacted transport failures (TLS/DNS/proxy/timeout, #4399).
    if err.is_transport_diagnosis() {
        let diag = err.redacted_message();
        let diag = diag.trim();
        if !diag.is_empty() {
            return AccountsCliResult::new(1, format!("{VERIFY_FAILED}\n{diag}"));
        }
    }
    AccountsCliResult::new(1, VERIFY_FAILED)
}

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
        Err(err) => return format_verify_error(&err),
        _ => return AccountsCliResult::new(1, VERIFY_FAILED),
    };

    let now_ms = now_epoch_ms();
    let Some(raw_accounts) = payload.get("accounts").and_then(Value::as_array) else {
        return AccountsCliResult::new(1, VERIFY_FAILED);
    };
    let Some(seats) = raw_accounts
        .iter()
        .map(|account| VerifiedSeat::from_reply(account, now_ms))
        .collect::<Option<Vec<_>>>()
    else {
        return AccountsCliResult::new(1, VERIFY_FAILED);
    };

    let provider_filter = opt_str(input.options, "--provider").filter(|s| !s.is_empty());
    let active_only = opt_flag(input.options, "--active");
    let total_unfiltered = seats.len();
    let live_usage = if active_only {
        Some(summarize_live_seats(&collect_live_local_sessions(
            input.env, now_ms,
        )))
    } else {
        None
    };
    let seats: Vec<_> = seats
        .into_iter()
        .filter(|seat| {
            if let Some(pf) = provider_filter {
                if seat.provider != pf {
                    return false;
                }
            }
            if let Some(ref usage) = live_usage {
                let acc_id = seat
                    .account
                    .get("account_id")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let count = usage
                    .get(seat.provider)
                    .and_then(|m| m.get(acc_id))
                    .map_or(0, |u| u.count);
                if count == 0 {
                    return false;
                }
            }
            true
        })
        .collect();

    if opt_flag(input.options, "--json") {
        let accounts: Vec<_> = seats.into_iter().map(VerifiedSeat::into_json).collect();
        let payload = redact_json_value(&json!({ "accounts": accounts }), &[]);
        let message = serde_json::to_string_pretty(&payload).expect("JSON value serializes");
        return AccountsCliResult::new(0, message);
    }

    let mut lines = vec![VERIFY_HEADING.to_string()];
    if seats.is_empty() {
        if total_unfiltered == 0 {
            lines.push("No enrolled seats to verify.".to_string());
        } else if active_only {
            lines.push("No active Cloud seats to verify.".to_string());
        } else if let Some(pf) = provider_filter {
            lines.push(format!("No enrolled {pf} seats to verify."));
        } else {
            lines.push("No matching seats to verify.".to_string());
        }
    }
    lines.extend(seats.iter().map(VerifiedSeat::line));
    let message = redact_secrets(&lines.join("\n"), &[]);
    let visible_refused: Vec<&Value> = seats
        .iter()
        .filter(|seat| seat.outcome == "sign in")
        .map(|seat| seat.account)
        .collect();
    let eligible_reauth =
        super::reauth::collect_eligible_reauth_seats_from_refused(&visible_refused, raw_accounts);
    super::reauth::maybe_run_interactive_reauth(message, &eligible_reauth, input)
}

pub(in crate::cli) struct SingleSeatVerification {
    pub outcome: &'static str,
    pub diagnostic: Option<&'static str>,
    pub stale: bool,
    pub account_json: Value,
}

fn select_verified_target<'a>(
    accounts: &'a [Value],
    provider: &str,
    account_id: &str,
    now_ms: i64,
) -> Option<VerifiedSeat<'a>> {
    // Require non-empty exact (provider, account_id) tuple equality and reject duplicates.
    if provider.is_empty()
        || provider.trim() != provider
        || account_id.is_empty()
        || account_id.trim() != account_id
    {
        return None;
    }
    let mut matched = accounts.iter().filter(|raw| {
        raw.get("account_id").and_then(Value::as_str) == Some(account_id)
            && raw.get("provider").and_then(Value::as_str) == Some(provider)
    });
    let raw = matched.next()?;
    if matched.next().is_some() {
        return None;
    }
    VerifiedSeat::from_reply(raw, now_ms)
}

/// Runs live verification via `POST /v1/accounts/verify` and extracts the verified record for
/// `(provider, account_id)` (used by `pdd accounts <LABEL> --fresh` / `info` / `show --fresh`).
pub(in crate::cli) fn verify_single_account(
    provider: &str,
    account_id: &str,
    input: &AccountsCliInput<'_>,
) -> Result<SingleSeatVerification, AccountsCliResult> {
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
        Err(err) => return Err(format_verify_error(&err)),
        _ => return Err(AccountsCliResult::new(1, VERIFY_FAILED)),
    };
    let now_ms = now_epoch_ms();
    let Some(accounts) = payload.get("accounts").and_then(Value::as_array) else {
        return Err(AccountsCliResult::new(1, VERIFY_FAILED));
    };
    let Some(seat) = select_verified_target(accounts, provider, account_id, now_ms) else {
        return Err(AccountsCliResult::new(1, VERIFY_FAILED));
    };
    let outcome = seat.outcome;
    let diagnostic = seat.diagnostic;
    let stale = seat.stale;
    let account_json = seat.into_json();
    Ok(SingleSeatVerification {
        outcome,
        diagnostic,
        stale,
        account_json,
    })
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_verify_error_preserves_transport_diagnostics_and_only_trusted_401_hints() {
        let diag = pdd_infra::http::diagnose_cloud_transport_error(
            "https://accounts.promptdriven.ai",
            &["certificate not valid for name".to_string()],
            false,
            &[],
        );
        let transport_err = CloudAccountsError::from_transport_diagnosis(diag);
        let res = format_verify_error(&transport_err);
        assert_eq!(res.exit_code, 1);
        assert!(res.message.starts_with(VERIFY_FAILED), "{}", res.message);
        assert!(
            res.message.contains("Check /etc/hosts") || res.message.contains("TLS"),
            "transport diagnosis must survive verify failure: {}",
            res.message
        );

        // Trusted local_hint is preserved even when the server body has untrusted text.
        let trusted_401 =
            CloudAccountsError::new("untrusted server body\ninjected final line", "http_error")
                .with_status(401)
                .with_local_hint("Token from GH_TOKEN was rejected (401).");
        let res_401 = format_verify_error(&trusted_401);
        assert_eq!(
            res_401.message,
            format!("{VERIFY_FAILED}\nToken from GH_TOKEN was rejected (401).")
        );

        // Untrusted multiline 401 WITHOUT local_hint must NEVER echo server lines.
        let untrusted_multi_401 = CloudAccountsError::new(
            "line1\nsecret server error mentioning gh auth login",
            "http_error",
        )
        .with_status(401);
        assert_eq!(
            format_verify_error(&untrusted_multi_401).message,
            VERIFY_FAILED
        );

        // Untrusted single-line 401 containing 'gh auth login' WITHOUT local_hint must NOT echo.
        let untrusted_mixed_401 =
            CloudAccountsError::new("leaked detail: run gh auth login with secret", "http_error")
                .with_status(401);
        assert_eq!(
            format_verify_error(&untrusted_mixed_401).message,
            VERIFY_FAILED
        );

        let err_503 = CloudAccountsError::new("untrusted 503", "http_error").with_status(503);
        assert_eq!(format_verify_error(&err_503).message, VERIFY_FAILED);
    }

    #[test]
    fn select_verified_target_enforces_exact_provider_and_rejects_duplicates() {
        let now_ms = parse_iso_to_epoch_ms("2026-12-28T10:00:00Z").unwrap();
        let make_seat = |provider: &str, id: &str| {
            json!({
                "account_id": id,
                "label": "seat-1",
                "provider": provider,
                "state": "ready",
                "is_owner": true,
                "verify_status": "verified",
                "verify_error_code": null,
                "stale": false,
                "quota_checked_at": "2026-12-28T09:59:00Z",
                "signin_verified_at": "2026-12-28T09:59:00Z"
            })
        };
        // Wrong provider with same account_id is rejected.
        let wrong_prov = vec![make_seat("claude", "acc_shared")];
        assert!(select_verified_target(&wrong_prov, "codex", "acc_shared", now_ms).is_none());

        // Missing/blank provider is never a wildcard and fails closed.
        assert!(select_verified_target(&wrong_prov, "", "acc_shared", now_ms).is_none());
        assert!(select_verified_target(&wrong_prov, "   ", "acc_shared", now_ms).is_none());
        assert!(select_verified_target(&wrong_prov, " claude ", "acc_shared", now_ms).is_none());
        assert!(select_verified_target(&wrong_prov, "claude", " acc_shared ", now_ms).is_none());

        // Exact (provider, account_id) succeeds even alongside another provider's same account_id.
        let mixed = vec![
            make_seat("claude", "acc_shared"),
            make_seat("codex", "acc_shared"),
        ];
        let matched = select_verified_target(&mixed, "codex", "acc_shared", now_ms)
            .expect("exact provider match");
        assert_eq!(matched.provider, "codex");

        // Duplicate matching (provider, account_id) is rejected as ambiguous.
        let dup = vec![
            make_seat("codex", "acc_shared"),
            make_seat("codex", "acc_shared"),
        ];
        assert!(select_verified_target(&dup, "codex", "acc_shared", now_ms).is_none());
    }
}
