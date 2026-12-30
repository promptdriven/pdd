// Prompt: prompts/cli/accounts-overview.prompt.md

//! Owned re-auth command formatting and interactive `[y/N]` re-sign-in flow
//! for `pdd accounts` and `pdd accounts --fresh`.

use super::{truncate_display_field, MAX_ATTENTION_DISPLAY_FIELD_CHARS, MISSING};
use crate::cli::enroll::{enroll_or_import_account_detailed, EnrollCommandInput, EnrollRunOutcome};
use crate::cli::format::{
    account_provider_email, extract_effective_reauth_reason, humanize_reauth_reason,
    reauth_reason_action_hint, sanitize_label, sanitize_status_text,
};
use crate::cli::share::is_owned_account;
use crate::cli::{opt_flag, AccountsCliInput, AccountsCliResult, AccountsOptionValue};
use crate::core::types::CloudAccountsError;
use pdd_infra::redact::redact_secrets;
use serde_json::Value;
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};

pub(super) const MAX_ATTENTION_REAUTH_SEATS: usize = 5;

const NON_INTERACTIVE_ENV_VARS: &[&str] = &[
    "CI",
    "CONTINUOUS_INTEGRATION",
    "GITHUB_ACTIONS",
    "PDD_NON_INTERACTIVE",
    "PDD_NONINTERACTIVE",
];

pub(super) struct OwnedReauthSeat {
    pub(super) provider: String,
    pub(super) raw_provider: Option<String>,
    pub(super) supported: bool,
    pub(super) display_label: String,
    pub(super) safe_label: Option<String>,
    pub(super) email: Option<String>,
    pub(super) reason_label: Option<String>,
    pub(super) action_hint: Option<String>,
}

impl OwnedReauthSeat {
    pub(super) fn to_eligible(&self) -> Option<EligibleReauthSeat> {
        if !self.supported {
            return None;
        }
        Some(EligibleReauthSeat {
            provider: self.raw_provider.clone()?,
            label: self.safe_label.clone()?,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::cli) struct EligibleReauthSeat {
    pub provider: String,
    pub label: String,
}

pub(super) fn evaluate_owned_reauth_seat(
    account: &Value,
    all_accounts: &[Value],
    provider: &str,
    row_label: &str,
    email: Option<String>,
) -> OwnedReauthSeat {
    let raw_id = account
        .get("account_id")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty() && s.trim() == *s);
    let raw_prov = account
        .get("provider")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty() && s.trim() == *s);
    let exact_supported_provider = raw_prov.filter(|p| matches!(*p, "codex" | "claude" | "agy"));
    let raw_lbl = account.get("label").and_then(Value::as_str);
    let id_unique_in_full_pool = raw_id.is_some_and(|aid| {
        all_accounts
            .iter()
            .filter(|a| a.get("account_id").and_then(Value::as_str) == Some(aid))
            .count()
            == 1
    });
    let same_label_count = match (exact_supported_provider, raw_lbl) {
        (Some(rp), Some(rl)) if !rl.is_empty() => {
            let norm_rl = sanitize_label(rl, "");
            all_accounts
                .iter()
                .filter(|a| {
                    a.get("provider").and_then(Value::as_str) == Some(rp)
                        && a.get("label").and_then(Value::as_str).is_some_and(|l| {
                            l.eq_ignore_ascii_case(rl)
                                || (!norm_rl.is_empty() && sanitize_label(l, "") == norm_rl)
                        })
                })
                .count()
        }
        _ => 0,
    };
    let label_collides_with_other_id = match (raw_id, raw_lbl) {
        (Some(aid), Some(rl)) if !rl.is_empty() => all_accounts.iter().any(|a| {
            a.get("account_id").and_then(Value::as_str) == Some(rl)
                && a.get("account_id").and_then(Value::as_str) != Some(aid)
        }),
        _ => false,
    };
    let safe_label = if exact_supported_provider.is_some()
        && id_unique_in_full_pool
        && same_label_count == 1
        && !label_collides_with_other_id
    {
        raw_lbl
            .filter(|label| {
                !label.is_empty()
                    && label.chars().count() <= MAX_ATTENTION_DISPLAY_FIELD_CHARS
                    && label.trim() == *label
                    && !label.starts_with('-')
                    && sanitize_label(label, "") == *label
                    && redact_secrets(label, &[]) == *label
            })
            .map(String::from)
    } else {
        None
    };
    let clean_provider = redact_secrets(&sanitize_status_text(Some(provider)), &[])
        .trim()
        .to_string();
    let display_label = redact_secrets(row_label, &[]).trim().to_string();
    let raw_reason = extract_effective_reauth_reason(account, true);
    let reason_label = raw_reason
        .as_deref()
        .map(humanize_reauth_reason)
        .filter(|s| !s.is_empty());
    let action_hint = raw_reason
        .as_deref()
        .and_then(|r| reauth_reason_action_hint(r, Some(provider)));
    OwnedReauthSeat {
        provider: if clean_provider.is_empty() {
            "-".to_string()
        } else {
            truncate_display_field(&clean_provider)
        },
        raw_provider: exact_supported_provider.map(String::from),
        supported: exact_supported_provider.is_some(),
        display_label: if display_label.is_empty() {
            MISSING.to_string()
        } else {
            truncate_display_field(&display_label)
        },
        safe_label,
        email: email.map(|value| truncate_display_field(&redact_secrets(&value, &[]))),
        reason_label,
        action_hint,
    }
}

pub(in crate::cli) fn collect_eligible_reauth_seats_from_refused(
    visible_refused: &[&Value],
    all_accounts: &[Value],
) -> Vec<EligibleReauthSeat> {
    let mut eligible = Vec::new();
    for account in visible_refused {
        let email = account_provider_email(account);
        let owned = email.is_some() || is_owned_account(account);
        if !owned {
            continue;
        }
        let provider = account
            .get("provider")
            .and_then(Value::as_str)
            .unwrap_or("-");
        let label = sanitize_status_text(
            account
                .get("label")
                .and_then(Value::as_str)
                .or_else(|| account.get("account_id").and_then(Value::as_str)),
        );
        let seat = evaluate_owned_reauth_seat(account, all_accounts, provider, &label, email);
        if let Some(target) = seat.to_eligible() {
            if !eligible.contains(&target) {
                eligible.push(target);
            }
        }
    }
    eligible
}

pub(super) fn format_owned_reauth_hint(seats: &[OwnedReauthSeat]) -> Option<String> {
    if seats.is_empty() {
        return None;
    }
    let mut providers_in_order: Vec<&str> = Vec::new();
    for seat in seats {
        if !providers_in_order.contains(&seat.provider.as_str()) {
            providers_in_order.push(&seat.provider);
        }
    }
    let seat_display = |seat: &OwnedReauthSeat| {
        if seats.len() == 1 {
            match seat.reason_label.as_deref() {
                Some(reason) => format!("{} — {reason}", seat.display_label),
                None => seat.display_label.clone(),
            }
        } else {
            match (seat.email.as_deref(), seat.reason_label.as_deref()) {
                (Some(email), Some(reason)) => {
                    format!("{} ({email}; {reason})", seat.display_label)
                }
                (Some(email), None) => format!("{} ({email})", seat.display_label),
                (None, Some(reason)) => format!("{} ({reason})", seat.display_label),
                (None, None) => seat.display_label.clone(),
            }
        }
    };
    let shown_seats = &seats[..seats.len().min(MAX_ATTENTION_REAUTH_SEATS)];
    let hidden_reauth = seats.len().saturating_sub(MAX_ATTENTION_REAUTH_SEATS);
    let any_supported = seats.iter().any(|s| s.supported);

    let mut out = if seats.len() == 1 {
        let single_label = seat_display(&seats[0]);
        let single_email_note = seats[0]
            .email
            .as_deref()
            .map(|email| format!("  (sign-in email: {email})"))
            .unwrap_or_default();
        if seats[0].supported {
            if let (Some(prov), Some(label_arg)) = (
                seats[0].raw_provider.as_deref(),
                seats[0].safe_label.as_deref(),
            ) {
                format!(
                    "Re-sign in your seat ({single_label}): pdd accounts add --provider {prov} --label {label_arg} --replace{single_email_note}"
                )
            } else {
                format!(
                    "Re-sign in your seat ({single_label}): select an unambiguous seat in pdd accounts status before replacing{single_email_note}"
                )
            }
        } else {
            format!("Sign-in required for your seat ({single_label}).{single_email_note}")
        }
    } else if any_supported {
        let mut block = String::from("Re-sign in your seats:");
        for seat in shown_seats {
            let desc = seat_display(seat);
            if seat.supported {
                if let (Some(prov), Some(label_arg)) =
                    (seat.raw_provider.as_deref(), seat.safe_label.as_deref())
                {
                    block.push_str(&format!(
                        "\n  {desc}: pdd accounts add --provider {prov} --label {label_arg} --replace"
                    ));
                    continue;
                }
            }
            block.push_str(&format!(
                "\n  {desc}: select an unambiguous seat in pdd accounts status before replacing"
            ));
        }
        if hidden_reauth > 0 {
            block.push_str(&format!(
                "\n  +{hidden_reauth} more — run pdd accounts status for full list"
            ));
        }
        block
    } else {
        let mut labels_list = if providers_in_order.len() == 1 {
            shown_seats
                .iter()
                .map(seat_display)
                .collect::<Vec<_>>()
                .join(", ")
        } else {
            providers_in_order
                .iter()
                .filter_map(|prov| {
                    let names: Vec<String> = shown_seats
                        .iter()
                        .filter(|s| s.provider == *prov)
                        .map(seat_display)
                        .collect();
                    if names.is_empty() {
                        None
                    } else {
                        Some(format!("{prov}: {}", names.join(", ")))
                    }
                })
                .collect::<Vec<_>>()
                .join("; ")
        };
        if hidden_reauth > 0 {
            labels_list.push_str(&format!(" +{hidden_reauth} more"));
        }
        format!("Sign-in required for your seats ({labels_list}).")
    };

    let mut seen_hints: Vec<&str> = Vec::new();
    for seat in seats {
        if let Some(hint) = seat.action_hint.as_deref() {
            if !seen_hints.contains(&hint) {
                seen_hints.push(hint);
                out.push_str("\n  Hint: ");
                out.push_str(hint);
            }
        }
    }
    Some(out)
}

fn is_truthy_env_value(value: &str) -> bool {
    let trimmed = value.trim();
    !trimmed.is_empty()
        && trimmed != "0"
        && !trimmed.eq_ignore_ascii_case("false")
        && !trimmed.eq_ignore_ascii_case("no")
        && !trimmed.eq_ignore_ascii_case("off")
}

pub(in crate::cli) fn is_non_interactive_env(env: &BTreeMap<String, String>) -> bool {
    NON_INTERACTIVE_ENV_VARS
        .iter()
        .any(|key| pdd_infra::subprocess::lookup_env_ci(env, key).is_some_and(is_truthy_env_value))
}

pub(in crate::cli) fn should_prompt_reauth(
    stdin_is_tty: bool,
    stdout_is_tty: bool,
    options: &BTreeMap<String, AccountsOptionValue>,
    env: &BTreeMap<String, String>,
    eligible_seats: &[EligibleReauthSeat],
) -> bool {
    stdin_is_tty
        && stdout_is_tty
        && !opt_flag(options, "--json")
        && !opt_flag(options, "--quiet")
        && !opt_flag(options, "-q")
        && !opt_flag(options, "--verify")
        && !is_non_interactive_env(env)
        && !eligible_seats.is_empty()
}

pub(in crate::cli) fn format_reauth_prompt(
    eligible_seats: &[EligibleReauthSeat],
) -> Option<String> {
    match eligible_seats.len() {
        0 => None,
        1 => Some(format!(
            "Re-sign in {} now? [y/N] ",
            eligible_seats[0].label
        )),
        n => {
            let shown: Vec<&str> = eligible_seats
                .iter()
                .take(MAX_ATTENTION_REAUTH_SEATS)
                .map(|s| s.label.as_str())
                .collect();
            let rest = n.saturating_sub(MAX_ATTENTION_REAUTH_SEATS);
            let labels = if rest > 0 {
                format!("{} +{rest} more", shown.join(", "))
            } else {
                shown.join(", ")
            };
            Some(format!("Re-sign in {n} seats now ({labels})? [y/N] "))
        }
    }
}

pub(in crate::cli) fn is_yes_answer(answer: Option<&str>) -> bool {
    answer.is_some_and(|raw| matches!(raw.trim().to_ascii_lowercase().as_str(), "y" | "yes"))
}

pub(in crate::cli) fn run_interactive_reauth_flow<WOut, WErr, R, F>(
    overview_text: &str,
    eligible_seats: &[EligibleReauthSeat],
    stdout: &mut WOut,
    stderr: &mut WErr,
    read_answer: R,
    mut run_seat: F,
) -> i32
where
    WOut: Write,
    WErr: Write,
    R: FnOnce(&mut WOut, &str) -> Option<String>,
    F: FnMut(&EligibleReauthSeat) -> Result<EnrollRunOutcome, CloudAccountsError>,
{
    let Some(prompt) = format_reauth_prompt(eligible_seats) else {
        let trimmed = overview_text.trim_end_matches('\n');
        if !trimmed.is_empty() {
            let _ = writeln!(stdout, "{trimmed}");
            let _ = stdout.flush();
        }
        return 0;
    };

    let trimmed = overview_text.trim_end_matches('\n');
    if !trimmed.is_empty() {
        let _ = writeln!(stdout, "{trimmed}\n");
    }
    let answer = read_answer(stdout, &prompt);
    if !is_yes_answer(answer.as_deref()) {
        if answer.is_none() {
            let _ = writeln!(stdout);
            let _ = stdout.flush();
        }
        return 0;
    }

    let total = eligible_seats.len();
    let mut first_failure: Option<i32> = None;
    for (idx, seat) in eligible_seats.iter().enumerate() {
        if total > 1 {
            let _ = writeln!(
                stdout,
                "\n[{}/{}] Re-signing in {} ({})...",
                idx + 1,
                total,
                seat.label,
                seat.provider
            );
            let _ = stdout.flush();
        }
        match run_seat(seat) {
            Ok(outcome) => {
                let safe_msg = redact_secrets(outcome.message.trim_end_matches('\n'), &[]);
                if outcome.aborted {
                    if !safe_msg.is_empty() {
                        let _ = writeln!(stderr, "{safe_msg}");
                        let _ = stderr.flush();
                    }
                    return if outcome.exit_code != 0 {
                        outcome.exit_code
                    } else {
                        130
                    };
                } else if outcome.exit_code == 0 {
                    if !safe_msg.is_empty() {
                        let _ = writeln!(stdout, "{safe_msg}");
                        let _ = stdout.flush();
                    }
                } else {
                    if !safe_msg.is_empty() {
                        let _ = writeln!(stderr, "{safe_msg}");
                        let _ = stderr.flush();
                    }
                    first_failure.get_or_insert(outcome.exit_code);
                }
            }
            Err(err) => {
                let safe_msg = err.redacted_message();
                if !safe_msg.is_empty() {
                    let _ = writeln!(stderr, "{safe_msg}");
                    let _ = stderr.flush();
                }
                let code = err.exit_code();
                if err.status() == 401 || err.is_transport_diagnosis() {
                    return first_failure.unwrap_or(code);
                }
                first_failure.get_or_insert(code);
            }
        }
    }
    first_failure.unwrap_or(0)
}

fn read_tty_answer<W: Write>(stdout: &mut W, prompt: &str) -> Option<String> {
    let _ = write!(stdout, "{prompt}");
    let _ = stdout.flush();
    let mut line = String::new();
    // Acquire and release the stdin lock within this helper so child login flows
    // or subsequent prompts can safely access stdin without deadlocking.
    match io::stdin().lock().read_line(&mut line) {
        Ok(0) | Err(_) => None,
        Ok(_) => Some(line.trim_end_matches(['\r', '\n']).to_string()),
    }
}

pub(in crate::cli) fn maybe_run_interactive_reauth(
    rendered_text: String,
    eligible_seats: &[EligibleReauthSeat],
    input: &AccountsCliInput<'_>,
) -> AccountsCliResult {
    if !should_prompt_reauth(
        input.stdin_is_tty,
        input.stdout_is_tty,
        input.options,
        input.env,
        eligible_seats,
    ) {
        return AccountsCliResult::new(0, rendered_text);
    }

    let run_seat = |seat: &EligibleReauthSeat| {
        enroll_or_import_account_detailed(&EnrollCommandInput {
            mode: "add",
            provider: Some(seat.provider.as_str()),
            label: Some(seat.label.as_str()),
            replace: true,
            from_option: None,
            loop_mode: false,
            device_auth: false,
            no_interpreter: false,
            with_targets: None,
            cwd: input.cwd,
            env: input.env,
            stdin_is_tty: input.stdin_is_tty,
            stdout_is_tty: input.stdout_is_tty,
            piped_stdin: "",
        })
    };

    if let Some(injected) = input.stdin_text {
        let mut out_buf = Vec::new();
        let mut err_buf = Vec::new();
        let code = run_interactive_reauth_flow(
            &rendered_text,
            eligible_seats,
            &mut out_buf,
            &mut err_buf,
            |stdout, prompt| {
                let _ = write!(stdout, "{prompt}");
                let _ = stdout.flush();
                if injected.is_empty() {
                    None
                } else {
                    Some(
                        injected
                            .lines()
                            .next()
                            .unwrap_or("")
                            .trim_end_matches(['\r', '\n'])
                            .to_string(),
                    )
                }
            },
            run_seat,
        );
        let mut combined = String::from_utf8_lossy(&out_buf).into_owned();
        let err_str = String::from_utf8_lossy(&err_buf);
        if !err_str.is_empty() {
            if !combined.is_empty() && !combined.ends_with('\n') {
                combined.push('\n');
            }
            combined.push_str(&err_str);
        }
        return AccountsCliResult::new(code, combined.trim_end_matches('\n'));
    }

    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let code = run_interactive_reauth_flow(
        &rendered_text,
        eligible_seats,
        &mut stdout,
        &mut stderr,
        read_tty_answer,
        run_seat,
    );
    AccountsCliResult::new(code, String::new())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn should_prompt_respects_tty_flags_env_and_eligibility() {
        let seats = vec![EligibleReauthSeat {
            provider: "codex".to_string(),
            label: "maya-work".to_string(),
        }];
        let empty_opts = BTreeMap::new();
        let empty_env = BTreeMap::new();

        assert!(should_prompt_reauth(
            true,
            true,
            &empty_opts,
            &empty_env,
            &seats
        ));
        assert!(!should_prompt_reauth(
            false,
            true,
            &empty_opts,
            &empty_env,
            &seats
        ));
        assert!(!should_prompt_reauth(
            true,
            false,
            &empty_opts,
            &empty_env,
            &seats
        ));
        assert!(!should_prompt_reauth(
            true,
            true,
            &empty_opts,
            &empty_env,
            &[]
        ));

        for flag in ["--json", "--quiet", "-q", "--verify"] {
            let mut opts = BTreeMap::new();
            opts.insert(flag.to_string(), AccountsOptionValue::Flag(true));
            assert!(
                !should_prompt_reauth(true, true, &opts, &empty_env, &seats),
                "{flag} must suppress interactive prompt"
            );
        }

        // `--fresh` alone (without `--verify`) IS allowed to prompt on a TTY.
        let mut fresh_opts = BTreeMap::new();
        fresh_opts.insert("--fresh".to_string(), AccountsOptionValue::Flag(true));
        assert!(should_prompt_reauth(
            true,
            true,
            &fresh_opts,
            &empty_env,
            &seats
        ));

        for key in [
            "CI",
            "CONTINUOUS_INTEGRATION",
            "GITHUB_ACTIONS",
            "PDD_NON_INTERACTIVE",
            "PDD_NONINTERACTIVE",
        ] {
            let mut env = BTreeMap::new();
            env.insert(key.to_string(), "true".to_string());
            assert!(
                !should_prompt_reauth(true, true, &empty_opts, &env, &seats),
                "{key}=true must suppress interactive prompt"
            );
            let mut falsy_env = BTreeMap::new();
            falsy_env.insert(key.to_string(), "false".to_string());
            assert!(
                should_prompt_reauth(true, true, &empty_opts, &falsy_env, &seats),
                "{key}=false must allow interactive prompt"
            );
        }
    }

    #[test]
    fn format_reauth_prompt_handles_one_two_and_more_than_five_seats() {
        assert_eq!(format_reauth_prompt(&[]), None);
        let one = vec![EligibleReauthSeat {
            provider: "codex".to_string(),
            label: "maya-work".to_string(),
        }];
        assert_eq!(
            format_reauth_prompt(&one).as_deref(),
            Some("Re-sign in maya-work now? [y/N] ")
        );
        let two = vec![
            EligibleReauthSeat {
                provider: "codex".to_string(),
                label: "maya-work".to_string(),
            },
            EligibleReauthSeat {
                provider: "claude".to_string(),
                label: "maya-claude".to_string(),
            },
        ];
        assert_eq!(
            format_reauth_prompt(&two).as_deref(),
            Some("Re-sign in 2 seats now (maya-work, maya-claude)? [y/N] ")
        );
        let seven: Vec<EligibleReauthSeat> = (1..=7)
            .map(|i| EligibleReauthSeat {
                provider: "codex".to_string(),
                label: format!("cx{i}"),
            })
            .collect();
        assert_eq!(
            format_reauth_prompt(&seven).as_deref(),
            Some("Re-sign in 7 seats now (cx1, cx2, cx3, cx4, cx5 +2 more)? [y/N] ")
        );
    }

    #[test]
    fn interactive_flow_decline_enter_eof_never_invokes_enroll() {
        let seats = vec![
            EligibleReauthSeat {
                provider: "codex".to_string(),
                label: "maya-work".to_string(),
            },
            EligibleReauthSeat {
                provider: "codex".to_string(),
                label: "maya-home".to_string(),
            },
        ];
        for reply in [Some("n"), Some("no"), Some(""), Some("maybe"), None] {
            let mut out = Vec::new();
            let mut err = Vec::new();
            let mut called = Vec::new();
            let code = run_interactive_reauth_flow(
                "OVERVIEW TABLE",
                &seats,
                &mut out,
                &mut err,
                |stdout, prompt| {
                    let _ = write!(stdout, "{prompt}");
                    reply.map(String::from)
                },
                |seat| {
                    called.push(seat.label.clone());
                    Ok(EnrollRunOutcome {
                        exit_code: 0,
                        aborted: false,
                        message: "ok".to_string(),
                    })
                },
            );
            assert_eq!(code, 0, "reply={reply:?}");
            assert!(called.is_empty(), "reply={reply:?} must not call enroll");
            let stdout_text = String::from_utf8(out).unwrap();
            assert!(stdout_text.contains("OVERVIEW TABLE"));
            assert!(stdout_text.contains("Re-sign in 2 seats now (maya-work, maya-home)? [y/N] "));
            assert!(err.is_empty());
        }
    }

    #[test]
    fn interactive_flow_accept_walks_seats_in_order_and_handles_abort_and_failure() {
        let seats = vec![
            EligibleReauthSeat {
                provider: "codex".to_string(),
                label: "maya-work".to_string(),
            },
            EligibleReauthSeat {
                provider: "claude".to_string(),
                label: "maya-claude".to_string(),
            },
        ];

        // 1. All succeed on "YES"
        let mut out = Vec::new();
        let mut err = Vec::new();
        let mut calls = Vec::new();
        let code = run_interactive_reauth_flow(
            "OVERVIEW",
            &seats,
            &mut out,
            &mut err,
            |stdout, prompt| {
                let _ = write!(stdout, "{prompt}");
                Some("YES".to_string())
            },
            |seat| {
                calls.push((seat.provider.clone(), seat.label.clone()));
                Ok(EnrollRunOutcome {
                    exit_code: 0,
                    aborted: false,
                    message: format!(
                        "Already enrolled as {} — refreshed credentials.",
                        seat.label
                    ),
                })
            },
        );
        assert_eq!(code, 0);
        assert_eq!(
            calls,
            vec![
                ("codex".to_string(), "maya-work".to_string()),
                ("claude".to_string(), "maya-claude".to_string()),
            ]
        );
        let out_text = String::from_utf8(out).unwrap();
        assert!(out_text.contains("[1/2] Re-signing in maya-work (codex)..."));
        assert!(out_text.contains("[2/2] Re-signing in maya-claude (claude)..."));
        assert!(out_text.contains("Already enrolled as maya-work"));
        assert!(out_text.contains("Already enrolled as maya-claude"));
        assert!(err.is_empty());

        // 2. Abort on first seat stops loop immediately and exits non-zero
        let mut out = Vec::new();
        let mut err = Vec::new();
        let mut abort_calls = Vec::new();
        let code = run_interactive_reauth_flow(
            "OVERVIEW",
            &seats,
            &mut out,
            &mut err,
            |_, _| Some("y".to_string()),
            |seat| {
                abort_calls.push(seat.label.clone());
                Ok(EnrollRunOutcome {
                    exit_code: 130,
                    aborted: true,
                    message: "Sign-in canceled.".to_string(),
                })
            },
        );
        assert_eq!(code, 130);
        assert_eq!(abort_calls, vec!["maya-work".to_string()]);
        assert!(String::from_utf8(err)
            .unwrap()
            .contains("Sign-in canceled."));

        // 3. Non-abort failure on first seat reports error, continues to second seat, returns non-zero
        let mut out = Vec::new();
        let mut err = Vec::new();
        let mut cont_calls = Vec::new();
        let code = run_interactive_reauth_flow(
            "OVERVIEW",
            &seats,
            &mut out,
            &mut err,
            |_, _| Some("y".to_string()),
            |seat| {
                cont_calls.push(seat.label.clone());
                if seat.label == "maya-work" {
                    Ok(EnrollRunOutcome {
                        exit_code: 1,
                        aborted: false,
                        message: "Upload failed for maya-work.".to_string(),
                    })
                } else {
                    Ok(EnrollRunOutcome {
                        exit_code: 0,
                        aborted: false,
                        message: "Already enrolled as maya-claude.".to_string(),
                    })
                }
            },
        );
        assert_eq!(code, 1);
        assert_eq!(
            cont_calls,
            vec!["maya-work".to_string(), "maya-claude".to_string()]
        );
        assert!(String::from_utf8(err)
            .unwrap()
            .contains("Upload failed for maya-work."));
        assert!(String::from_utf8(out)
            .unwrap()
            .contains("Already enrolled as maya-claude."));

        // 4. Fatal auth error (HTTP 401) stops loop immediately without repeating per seat
        let mut out = Vec::new();
        let mut err = Vec::new();
        let mut auth_calls = Vec::new();
        let code = run_interactive_reauth_flow(
            "OVERVIEW",
            &seats,
            &mut out,
            &mut err,
            |_, _| Some("y".to_string()),
            |seat| {
                auth_calls.push(seat.label.clone());
                Err(CloudAccountsError::new("Unauthorized", "http_error").with_status(401))
            },
        );
        assert_ne!(code, 0);
        assert_eq!(auth_calls, vec!["maya-work".to_string()]);
        assert!(String::from_utf8(err).unwrap().contains("Unauthorized"));
    }

    #[test]
    fn collect_eligible_reauth_excludes_borrowed_ambiguous_case_collisions_and_unsafe() {
        let all = vec![
            json!({"account_id": "a1", "label": "maya-work", "provider": "codex", "state": "reauth_required", "is_owner": true}),
            json!({"account_id": "a2", "label": "team-seat", "provider": "codex", "state": "reauth_required", "is_owner": false}),
            json!({"account_id": "a3", "label": "dup-case", "provider": "codex", "state": "reauth_required", "is_owner": true}),
            json!({"account_id": "a4", "label": "DUP-CASE", "provider": "codex", "state": "ready", "is_owner": true}),
            json!({"account_id": "a5", "label": "bad+label", "provider": "codex", "state": "reauth_required", "is_owner": true}),
        ];
        let refused: Vec<&Value> = all
            .iter()
            .filter(|a| a["state"] == "reauth_required")
            .collect();
        let eligible = collect_eligible_reauth_seats_from_refused(&refused, &all);
        assert_eq!(
            eligible,
            vec![EligibleReauthSeat {
                provider: "codex".to_string(),
                label: "maya-work".to_string(),
            }]
        );
    }
}
