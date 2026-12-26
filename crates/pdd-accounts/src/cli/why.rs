// Prompt: prompts/cli/accounts-cli.prompt.md

//! `pdd accounts why` — human-readable and JSON breakdown of why each Cloud
//! account is ranked where it is in automatic rotation.

use super::format::{
    account_display_state, account_provider_email, compute_left_percent,
    extract_effective_reauth_reason, extract_extra_credits_display, extract_reauth_at,
    extract_reauth_reason, extract_reset_credits_mode, humanize_reauth_reason,
    reauth_reason_action_hint, sanitize_status_text, ExtraCreditsIndicator,
};
use super::share::is_owned_account;
use crate::cloud::state::{read_cloud_accounts_state, CloudAccountsState};
use crate::core::types::parse_iso_to_epoch_ms;
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{json, Value};
use std::collections::BTreeMap;

const PROVIDERS: [&str; 3] = ["codex", "claude", "agy"];
const PROVIDER_NAMES: [&str; 3] = ["Codex", "Claude", "Antigravity"];

#[derive(Debug, Clone)]
struct ScoreInfo {
    total: f64,
    components: Vec<(String, f64)>,
    raw: Value,
}

fn extract_rotation_score(account: &Value, advisory: Option<&Value>) -> Option<ScoreInfo> {
    let raw = advisory
        .and_then(|a| a.get("rotation_score"))
        .or_else(|| account.get("rotation_score"))
        .filter(|v| !v.is_null())?;

    if let Some(n) = raw.as_f64().filter(|v| v.is_finite()) {
        return Some(ScoreInfo {
            total: n,
            components: Vec::new(),
            raw: raw.clone(),
        });
    }

    let obj = raw.as_object()?;
    let total = obj
        .get("total")
        .or_else(|| obj.get("score"))
        .and_then(Value::as_f64)
        .filter(|v| v.is_finite())?;

    let mut components = Vec::new();
    let comp_source = obj
        .get("components")
        .and_then(Value::as_object)
        .unwrap_or(obj);
    for (k, v) in comp_source {
        if k == "total" || k == "score" {
            continue;
        }
        if let Some(n) = v.as_f64().filter(|f| f.is_finite()) {
            components.push((k.clone(), n));
        }
    }
    Some(ScoreInfo {
        total,
        components,
        raw: raw.clone(),
    })
}

fn parse_timestamp_value(value: &Value) -> Option<i64> {
    if let Some(s) = value.as_str() {
        return parse_iso_to_epoch_ms(s);
    }
    value
        .as_i64()
        .or_else(|| value.as_u64().and_then(|u| i64::try_from(u).ok()))
}

fn account_timestamp(account: &Value, key: &str) -> Option<i64> {
    account.get(key).and_then(parse_timestamp_value)
}

fn cooling_wake(account: &Value) -> Option<i64> {
    for key in [
        "cooling_until",
        "cooling_until_ms",
        "cooldown_until",
        "cooldown_until_ms",
    ] {
        if let Some(ts) = account_timestamp(account, key) {
            return Some(ts);
        }
    }
    account_timestamp(account, "weekly_reset_at")
        .or_else(|| account_timestamp(account, "five_hour_reset_at"))
}

struct RankedSeat {
    input_index: usize,
    account_id: String,
    label: String,
    provider: String,
    state: String,
    five_left: Option<i64>,
    week_left: Option<i64>,
    week_reset_ms: Option<i64>,
    wake_ms: Option<i64>,
    badge: String,
    score: Option<ScoreInfo>,
    drain_first: bool,
    drain_first_reason: Option<String>,
    safe_to_reset: bool,
    safe_to_reset_reason: Option<String>,
    safe_to_reset_type: Option<String>,
    funding_mode: Option<String>,
    reset_credits_mode: Option<String>,
    reauth_reason: Option<String>,
    reauth_at: Option<String>,
    reasons: Vec<String>,
    locally_pinned: bool,
}

impl RankedSeat {
    fn tier(&self) -> u8 {
        match self.state.as_str() {
            "ready" => 0,
            "cooling"
                if matches!(
                    self.funding_mode.as_deref(),
                    Some("paid_active") | Some("paid_eligible")
                ) =>
            {
                1
            }
            "cooling" => 2,
            "paused" => 4,
            "reauth_required" => 5,
            _ => 3,
        }
    }
}

fn humanize_reason_code(code: &str) -> String {
    match code {
        "expiring_reset_credit" | "expiring_rc" => "drain before expiring RC".to_string(),
        "weekly_exhausted_long_wait" => "weekly exhausted, long wait until free reset".to_string(),
        "expiry_rescue_under_6h" | "expiry_rescue" => "expiring reset credit rescue".to_string(),
        "wait_for_free_weekly_reset" => "free weekly reset soon".to_string(),
        "five_hour_burst_hold" => "5h burst cooldown only".to_string(),
        "weekly_quota_remaining" => "weekly quota remaining".to_string(),
        "fable_opus_reset_scope_mismatch" => {
            "fable/opus reset cannot clear all-model weekly cap".to_string()
        }
        "reset_not_usable_now" => "reset credit not currently usable".to_string(),
        other => sanitize_status_text(Some(other)).replace('_', " "),
    }
}

fn build_ranked_seat(
    index: usize,
    account: &Value,
    saved_state: &CloudAccountsState,
) -> RankedSeat {
    let provider = account
        .get("provider")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or("-")
        .to_string();
    let account_id = account
        .get("account_id")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    let raw_label = account
        .get("label")
        .or_else(|| account.get("account_id"))
        .and_then(Value::as_str);
    let label = {
        let s = sanitize_status_text(raw_label);
        if s.is_empty() {
            "-".to_string()
        } else {
            s
        }
    };
    let active = saved_state.active_for(&provider);
    let state = account_display_state(account, active, Some(saved_state.reauth()));
    let locally_pinned = active.is_some_and(|entry| {
        !account_id.is_empty()
            && entry.get("account_id").and_then(Value::as_str) == Some(account_id.as_str())
            && entry.get("auto_rotate").and_then(Value::as_bool) == Some(false)
            && (state != "cooling"
                || entry.get("pinned_while_cooling").and_then(Value::as_bool) == Some(true))
    });

    let five_left = compute_left_percent(
        account
            .get("five_hour_used_percent")
            .and_then(Value::as_f64),
    );
    let week_left =
        compute_left_percent(account.get("weekly_used_percent").and_then(Value::as_f64));
    let week_reset_ms = account_timestamp(account, "weekly_reset_at");
    let wake_ms = if state == "cooling" {
        cooling_wake(account)
    } else {
        None
    };

    let advisory = account.get("rotation_advisory").filter(|v| v.is_object());
    let drain_first = advisory
        .and_then(|a| a.get("drain_first"))
        .or_else(|| account.get("drain_first"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let drain_first_reason = advisory
        .and_then(|a| a.get("drain_first_reason"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from);
    let safe_to_reset = advisory
        .and_then(|a| a.get("safe_to_reset"))
        .or_else(|| account.get("safe_to_reset"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let safe_to_reset_reason = advisory
        .and_then(|a| a.get("safe_to_reset_reason"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from);
    let safe_to_reset_type = advisory
        .and_then(|a| a.get("safe_to_reset_type"))
        .or_else(|| account.get("safe_to_reset_type"))
        .and_then(Value::as_str)
        .map(|s| sanitize_status_text(Some(s)))
        .filter(|s| !s.is_empty());
    let funding_mode = account
        .get("funding_mode")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from);
    let reset_credits_mode = extract_reset_credits_mode(account).map(String::from);
    let score = extract_rotation_score(account, advisory);

    let extra_credits = if state == "reauth_required" {
        None
    } else {
        extract_extra_credits_display(account)
    };

    let badge = advisory
        .and_then(|a| a.get("badge"))
        .and_then(Value::as_str)
        .map(|s| sanitize_status_text(Some(s)))
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| {
            if state == "reauth_required" {
                "SIGN_IN".to_string()
            } else if state == "paused" {
                "PAUSED".to_string()
            } else if safe_to_reset {
                "RESET_NOW".to_string()
            } else if drain_first {
                "DRAIN_FIRST".to_string()
            } else if matches!(
                extra_credits.as_ref().map(|e| e.indicator),
                Some(ExtraCreditsIndicator::Active)
            ) {
                "EXTRA_CREDITS".to_string()
            } else if state == "cooling" {
                "COOLING".to_string()
            } else {
                "READY".to_string()
            }
        });

    let mut reasons = Vec::new();
    if locally_pinned {
        reasons.push("pinned locally".to_string());
    }
    if drain_first {
        if let Some(ref r) = drain_first_reason {
            reasons.push(format!("drain first ({})", humanize_reason_code(r)));
        } else {
            reasons.push("drain first".to_string());
        }
    }
    if safe_to_reset {
        let type_tag = safe_to_reset_type
            .as_deref()
            .map(|t| format!(" [{t}]"))
            .unwrap_or_default();
        if let Some(ref r) = safe_to_reset_reason {
            reasons.push(format!(
                "safe to reset{type_tag} ({})",
                humanize_reason_code(r)
            ));
        } else {
            reasons.push(format!("safe to reset{type_tag}"));
        }
    }
    match extra_credits.as_ref().map(|ec| ec.indicator) {
        Some(ExtraCreditsIndicator::Active) => reasons.push("extra-credits active".to_string()),
        Some(ExtraCreditsIndicator::Eligible) => reasons.push("extra-credits eligible".to_string()),
        _ if funding_mode.as_deref() == Some("paid_blocked") => {
            reasons.push("extra-credits blocked".to_string());
        }
        _ => {}
    }
    if let Some(ref mode) = reset_credits_mode {
        if matches!(mode.as_str(), "auto" | "expiring_only") {
            reasons.push(format!("reset-credits: {mode}"));
        }
    }
    let owned = account_provider_email(account).is_some() || is_owned_account(account);
    let (reauth_reason, reauth_at) = if state == "reauth_required" {
        (extract_reauth_reason(account), extract_reauth_at(account))
    } else {
        (None, None)
    };
    if state == "cooling" && extra_credits.is_none() && !safe_to_reset {
        reasons.push("cooling".to_string());
    } else if state == "paused" {
        reasons.push("paused".to_string());
    } else if state == "reauth_required" {
        if let Some(raw_reason) = extract_effective_reauth_reason(account, owned) {
            let human = humanize_reauth_reason(&raw_reason);
            if human.is_empty() {
                reasons.push("sign in required".to_string());
            } else {
                reasons.push(format!("sign in required ({human})"));
            }
            if let Some(hint) = reauth_reason_action_hint(&raw_reason, Some(&provider)) {
                reasons.push(hint);
            }
        } else {
            reasons.push("sign in required".to_string());
        }
    } else if reasons.is_empty() && state == "ready" {
        reasons.push("free quota".to_string());
    }

    RankedSeat {
        input_index: index,
        account_id,
        label,
        provider,
        state,
        five_left,
        week_left,
        week_reset_ms,
        wake_ms,
        badge,
        score,
        drain_first,
        drain_first_reason,
        safe_to_reset,
        safe_to_reset_reason,
        safe_to_reset_type,
        funding_mode,
        reset_credits_mode,
        reauth_reason,
        reauth_at,
        reasons,
        locally_pinned,
    }
}

fn sort_group(seats: &mut [RankedSeat]) {
    let any_ready_score = seats.iter().any(|s| s.tier() == 0 && s.score.is_some());
    seats.sort_by(|a, b| {
        a.tier()
            .cmp(&b.tier())
            .then_with(|| {
                if a.tier() == 0 && any_ready_score {
                    let sa = a.score.as_ref().map(|s| s.total);
                    let sb = b.score.as_ref().map(|s| s.total);
                    match (sa, sb) {
                        (Some(x), Some(y)) => {
                            y.partial_cmp(&x).unwrap_or(std::cmp::Ordering::Equal)
                        }
                        (Some(_), None) => std::cmp::Ordering::Less,
                        (None, Some(_)) => std::cmp::Ordering::Greater,
                        (None, None) => std::cmp::Ordering::Equal,
                    }
                } else {
                    std::cmp::Ordering::Equal
                }
            })
            .then_with(|| {
                if a.tier() == 0 {
                    b.drain_first
                        .cmp(&a.drain_first)
                        .then_with(|| {
                            (a.week_reset_ms.is_none(), a.week_reset_ms)
                                .cmp(&(b.week_reset_ms.is_none(), b.week_reset_ms))
                        })
                        .then_with(|| {
                            (a.week_left.is_none(), std::cmp::Reverse(a.week_left))
                                .cmp(&(b.week_left.is_none(), std::cmp::Reverse(b.week_left)))
                        })
                } else if a.tier() == 1 || a.tier() == 2 {
                    (a.wake_ms.is_none(), a.wake_ms).cmp(&(b.wake_ms.is_none(), b.wake_ms))
                } else {
                    std::cmp::Ordering::Equal
                }
            })
            .then_with(|| a.input_index.cmp(&b.input_index))
    });
}

fn format_pct_short(val: Option<i64>) -> String {
    match val {
        Some(n) => format!("{n:>3}%"),
        None => "  — ".to_string(),
    }
}

pub fn render_accounts_why(
    accounts: &[Value],
    provider_filter: Option<&str>,
    json_mode: bool,
    env: &BTreeMap<String, String>,
) -> String {
    let saved_state = read_cloud_accounts_state(env);
    let filtered: Vec<&Value> = accounts
        .iter()
        .filter(|a| a.get("revoked").and_then(Value::as_bool) != Some(true))
        .filter(|a| {
            provider_filter.is_none_or(|pf| {
                a.get("provider")
                    .and_then(Value::as_str)
                    .is_some_and(|p| p.eq_ignore_ascii_case(pf))
            })
        })
        .collect();

    let mut groups: BTreeMap<(usize, String), Vec<RankedSeat>> = BTreeMap::new();
    for (idx, account) in filtered.iter().enumerate() {
        let seat = build_ranked_seat(idx, account, &saved_state);
        let prov_rank = PROVIDERS
            .iter()
            .position(|known| *known == seat.provider.as_str())
            .unwrap_or(PROVIDERS.len());
        groups
            .entry((prov_rank, seat.provider.clone()))
            .or_default()
            .push(seat);
    }

    for seats in groups.values_mut() {
        sort_group(seats);
    }

    if json_mode {
        let mut json_accounts = Vec::new();
        for seats in groups.values() {
            for (rank_idx, seat) in seats.iter().enumerate() {
                json_accounts.push(json!({
                    "rank": rank_idx + 1,
                    "account_id": seat.account_id,
                    "label": seat.label,
                    "provider": seat.provider,
                    "state": seat.state,
                    "five_hour_left_percent": seat.five_left,
                    "weekly_left_percent": seat.week_left,
                    "badge": seat.badge,
                    "rotation_score": seat.score.as_ref().map(|s| s.raw.clone()).unwrap_or(Value::Null),
                    "drain_first": seat.drain_first,
                    "drain_first_reason": seat.drain_first_reason,
                    "safe_to_reset": seat.safe_to_reset,
                    "safe_to_reset_reason": seat.safe_to_reset_reason,
                    "safe_to_reset_type": seat.safe_to_reset_type,
                    "funding_mode": seat.funding_mode,
                    "reset_credits_mode": seat.reset_credits_mode,
                    "reauth_reason": seat.reauth_reason,
                    "reauth_at": seat.reauth_at,
                    "locally_pinned": seat.locally_pinned,
                    "reasons": seat.reasons,
                }));
            }
        }
        let payload = json!({
            "provider": provider_filter,
            "accounts": json_accounts,
        });
        return serde_json::to_string_pretty(&redact_json_value(&payload, &[]))
            .unwrap_or_else(|_| "{}".to_string());
    }

    if groups.is_empty() {
        let msg = match provider_filter {
            Some(pf) => format!("No PDD Cloud {pf} accounts enrolled."),
            None => "No PDD Cloud accounts enrolled. Run pdd accounts add or pdd accounts import."
                .to_string(),
        };
        return redact_secrets(&msg, &[]);
    }

    let mut sections: Vec<String> = Vec::new();
    for ((prov_rank, provider), seats) in groups {
        let title = PROVIDER_NAMES
            .get(prov_rank)
            .copied()
            .unwrap_or(provider.as_str());
        let label_w = seats
            .iter()
            .map(|s| s.label.chars().count())
            .max()
            .unwrap_or(0);
        let badge_w = seats
            .iter()
            .map(|s| s.badge.chars().count() + 2)
            .max()
            .unwrap_or(0);
        let any_score = seats.iter().any(|s| s.score.is_some());

        let mut lines = vec![format!("{title} rotation order:")];
        for (rank_idx, seat) in seats.iter().enumerate() {
            let badge_tag = format!("[{}]", seat.badge);
            let score_part = if any_score {
                match &seat.score {
                    Some(sc) => format!("  score {:>5.2}", sc.total),
                    None => "             ".to_string(),
                }
            } else {
                String::new()
            };
            let detail = seat.reasons.join(" · ");
            lines.push(format!(
                "  #{:<2} {:<label_w$}  {:<badge_w$}  5h {}  week {}{}  {}",
                rank_idx + 1,
                seat.label,
                badge_tag,
                format_pct_short(seat.five_left),
                format_pct_short(seat.week_left),
                score_part,
                detail,
            ));
            if let Some(ref sc) = seat.score {
                if !sc.components.is_empty() {
                    let parts: Vec<String> = sc
                        .components
                        .iter()
                        .map(|(k, v)| format!("{}={:.2}", sanitize_status_text(Some(k)), v))
                        .collect();
                    lines.push(format!("      terms: {}", parts.join(", ")));
                }
            }
        }
        sections.push(lines.join(
            "
",
        ));
    }

    redact_secrets(
        &sections.join(
            "

",
        ),
        &[],
    )
}
