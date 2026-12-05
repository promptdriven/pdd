// Prompt: prompts/cli/accounts-cli.prompt.md

//! Quota/table formatting, account display state, JWT decoding, and label helpers
//! matching `src/accounts/cli-format.mjs`.

use super::reset_advisory::extract_account_reset_credits;
use super::share::is_owned_account;
use crate::cloud::classify::{is_local_reauth_unresolved, is_reauth_required_account};
use crate::core::types::{base64url_decode, iso_from_epoch_ms, parse_iso_to_epoch_ms};
use crate::wrappers::seat_visibility::sanitize_inline_text;
use chrono::{DateTime, Local};
use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

pub fn format_short_reset(iso: Option<&str>) -> String {
    static SEC_RE: OnceLock<Regex> = OnceLock::new();
    let Some(raw) = iso.map(str::trim).filter(|s| !s.is_empty()) else {
        return String::new();
    };
    let Some(ms) = parse_iso_to_epoch_ms(raw) else {
        return raw.chars().take(19).collect();
    };
    let formatted = iso_from_epoch_ms(ms);
    let re = SEC_RE.get_or_init(|| Regex::new(r":\d{2}(?:\.\d+)?Z$").expect("re"));
    re.replace(&formatted, "Z").into_owned()
}

pub fn compute_left_percent(used_pct: Option<f64>) -> Option<i64> {
    let v = used_pct.filter(|x| x.is_finite())?;
    Some((100.0 - v).round().clamp(0.0, 100.0) as i64)
}

pub fn format_window(pct: Option<f64>, reset_at: Option<&str>) -> String {
    let Some(left) = compute_left_percent(pct) else {
        return "-".to_string();
    };
    let reset = format_short_reset(reset_at);
    if reset.is_empty() {
        format!("{left}% left")
    } else {
        format!("{left}% left ({reset})")
    }
}

pub fn format_account_quota_summary(acc: &Value) -> String {
    let five_h = format_window(
        acc.get("five_hour_used_percent").and_then(Value::as_f64),
        acc.get("five_hour_reset_at").and_then(Value::as_str),
    );
    let seven_d = format_window(
        acc.get("weekly_used_percent").and_then(Value::as_f64),
        acc.get("weekly_reset_at").and_then(Value::as_str),
    );
    if five_h == "-" && seven_d == "-" {
        String::new()
    } else {
        format!(" (5h: {five_h}, 7d: {seven_d})")
    }
}

pub fn with_left_percent_fields(entry: &Value) -> Value {
    let Some(obj) = entry.as_object() else {
        return entry.clone();
    };
    let mut out = obj.clone();
    let five = compute_left_percent(obj.get("five_hour_used_percent").and_then(Value::as_f64));
    let weekly = compute_left_percent(obj.get("weekly_used_percent").and_then(Value::as_f64));
    out.insert(
        "five_hour_left_percent".to_string(),
        five.map(Value::from).unwrap_or(Value::Null),
    );
    out.insert(
        "weekly_left_percent".to_string(),
        weekly.map(Value::from).unwrap_or(Value::Null),
    );
    Value::Object(out)
}

pub fn with_left_percent_active_map(active_map: &Map<String, Value>) -> Map<String, Value> {
    let mut out = Map::new();
    for (prov, entry) in active_map {
        out.insert(prov.clone(), with_left_percent_fields(entry));
    }
    out
}

pub fn has_unresolved_local_reauth(
    acc: &Value,
    active_entry: Option<&Map<String, Value>>,
    local_reauth: Option<&Map<String, Value>>,
) -> bool {
    let Some(acc_id) = acc
        .get("account_id")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    else {
        return false;
    };
    let refreshed_iso = acc
        .get("last_refresh_at")
        .or_else(|| acc.get("refreshed_at"))
        .and_then(Value::as_str);
    if is_local_reauth_unresolved(Some(acc_id), refreshed_iso, local_reauth) {
        return true;
    }
    if local_reauth.is_some_and(|m| m.get(acc_id).is_some_and(Value::is_object)) {
        return false;
    }
    if let Some(active) = active_entry {
        if active.get("account_id").and_then(Value::as_str) == Some(acc_id)
            && active.get("state").and_then(Value::as_str) == Some("reauth_required")
        {
            let refreshed_ms = refreshed_iso.and_then(parse_iso_to_epoch_ms);
            let leased_ms = active
                .get("leased_at")
                .and_then(Value::as_str)
                .and_then(parse_iso_to_epoch_ms);
            return !matches!((refreshed_ms, leased_ms), (Some(r), Some(l)) if r > l);
        }
    }
    false
}

pub fn account_display_state(
    acc: &Value,
    active_entry: Option<&Map<String, Value>>,
    local_reauth: Option<&Map<String, Value>>,
) -> String {
    if is_reauth_required_account(acc) {
        return "reauth_required".to_string();
    }
    let raw_state = acc
        .get("state")
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if !raw_state.is_empty() && raw_state != "ready" {
        return raw_state.to_string();
    }
    if has_unresolved_local_reauth(acc, active_entry, local_reauth) {
        return "reauth_required".to_string();
    }
    if raw_state.is_empty() {
        "ready".to_string()
    } else {
        raw_state.to_string()
    }
}

const MISSING: &str = "—";
const PROVIDERS: [&str; 3] = ["codex", "claude", "agy"];
const PROVIDER_NAMES: [&str; 3] = ["Codex", "Claude", "Antigravity"];
const STATES: [&str; 5] = ["ready", "cooling", "draining", "paused", "reauth_required"];
const STATUS_COLORS: [u8; 5] = [32, 33, 33, 36, 31];

fn account_text<'a>(account: &'a Value, key: &str) -> Option<&'a str> {
    account.get(key).and_then(Value::as_str)
}

fn account_timestamp(account: &Value, key: &str) -> Option<i64> {
    account_text(account, key).and_then(parse_iso_to_epoch_ms)
}

fn quota_left(used: Option<f64>, reset: Option<i64>, observed: bool) -> Option<i64> {
    compute_left_percent(used).filter(|left| *left != 100 || reset.is_some() || observed)
}

fn cooling_return(account: &Value, five: Option<i64>, week: Option<i64>) -> Option<i64> {
    if let Some(blocked_until) = account_timestamp(account, "cooling_until") {
        return Some(blocked_until);
    }
    let exhausted = |key| {
        account
            .get(key)
            .and_then(Value::as_f64)
            .is_some_and(|pct| pct >= 100.0)
    };
    match (
        exhausted("five_hour_used_percent"),
        exhausted("weekly_used_percent"),
    ) {
        (true, true) => Some(five?.max(week?)),
        (true, false) => five,
        (false, true) => week,
        (false, false) => week.or(five),
    }
}

struct TableAccount<'a> {
    source: &'a Value,
    active: Option<&'a Value>,
    label: String,
    state: &'a str,
    five: Option<i64>,
    week: Option<i64>,
    as_of: Option<i64>,
    wake: Option<i64>,
}

impl TableAccount<'_> {
    fn sort_key(&self) -> (bool, usize, i64) {
        let rank = STATES
            .iter()
            .position(|state| *state == self.state)
            .unwrap_or(2);
        let within = match self.state {
            "ready" => -self.week.unwrap_or(-1),
            "cooling" => self.wake.unwrap_or(i64::MAX),
            _ => 0,
        };
        (self.active.is_none(), rank, within)
    }
}

#[derive(Default)]
struct Cell {
    word: String,
    color: Option<u8>,
    suffix: String,
}

impl Cell {
    fn text(word: impl Into<String>) -> Self {
        Self {
            word: word.into(),
            ..Self::default()
        }
    }

    fn percent(value: Option<i64>) -> Self {
        match value {
            Some(value) => Self {
                word: format!("{value}%"),
                color: Some(if value >= 50 {
                    32
                } else if value >= 20 {
                    33
                } else {
                    31
                }),
                ..Self::default()
            },
            None => Self::text(MISSING),
        }
    }

    fn width(&self) -> usize {
        self.word.chars().count() + self.suffix.chars().count()
    }
}

fn format_row(cells: &[Cell], widths: &[usize], color: bool) -> String {
    let row = |use_color| {
        cells
            .iter()
            .zip(widths)
            .enumerate()
            .map(|(index, (cell, width))| {
                let padding = " ".repeat(width - cell.width());
                let word = match cell.color.filter(|_| use_color) {
                    Some(code) => format!("\x1b[{code}m{}\x1b[0m", cell.word),
                    None => cell.word.clone(),
                };
                if matches!(index, 2 | 3 | 6) {
                    format!("{padding}{word}{}", cell.suffix)
                } else {
                    format!("{word}{}{padding}", cell.suffix)
                }
            })
            .collect::<Vec<_>>()
            .join("  ")
            .trim_end()
            .to_string()
    };
    let plain = row(false);
    let safe = redact_secrets(&plain, &[]);
    if color && safe == plain {
        row(true)
    } else {
        safe
    }
}

pub fn render_accounts_table(
    accounts: &[Value],
    pending_invites: &[Value],
    active_by_provider: &Map<String, Value>,
    now_ms: i64,
    wide: bool,
    color: bool,
) -> String {
    let mut lines = Vec::new();
    if accounts.is_empty() {
        lines.push(
            "No Cloud accounts enrolled. Run pdd accounts add or pdd accounts import.".to_string(),
        );
    } else {
        let date = |ms: Option<i64>| match ms.and_then(DateTime::from_timestamp_millis) {
            Some(dt) if wide => iso_from_epoch_ms(dt.timestamp_millis()),
            Some(dt) => dt
                .with_timezone(&Local)
                .format("%a %m/%d %H:%M")
                .to_string(),
            None => MISSING.to_string(),
        };
        let mut groups: BTreeMap<(usize, &str), Vec<TableAccount<'_>>> = BTreeMap::new();
        for account in accounts {
            let provider = account_text(account, "provider").unwrap_or("-");
            let provider_rank = PROVIDERS
                .iter()
                .position(|name| *name == provider)
                .unwrap_or(PROVIDERS.len());
            let active = active_by_provider.get(provider).filter(|entry| {
                let id = account_text(account, "account_id").filter(|id| !id.is_empty());
                id.is_some() && account_text(entry, "account_id") == id
            });
            let state = account_text(account, "state").unwrap_or("ready");
            let five = account_timestamp(account, "five_hour_reset_at");
            let week = account_timestamp(account, "weekly_reset_at");
            let as_of = account_timestamp(account, "quota_as_of");
            let observed = as_of
                .or_else(|| account_timestamp(account, "last_refresh_at"))
                .or_else(|| account_timestamp(account, "refreshed_at"))
                .is_some();
            let label = sanitize_status_text(
                account_text(account, "label").or_else(|| account_text(account, "account_id")),
            );
            groups
                .entry((provider_rank, provider))
                .or_default()
                .push(TableAccount {
                    source: account,
                    active,
                    label: if label.is_empty() {
                        MISSING.to_string()
                    } else {
                        label
                    },
                    state,
                    five: quota_left(
                        account
                            .get("five_hour_used_percent")
                            .and_then(Value::as_f64),
                        five,
                        observed,
                    ),
                    week: quota_left(
                        account.get("weekly_used_percent").and_then(Value::as_f64),
                        week,
                        observed,
                    ),
                    as_of,
                    wake: if state == "cooling" {
                        cooling_return(account, five, week)
                    } else {
                        None
                    },
                });
        }
        let mut notes = Vec::new();
        let mut summaries = Vec::new();
        let mut sections = Vec::new();
        for ((provider_rank, provider), mut group) in groups {
            let title = PROVIDER_NAMES.get(provider_rank).map_or_else(
                || sanitize_status_text(Some(provider)),
                |name| name.to_string(),
            );
            group.sort_by_key(TableAccount::sort_key);
            let mut rows = Vec::new();
            let mut counts = BTreeMap::<&str, usize>::new();
            let mut status_order = STATES.to_vec();
            for row in &group {
                let account = row.source;
                let owned = is_owned_account(account);
                let owner = if owned {
                    "you".to_string()
                } else {
                    let owner = sanitize_status_text(account_text(account, "owner_login"));
                    if owner.is_empty() {
                        MISSING.to_string()
                    } else {
                        owner
                    }
                };
                let sign_in = row.state == "reauth_required";
                let status = if sign_in {
                    "sign in".to_string()
                } else {
                    sanitize_status_text(Some(row.state))
                };
                let credits = extract_account_reset_credits(account, now_ms);
                let has_credits = provider == "codex" || credits.known();
                let current = |value| (!sign_in).then_some(value).flatten();
                let count = if has_credits {
                    credits
                        .available_count()
                        .filter(|_| !sign_in)
                        .map_or_else(|| MISSING.to_string(), |count| count.to_string())
                } else {
                    String::new()
                };
                let mut cells = vec![
                    Cell::text(format!(
                        "{} {}",
                        if row.active.is_some() { '*' } else { ' ' },
                        row.label
                    )),
                    Cell::text(&owner),
                    Cell::percent(row.five.filter(|_| !sign_in)),
                    Cell::percent(row.week.filter(|_| !sign_in)),
                    Cell::text(date(current(account_timestamp(account, "weekly_reset_at")))),
                    Cell {
                        word: status,
                        color: STATES
                            .iter()
                            .position(|state| *state == row.state)
                            .map(|i| STATUS_COLORS[i]),
                        ..Cell::default()
                    },
                    Cell::text(count),
                    Cell::text(if has_credits {
                        date(current(
                            credits
                                .earliest_expires_at()
                                .and_then(parse_iso_to_epoch_ms),
                        ))
                    } else {
                        String::new()
                    }),
                ];
                if sign_in {
                    let label = account_text(account, "label").filter(|label| {
                        !label.is_empty()
                            && sanitize_label(label, "") == *label
                            && redact_secrets(label, &[]) == *label
                    });
                    let instruction = match (provider_rank < PROVIDERS.len(), label) {
                        (true, Some(label)) => {
                            let native = if provider == "agy" {
                                "With native pdd, "
                            } else {
                                ""
                            };
                            format!("{native}pdd accounts add --provider {provider} --label {label} --replace")
                        }
                        (true, None) => {
                            "Check the enrolled label before replacing this account.".to_string()
                        }
                        (false, _) => {
                            "No enrollment command is available for this account.".to_string()
                        }
                    };
                    let prefix = if owned {
                        String::new()
                    } else {
                        format!("Owner {owner}: ")
                    };
                    notes.push(format!("({}) {prefix}{instruction}", notes.len() + 1));
                    cells[5].suffix = format!(" ({})", notes.len());
                }
                if wide {
                    let active = row.active;
                    let refreshed = account_text(account, "last_refresh_at")
                        .or_else(|| account_text(account, "refreshed_at"))
                        .or_else(|| {
                            active.and_then(|active| account_text(active, "last_refresh_at"))
                        });
                    let expiry = account_text(account, "access_token_expires_at").or_else(|| {
                        active.and_then(|active| {
                            account_text(active, "access_token_expires_at")
                                .or_else(|| account_text(active, "expires_at"))
                        })
                    });
                    let expiry = current(expiry.and_then(parse_iso_to_epoch_ms));
                    cells.extend([
                        Cell::text(date(current(account_timestamp(
                            account,
                            "five_hour_reset_at",
                        )))),
                        Cell::text(date(current(refreshed.and_then(parse_iso_to_epoch_ms)))),
                        Cell::text(if expiry.is_some_and(|ms| ms <= now_ms) {
                            format!("expired {}", date(expiry))
                        } else {
                            date(expiry)
                        }),
                        Cell::text(date(current(row.as_of))),
                    ]);
                }
                rows.push(cells);
                *counts.entry(row.state).or_default() += 1;
                if !status_order.contains(&row.state) {
                    status_order.push(row.state);
                }
            }
            let summary = status_order
                .into_iter()
                .filter_map(|state| {
                    let count = counts.get(state)?;
                    let status = match (state, *count) {
                        ("reauth_required", 1) => "needs sign-in".to_string(),
                        ("reauth_required", _) => "need sign-in".to_string(),
                        _ => sanitize_status_text(Some(state)),
                    };
                    Some(format!("{count} {status}"))
                })
                .collect::<Vec<_>>()
                .join(", ");
            let first_back = group
                .iter()
                .filter_map(|row| Some((row.wake?, &row.label)))
                .min_by_key(|(wake, _)| *wake)
                .map(|(wake, label)| format!(" First one back: {label}, {}.", date(Some(wake))))
                .unwrap_or_default();
            summaries.push(format!("{title}: {summary}.{first_back}"));
            sections.push((title.to_uppercase(), rows));
        }
        let show_credits = sections
            .iter()
            .any(|(_, rows)| rows.iter().any(|row| !row[6].word.is_empty()));
        let mut header = vec![
            sections[0].0.as_str(),
            "",
            "5H",
            "WEEK",
            "WEEK RESETS",
            "STATUS",
            if show_credits { "RC" } else { "" },
            if show_credits { "RC EXPIRES" } else { "" },
        ];
        if wide {
            header.extend(["5H RESETS", "TOKEN REFRESH", "TOKEN EXPIRES", "QUOTA AS OF"]);
        }
        let header = header.into_iter().map(Cell::text).collect::<Vec<_>>();
        let mut widths = header.iter().map(Cell::width).collect::<Vec<_>>();
        for (_, rows) in &sections {
            for row in rows {
                for (width, cell) in widths.iter_mut().zip(row) {
                    *width = (*width).max(cell.width());
                }
            }
        }
        for (index, (title, rows)) in sections.into_iter().enumerate() {
            if index == 0 {
                lines.push(format_row(&header, &widths, false));
            } else {
                lines.extend([String::new(), redact_secrets(&title, &[])]);
            }
            lines.extend(rows.iter().map(|row| format_row(row, &widths, color)));
        }
        let time_note = if wide {
            "times are UTC"
        } else {
            "times are your time zone"
        };
        lines.extend([
            String::new(),
            format!("* = used by default   % = quota left   RC = reset credits left   {time_note}"),
        ]);
        lines.extend(
            notes
                .into_iter()
                .chain(summaries)
                .map(|line| redact_secrets(&line, &[])),
        );
    }

    let listed_ids: BTreeSet<&str> = accounts
        .iter()
        .filter_map(|a| a.get("account_id").and_then(Value::as_str))
        .collect();
    let visible_invites: Vec<&Value> = pending_invites
        .iter()
        .filter(|inv| {
            inv.get("account_id")
                .and_then(Value::as_str)
                .is_none_or(|id| !listed_ids.contains(id))
        })
        .collect();
    if !visible_invites.is_empty() {
        lines.push(String::new());
        lines.push("Pending share invites:".to_string());
        for inv in visible_invites {
            let inv_id = inv.get("invite_id").and_then(Value::as_str).unwrap_or("-");
            let lbl = inv.get("label").and_then(Value::as_str).unwrap_or("-");
            let prov = inv.get("provider").and_then(Value::as_str).unwrap_or("-");
            let owner = inv
                .get("owner_login")
                .and_then(Value::as_str)
                .unwrap_or("unknown");
            lines.push(redact_secrets(
                &format!(
                "  {inv_id}  {lbl}  {prov}  from {owner}  (accept: pdd accounts accept {inv_id})"
            ),
                &[],
            ));
        }
    }
    lines.join("\n")
}

pub fn sanitize_status_text(value: Option<&str>) -> String {
    sanitize_inline_text(value)
}

pub fn format_utc_timestamp(iso: Option<&str>) -> String {
    static SEC_RE: OnceLock<Regex> = OnceLock::new();
    let Some(raw) = iso.map(str::trim).filter(|s| !s.is_empty()) else {
        return String::new();
    };
    let Some(ms) = parse_iso_to_epoch_ms(raw) else {
        let clean = sanitize_status_text(Some(raw));
        let truncated: String = clean.chars().take(19).collect();
        return truncated.trim_end().to_string();
    };
    let formatted = iso_from_epoch_ms(ms).replacen('T', " ", 1);
    let re = SEC_RE.get_or_init(|| Regex::new(r":\d{2}(?:\.\d+)?Z$").expect("re"));
    re.replace(&formatted, " UTC").into_owned()
}

pub fn format_human_duration(ms: i64) -> String {
    if ms <= 0 || ms < 60_000 {
        return "<1m".to_string();
    }
    let total_minutes = ((ms as f64) / 60_000.0).round() as i64;
    if total_minutes < 60 {
        return format!("{total_minutes}m");
    }
    if total_minutes < 24 * 60 {
        let hours = total_minutes / 60;
        let mins = total_minutes % 60;
        return if mins > 0 {
            format!("{hours}h {mins}m")
        } else {
            format!("{hours}h")
        };
    }
    let total_hours = ((ms as f64) / 3_600_000.0).round() as i64;
    let days = total_hours / 24;
    let hours = total_hours % 24;
    if hours > 0 {
        format!("{days}d {hours}h")
    } else {
        format!("{days}d")
    }
}

fn format_status_window(pct: Option<f64>, reset_at: Option<&str>) -> Option<String> {
    let left = compute_left_percent(pct)?;
    let reset = format_utc_timestamp(reset_at);
    if reset.is_empty() {
        Some(format!("{left}% left"))
    } else {
        Some(format!("{left}% left (resets {reset})"))
    }
}

pub fn format_status_quota(
    five_hour_used: Option<f64>,
    five_hour_reset_at: Option<&str>,
    weekly_used: Option<f64>,
    weekly_reset_at: Option<&str>,
) -> String {
    let five_h = format_status_window(five_hour_used, five_hour_reset_at);
    let seven_d = format_status_window(weekly_used, weekly_reset_at);
    if five_h.is_none() && seven_d.is_none() {
        return "-".to_string();
    }
    format!(
        "5h {} | 7d {}",
        five_h.as_deref().unwrap_or("-"),
        seven_d.as_deref().unwrap_or("-"),
    )
}

pub fn format_seat_access(source: &Value) -> String {
    let Some(obj) = source.as_object() else {
        return String::new();
    };
    let owner_login = sanitize_status_text(obj.get("owner_login").and_then(Value::as_str));
    let kind = if let Some(is_owner) = obj.get("is_owner").and_then(Value::as_bool) {
        if is_owner {
            "owner"
        } else {
            "shared"
        }
    } else if let Some(shared) = obj.get("shared").and_then(Value::as_bool) {
        if shared {
            "shared"
        } else {
            "owner"
        }
    } else {
        return String::new();
    };
    if owner_login.is_empty() {
        kind.to_string()
    } else {
        format!("{kind} ({owner_login})")
    }
}

pub fn format_expiry_remaining(iso: Option<&str>, now_ms: i64) -> String {
    let Some(raw) = iso.map(str::trim).filter(|s| !s.is_empty()) else {
        return "unknown".to_string();
    };
    let Some(exp_ms) = parse_iso_to_epoch_ms(raw) else {
        let clean = sanitize_status_text(Some(raw));
        return if clean.is_empty() {
            "unknown".to_string()
        } else {
            clean
        };
    };
    let remaining_ms = exp_ms - now_ms;
    if remaining_ms <= 0 {
        "expired".to_string()
    } else {
        format!("valid ({} left)", format_human_duration(remaining_ms))
    }
}

pub fn decode_jwt_payload(jwt: Option<&str>) -> Option<Value> {
    let token = jwt?;
    let mut parts = token.split('.');
    let _header = parts.next()?;
    let payload_b64 = parts.next()?;
    let bytes = base64url_decode(payload_b64)?;
    serde_json::from_slice(&bytes).ok()
}

pub fn detect_codex_plan(auth_json: &Value) -> String {
    let payload = decode_jwt_payload(
        auth_json
            .pointer("/tokens/id_token")
            .and_then(Value::as_str),
    )
    .or_else(|| {
        decode_jwt_payload(
            auth_json
                .pointer("/tokens/access_token")
                .and_then(Value::as_str),
        )
    });
    let plan = payload
        .as_ref()
        .and_then(|p| {
            p.get("https://api.openai.com/auth")
                .and_then(|a| a.get("chatgpt_plan_type"))
                .or_else(|| p.get("chatgpt_plan_type"))
                .and_then(Value::as_str)
        })
        .or_else(|| auth_json.get("plan").and_then(Value::as_str))
        .map(str::trim)
        .filter(|s| !s.is_empty());
    plan.map(|s| s.to_ascii_lowercase())
        .unwrap_or_else(|| "pro".to_string())
}

pub fn sanitize_label(raw: &str, fallback: &str) -> String {
    static BAD_RE: OnceLock<Regex> = OnceLock::new();
    let re = BAD_RE.get_or_init(|| Regex::new(r"[^a-z0-9._-]+").expect("re"));
    let lower = raw.trim().to_ascii_lowercase();
    let replaced = re.replace_all(&lower, "-");
    let trimmed = replaced.trim_matches('-');
    let truncated: String = trimmed.chars().take(48).collect();
    if truncated.is_empty() {
        fallback.to_string()
    } else {
        truncated
    }
}

pub fn extract_codex_email(auth_json: &Value) -> String {
    let payload = decode_jwt_payload(
        auth_json
            .pointer("/tokens/id_token")
            .and_then(Value::as_str),
    )
    .or_else(|| {
        decode_jwt_payload(
            auth_json
                .pointer("/tokens/access_token")
                .and_then(Value::as_str),
        )
    });
    payload
        .as_ref()
        .and_then(|p| p.get("email").and_then(Value::as_str))
        .map(str::trim)
        .unwrap_or("")
        .to_string()
}

pub fn derive_email_base_label(auth_json: &Value) -> String {
    let email = extract_codex_email(auth_json);
    let prefix = email.split('@').next().unwrap_or("");
    sanitize_label(prefix, "")
}

pub fn default_account_label(provider: &str, auth_json: Option<&Value>) -> String {
    if provider == "codex" {
        if let Some(aj) = auth_json {
            let slug = derive_email_base_label(aj);
            if !slug.is_empty() {
                return slug;
            }
        }
    }
    format!("{provider}-main")
}

pub fn next_disambiguated_label(
    base_label: &str,
    used_labels: &BTreeSet<String>,
    start_suffix: usize,
) -> String {
    let clean_base = sanitize_label(base_label, "account");
    if !used_labels.contains(&clean_base.to_ascii_lowercase()) {
        return clean_base;
    }
    let mut idx = start_suffix.max(2);
    while used_labels.contains(&format!("{clean_base}-{idx}").to_ascii_lowercase()) {
        idx += 1;
    }
    format!("{clean_base}-{idx}")
}
