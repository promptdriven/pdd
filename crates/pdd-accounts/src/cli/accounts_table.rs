// Prompt: prompts/cli/accounts-cli.prompt.md

//! Human-readable Cloud accounts listing, including compact and wide tables.

use super::format::{
    account_provider_email, compute_left_percent, sanitize_label, sanitize_status_text,
};
use super::reset_advisory::extract_account_reset_credits;
use super::share::is_owned_account;
use crate::core::types::{iso_from_epoch_ms, parse_iso_to_epoch_ms};
use chrono::{DateTime, Local};
use pdd_infra::redact::redact_secrets;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};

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

#[derive(Default)]
struct QuotaBucket {
    left: Option<i64>,
    reset: Option<i64>,
}

impl QuotaBucket {
    fn from_json(bucket: &Value) -> Self {
        let left = match bucket.get("remaining_percent") {
            Some(value) => value
                .as_f64()
                .filter(|pct| pct.is_finite())
                .map(|pct| pct.round().clamp(0.0, 100.0) as i64),
            None => compute_left_percent(bucket.get("used_percent").and_then(Value::as_f64)),
        };
        Self {
            left,
            reset: account_timestamp(bucket, "reset_time"),
        }
    }
}

struct QuotaGroup {
    name: String,
    five: QuotaBucket,
    week: QuotaBucket,
}

impl QuotaGroup {
    fn from_json(group: &Value) -> Option<Self> {
        let name = sanitize_status_text(account_text(group, "name"));
        let name = if name.eq_ignore_ascii_case("Gemini Models") {
            "Gemini"
        } else if name.eq_ignore_ascii_case("Claude and GPT models") {
            "Claude/GPT"
        } else {
            &name
        };
        let name = redact_secrets(name, &[]).trim().to_string();
        if name.is_empty() {
            return None;
        }
        let buckets = group
            .get("buckets")
            .and_then(Value::as_array)
            .map_or(&[][..], Vec::as_slice);
        let bucket = |aliases: &[&str]| {
            buckets
                .iter()
                .find(|bucket| {
                    account_text(bucket, "window").is_some_and(|window| {
                        aliases
                            .iter()
                            .any(|alias| window.eq_ignore_ascii_case(alias))
                    })
                })
                .map(QuotaBucket::from_json)
                .unwrap_or_default()
        };
        Some(Self {
            name,
            five: bucket(&["5h", "5_hour", "five_hour"]),
            week: bucket(&["weekly", "week", "7d"]),
        })
    }

    fn cells(&self, date: impl Fn(Option<i64>) -> String, wide: bool) -> Vec<Cell> {
        let mut cells = vec![
            Cell::text(format!("    {}", self.name)),
            Cell::default(),
            Cell::percent(self.five.left),
            Cell::percent(self.week.left),
            Cell::text(date(self.week.reset)),
            Cell::default(),
            Cell::default(),
            Cell::default(),
        ];
        if wide {
            cells.push(Cell::default());
            cells.push(Cell::text(date(self.five.reset)));
            cells.resize_with(13, Cell::default);
        }
        cells
    }
}

struct TableAccount<'a> {
    source: &'a Value,
    active: Option<&'a Value>,
    marked: bool,
    label: String,
    state: &'a str,
    five: Option<i64>,
    week: Option<i64>,
    quota_groups: Vec<QuotaGroup>,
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
            "ready" => -self
                .week
                .or_else(|| self.quota_groups.iter().filter_map(|g| g.week.left).max())
                .unwrap_or(-1),
            "cooling" => self.wake.unwrap_or(i64::MAX),
            _ => 0,
        };
        (!self.marked, rank, within)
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

fn align_row(cells: &[Cell], widths: &[usize], color: bool) -> String {
    cells
        .iter()
        .zip(widths)
        .enumerate()
        .map(|(index, (cell, width))| {
            let padding = " ".repeat(width - cell.width());
            let word = match cell.color.filter(|_| color) {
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
}

fn format_row(cells: &[Cell], widths: &[usize], color: bool) -> String {
    let plain = align_row(cells, widths, false);
    let safe = redact_secrets(&plain, &[]);
    if color && safe == plain {
        align_row(cells, widths, true)
    } else {
        safe
    }
}

pub fn render_accounts_table(
    accounts: &[Value],
    pending_invites: &[Value],
    active_by_provider: &Map<String, Value>,
    live_seats: &BTreeMap<String, BTreeSet<String>>,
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
            // A live session's lease follows Cloud rebinds, so it wins over the
            // last seat this machine leased. No `*` on a seat that serves no work.
            let marked = !matches!(state, "cooling" | "paused" | "reauth_required")
                && match live_seats.get(provider).filter(|ids| !ids.is_empty()) {
                    Some(ids) => {
                        account_text(account, "account_id").is_some_and(|id| ids.contains(id))
                    }
                    None => active.is_some(),
                };
            let five = account_timestamp(account, "five_hour_reset_at");
            let week = account_timestamp(account, "weekly_reset_at");
            let as_of = account_timestamp(account, "quota_as_of");
            let label = sanitize_status_text(
                account_text(account, "label").or_else(|| account_text(account, "account_id")),
            );
            groups
                .entry((provider_rank, provider))
                .or_default()
                .push(TableAccount {
                    source: account,
                    active,
                    marked,
                    label: if label.is_empty() {
                        MISSING.to_string()
                    } else {
                        label
                    },
                    state,
                    five: compute_left_percent(
                        account
                            .get("five_hour_used_percent")
                            .and_then(Value::as_f64),
                    ),
                    week: compute_left_percent(
                        account.get("weekly_used_percent").and_then(Value::as_f64),
                    ),
                    quota_groups: if provider == "agy" && state != "reauth_required" {
                        account
                            .get("agy_quota_groups")
                            .and_then(Value::as_array)
                            .into_iter()
                            .flatten()
                            .filter_map(QuotaGroup::from_json)
                            .collect()
                    } else {
                        Vec::new()
                    },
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
                let email = account_provider_email(account);
                let owned = email.is_some() || is_owned_account(account);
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
                let quota = |value| {
                    if row.quota_groups.is_empty() {
                        Cell::percent(current(value))
                    } else {
                        Cell::default()
                    }
                };
                let quota_reset = |key| {
                    if row.quota_groups.is_empty() {
                        Cell::text(date(current(account_timestamp(account, key))))
                    } else {
                        Cell::default()
                    }
                };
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
                        if row.marked { '*' } else { ' ' },
                        row.label
                    )),
                    Cell::text(&owner),
                    quota(row.five),
                    quota(row.week),
                    quota_reset("weekly_reset_at"),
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
                    let email_note = email
                        .as_deref()
                        .map_or_else(String::new, |email| format!("  (sign-in email: {email})"));
                    notes.push(format!(
                        "({}) {prefix}{instruction}{email_note}",
                        notes.len() + 1
                    ));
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
                        Cell::text(email.as_deref().unwrap_or(if owned && provider == "codex" {
                            "unavailable"
                        } else {
                            MISSING
                        })),
                        quota_reset("five_hour_reset_at"),
                        Cell::text(date(current(refreshed.and_then(parse_iso_to_epoch_ms)))),
                        Cell::text(if expiry.is_some_and(|ms| ms <= now_ms) {
                            format!("expired {}", date(expiry))
                        } else {
                            date(expiry)
                        }),
                        Cell::text(date(current(row.as_of))),
                    ]);
                }
                let group_rows: Vec<_> = row
                    .quota_groups
                    .iter()
                    .map(|group| group.cells(date, wide))
                    .collect();
                rows.push((cells, group_rows));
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
            .any(|(_, rows)| rows.iter().any(|(seat, _)| !seat[6].word.is_empty()));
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
            header.extend([
                "EMAIL",
                "5H RESETS",
                "TOKEN REFRESH",
                "TOKEN EXPIRES",
                "QUOTA AS OF",
            ]);
        }
        let header = header.into_iter().map(Cell::text).collect::<Vec<_>>();
        let mut widths = header.iter().map(Cell::width).collect::<Vec<_>>();
        for (_, rows) in &sections {
            for row in rows
                .iter()
                .flat_map(|(seat, groups)| std::iter::once(seat).chain(groups))
            {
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
            for (seat, groups) in rows {
                lines.push(format_row(&seat, &widths, color));
                // Each remote group label is redacted before it shares a line with quota cells.
                lines.extend(groups.iter().map(|row| align_row(row, &widths, color)));
            }
        }
        let time_note = if wide {
            "times are UTC"
        } else {
            "times are your time zone"
        };
        lines.extend([
            String::new(),
            format!("* = seat in use on this machine   % = quota left   RC = reset credits left   {time_note}"),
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

#[cfg(test)]
mod tests {
    use super::render_accounts_table;
    use serde_json::{json, Map, Value};
    use std::collections::{BTreeMap, BTreeSet};

    fn seat(id: &str, state: &str) -> Value {
        json!({ "account_id": id, "label": id, "provider": "codex", "state": state })
    }

    /// Labels with `*`, in table order, plus all labels in table order.
    fn render(accounts: &[Value], last_leased: &str, live: &[&str]) -> (Vec<String>, Vec<String>) {
        let mut active = Map::new();
        active.insert("codex".to_string(), json!({ "account_id": last_leased }));
        let mut seats = BTreeMap::new();
        if !live.is_empty() {
            let ids: BTreeSet<String> = live.iter().map(|s| s.to_string()).collect();
            seats.insert("codex".to_string(), ids);
        }
        let out = render_accounts_table(accounts, &[], &active, &seats, 0, false, false);
        let rows: Vec<&str> = out
            .lines()
            .filter(|l| l.starts_with("* seat-") || l.starts_with("  seat-"))
            .collect();
        let label = |l: &str| l[2..].split_whitespace().next().unwrap().to_string();
        (
            rows.iter()
                .filter(|l| l.starts_with('*'))
                .map(|l| label(l))
                .collect(),
            rows.iter().map(|l| label(l)).collect(),
        )
    }

    #[test]
    fn last_leased_seat_marked_only_while_it_serves_work() {
        for (state, marked) in [
            ("ready", true),
            ("cooling", false),
            ("paused", false),
            ("reauth_required", false),
        ] {
            let (stars, _) = render(&[seat("seat-d", state)], "seat-d", &[]);
            assert_eq!(stars.len() == 1, marked, "{state}");
        }
    }

    #[test]
    fn live_session_seat_wins_over_last_leased_seat() {
        let accounts = [
            seat("seat-d", "cooling"),
            seat("seat-b", "ready"),
            seat("seat-c", "ready"),
        ];
        let (stars, order) = render(&accounts, "seat-d", &["seat-b"]);
        assert_eq!(stars, ["seat-b"]);
        assert_eq!(order[0], "seat-b");
        // The cooling last-leased seat sorts with the cooling seats, not first.
        assert_eq!(order.last().unwrap(), "seat-d");
    }

    #[test]
    fn two_live_sessions_on_two_seats_show_two_stars() {
        let accounts = [
            seat("seat-a", "ready"),
            seat("seat-b", "ready"),
            seat("seat-c", "ready"),
        ];
        let (stars, _) = render(&accounts, "seat-c", &["seat-a", "seat-b"]);
        assert_eq!(stars, ["seat-a", "seat-b"]);
    }

    #[test]
    fn group_quota_windows_use_rounded_remaining_and_only_fall_back_when_absent() {
        let cases = [
            (Some(json!(-5.0)), "0%"),
            (Some(json!(19.49)), "19%"),
            (Some(json!(19.5)), "20%"),
            (Some(json!(49.5)), "50%"),
            (Some(json!(105.0)), "100%"),
            (Some(json!("NaN")), "—"),
            (Some(json!("Infinity")), "—"),
            (Some(Value::Null), "—"),
            (None, "60%"),
        ];
        for five in ["5H", "5_HOUR", "Five_Hour"] {
            for week in ["WEEKLY", "Week", "7D"] {
                for (remaining, expected) in &cases {
                    let mut bucket = json!({ "window": five, "used_percent": 40.0 });
                    if let Some(remaining) = remaining {
                        bucket["remaining_percent"] = remaining.clone();
                    }
                    let account = json!({
                        "provider": "agy", "label": "seat-a", "agy_quota_groups": [
                            { "name": "gEMINI mODELS", "buckets": [
                                bucket,
                                { "window": week, "remaining_percent": 92.4, "reset_time": "invalid" }
                            ] }
                        ]
                    });
                    let output = render_accounts_table(
                        &[account],
                        &[],
                        &Map::new(),
                        &BTreeMap::new(),
                        0,
                        true,
                        false,
                    );
                    let group = output
                        .lines()
                        .find(|line| line.starts_with("    Gemini"))
                        .unwrap();
                    assert_eq!(
                        group.split_whitespace().collect::<Vec<_>>(),
                        ["Gemini", *expected, "92%", "—", "—"]
                    );
                }
            }
        }
    }

    #[test]
    fn ready_seats_use_account_week_then_highest_group_week_and_keep_ties_in_order() {
        let grouped = |label: &str, top: Value, weeks: &[i64]| {
            let groups: Vec<_> = weeks
                .iter()
                .enumerate()
                .map(|(i, week)| {
                    json!({ "name": format!("Group {i}"), "buckets": [
                    { "window": "weekly", "remaining_percent": week }
                ] })
                })
                .collect();
            json!({
                "account_id": label, "label": label, "provider": "agy", "is_owner": true,
                "weekly_used_percent": top, "agy_quota_groups": groups
            })
        };
        let accounts = [
            grouped("seat-a", json!(90), &[100]),
            grouped("seat-b", Value::Null, &[5, 80]),
            grouped("seat-c", json!(20), &[]),
            grouped("seat-d", Value::Null, &[]),
            grouped("seat-e", json!(99), &[0]),
        ];
        let active = Map::from_iter([("agy".to_string(), json!({ "account_id": "seat-e" }))]);
        let output =
            render_accounts_table(&accounts, &[], &active, &BTreeMap::new(), 0, false, false);
        let seats: Vec<_> = output
            .lines()
            .filter_map(|line| line.get(2..)?.strip_prefix("seat-"))
            .map(|line| line.split_whitespace().next().unwrap())
            .collect();
        assert_eq!(seats, ["e", "b", "c", "a", "d"]);
        assert!(output.lines().any(|line| line.starts_with("* seat-e")));
        assert!(output.lines().any(|line| line == "Antigravity: 5 ready."));
    }
}
