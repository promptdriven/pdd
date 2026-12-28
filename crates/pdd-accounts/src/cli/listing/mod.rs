// Prompt: prompts/cli/accounts-cli.prompt.md

//! Cloud account listing and verification display.

pub(crate) mod sessions;
pub(super) mod verify;

use self::sessions::{selection_state_for_seat, LiveSeatUsage};

use super::format::{
    account_provider_email, compute_left_percent, extract_credit_balance,
    extract_effective_reauth_reason, extract_extra_credits_display, format_compact_age,
    format_timestamp_with_tz_and_relative, humanize_reauth_reason, reauth_reason_action_hint,
    sanitize_label, sanitize_status_text, ExtraCreditsIndicator, SeatCheckAges,
};
use super::reset_advisory::{extract_account_reset_credits, summarize_accounts_reset_status};
use super::share::is_owned_account;
use crate::core::types::parse_iso_to_epoch_ms;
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

fn first_timestamp(value: &Value, keys: &[&str]) -> Option<i64> {
    keys.iter()
        .find_map(|key| value.get(*key).and_then(parse_timestamp_value))
}

fn cooling_return(account: &Value, five: Option<i64>, week: Option<i64>) -> Option<i64> {
    if let Some(blocked_until) = first_timestamp(
        account,
        &[
            "cooling_until",
            "cooling_until_ms",
            "cooldown_until",
            "cooldown_until_ms",
        ],
    ) {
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
    state: Option<String>,
    cooling_until: Option<i64>,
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
        let state = account_text(group, "state")
            .map(|s| s.trim().to_ascii_lowercase())
            .filter(|s| !s.is_empty());
        let cooling_until = first_timestamp(
            group,
            &[
                "cooling_until",
                "cooling_until_ms",
                "cooldown_until",
                "cooldown_until_ms",
            ],
        );
        Some(Self {
            name,
            five: bucket(&["5h", "5_hour", "five_hour"]),
            week: bucket(&["weekly", "week", "7d"]),
            state,
            cooling_until,
        })
    }

    fn active_cooling_until(&self, now_ms: i64) -> Option<i64> {
        match self.state.as_deref() {
            Some("cooling") => self.cooling_until.or_else(|| {
                match (self.five.left == Some(0), self.week.left == Some(0)) {
                    (true, true) => Some(self.five.reset?.max(self.week.reset?)),
                    (true, false) => self.five.reset,
                    (false, true) => self.week.reset,
                    (false, false) => self.week.reset.or(self.five.reset),
                }
            }),
            Some(_) => None,
            None => self.cooling_until.filter(|&ts| ts > now_ms),
        }
    }

    fn cells(&self, now_ms: i64, date: impl Fn(Option<i64>) -> String) -> Vec<Cell> {
        let reset_ts = self.active_cooling_until(now_ms).or(self.week.reset);
        vec![
            Cell::text(format!("    {}", self.name)),
            Cell::default(),
            Cell::percent(self.five.left),
            Cell::percent(self.week.left),
            Cell::text(date(reset_ts)),
            Cell::default(),
            Cell::default(),
            Cell::default(),
            Cell::default(),
            Cell::default(),
            Cell::default(),
            Cell::default(),
            Cell::default(),
        ]
    }
}

fn extract_shared_with(account: &Value) -> Vec<String> {
    if !is_owned_account(account) {
        return Vec::new();
    }
    let Some(entries) = account.get("shared_with").and_then(Value::as_array) else {
        return Vec::new();
    };
    let mut seen = BTreeSet::new();
    let mut recipients = Vec::new();
    for entry in entries {
        let raw = if let Some(text) = entry.as_str() {
            Some(text.to_string())
        } else if let Some(obj) = entry.as_object() {
            let inactive = obj
                .get("state")
                .and_then(Value::as_str)
                .map(|s| s.trim().to_ascii_lowercase())
                .is_some_and(|st| {
                    matches!(
                        st.as_str(),
                        "revoked" | "declined" | "cancelled" | "canceled" | "expired"
                    )
                });
            if inactive {
                None
            } else {
                let org = obj
                    .get("org")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty());
                let team = obj
                    .get("team")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty());
                if let (Some(org), Some(team)) = (org, team) {
                    Some(format!("{org}/{team}"))
                } else {
                    [
                        "target",
                        "github_login",
                        "recipient_login",
                        "invited_login",
                        "login",
                        "user",
                        "team",
                    ]
                    .iter()
                    .find_map(|key| {
                        obj.get(*key)
                            .and_then(Value::as_str)
                            .map(str::trim)
                            .filter(|s| !s.is_empty())
                            .map(String::from)
                    })
                    .or_else(|| {
                        org.map(|org| {
                            if org.starts_with('@') {
                                org.to_string()
                            } else {
                                format!("@{org}")
                            }
                        })
                    })
                }
            }
        } else {
            None
        };
        if let Some(raw) = raw {
            let clean = sanitize_status_text(Some(&raw));
            let safe = redact_secrets(&clean, &[]).trim().to_string();
            if !safe.is_empty() && seen.insert(safe.to_ascii_lowercase()) {
                recipients.push(safe);
            }
        }
    }
    recipients
}

fn format_shared_with(recipients: &[String]) -> String {
    if recipients.is_empty() {
        return String::new();
    }
    if recipients.len() <= 3 {
        recipients.join(", ")
    } else {
        format!("{} +{}", recipients[..3].join(", "), recipients.len() - 3)
    }
}

struct OwnedReauthSeat {
    provider: String,
    raw_provider: Option<String>,
    supported: bool,
    display_label: String,
    safe_label: Option<String>,
    email: Option<String>,
    reason_label: Option<String>,
    action_hint: Option<String>,
}

fn format_owned_reauth_hint(seats: &[OwnedReauthSeat]) -> Option<String> {
    if seats.is_empty() {
        return None;
    }
    let mut providers_in_order: Vec<&str> = Vec::new();
    for seat in seats {
        if !providers_in_order.contains(&seat.provider.as_str()) {
            providers_in_order.push(&seat.provider);
        }
    }
    let seat_word = if seats.len() == 1 { "seat" } else { "seats" };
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
    let any_supported = seats.iter().any(|s| s.supported);
    let single_email_note = if seats.len() == 1 {
        seats[0]
            .email
            .as_deref()
            .map(|email| format!("  (sign-in email: {email})"))
            .unwrap_or_default()
    } else {
        String::new()
    };
    let mut line = if seats.len() == 1 && seats[0].supported {
        if let (Some(prov), Some(label_arg)) = (
            seats[0].raw_provider.as_deref(),
            seats[0].safe_label.as_deref(),
        ) {
            format!(
                "Re-sign in your seat ({labels_list}): pdd accounts add --provider {prov} --label {label_arg} --replace{single_email_note}"
            )
        } else {
            format!(
                "Re-sign in your seat ({labels_list}): select an unambiguous seat in pdd accounts status before replacing{single_email_note}"
            )
        }
    } else if any_supported {
        format!(
            "Re-sign in your {seat_word} ({labels_list}): select an unambiguous seat in pdd accounts status before replacing{single_email_note}"
        )
    } else {
        format!("Sign-in required for your {seat_word} ({labels_list}).{single_email_note}")
    };
    let mut seen_hints: Vec<&str> = Vec::new();
    for seat in seats {
        if let Some(hint) = seat.action_hint.as_deref() {
            if !seen_hints.contains(&hint) {
                seen_hints.push(hint);
                line.push_str("\n  Hint: ");
                line.push_str(hint);
            }
        }
    }
    Some(line)
}

struct TableAccount<'a> {
    source: &'a Value,
    local_rank: u8,
    local_badge: String,
    local_color: Option<u8>,
    label: String,
    state: &'a str,
    five: Option<i64>,
    week: Option<i64>,
    week_reset: Option<i64>,
    quota_groups: Vec<QuotaGroup>,
    shared_with: Vec<String>,
    wake: Option<i64>,
}

impl TableAccount<'_> {
    fn sort_key(&self) -> (u8, usize, i64, i64) {
        let rank = STATES
            .iter()
            .position(|state| *state == self.state)
            .unwrap_or(2);
        let (primary, secondary) = match self.state {
            "ready" => {
                let reset = self
                    .week_reset
                    .or_else(|| self.quota_groups.iter().filter_map(|g| g.week.reset).min())
                    .unwrap_or(i64::MAX);
                let week_left = self
                    .week
                    .or_else(|| self.quota_groups.iter().filter_map(|g| g.week.left).max())
                    .map_or(1, |pct| -pct);
                (reset, week_left)
            }
            "cooling" => (self.wake.unwrap_or(i64::MAX), 0),
            _ => (0, 0),
        };
        (self.local_rank, rank, primary, secondary)
    }
}

#[derive(Default)]
struct Cell {
    word: String,
    color: Option<u8>,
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
            },
            None => Self::text(MISSING),
        }
    }

    fn width(&self) -> usize {
        self.word.chars().count()
    }
}

fn align_row(cells: &[Cell], widths: &[usize], color: bool) -> String {
    cells
        .iter()
        .zip(widths)
        .enumerate()
        .filter(|(_, (_, width))| **width > 0)
        .map(|(index, (cell, width))| {
            let padding = " ".repeat(width - cell.width());
            let word = match cell.color.filter(|_| color) {
                Some(code) => format!("\x1b[{code}m{}\x1b[0m", cell.word),
                None => cell.word.clone(),
            };
            if matches!(index, 2 | 3 | 7) {
                format!("{padding}{word}")
            } else {
                format!("{word}{padding}")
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

#[cfg(test)]
pub fn render_accounts_table(
    accounts: &[Value],
    pending_invites: &[Value],
    active_by_provider: &Map<String, Value>,
    live_seats: &BTreeMap<String, BTreeSet<String>>,
    now_ms: i64,
    color: bool,
) -> String {
    let mut usage: BTreeMap<String, BTreeMap<String, LiveSeatUsage>> = BTreeMap::new();
    for (prov, ids) in live_seats {
        let entry = usage.entry(prov.clone()).or_default();
        for id in ids {
            entry.insert(
                id.clone(),
                LiveSeatUsage {
                    count: 1,
                    pids: Vec::new(),
                    any_pinned: false,
                },
            );
        }
    }
    render_accounts_table_with_usage(
        accounts,
        pending_invites,
        active_by_provider,
        &usage,
        now_ms,
        color,
    )
}

#[derive(Debug, Default, Clone)]
pub struct OverviewRenderOptions<'a> {
    pub stale: bool,
    pub provider_filter: Option<&'a str>,
    pub active_only: bool,
    /// Pre-resolved local timezone name supplied by the CLI boundary (no FS reads in renderer).
    pub tz_name: Option<&'a str>,
    /// Optional per-timestamp `(offset_secs, tz_label)` overrides for deterministic cross-DST rendering.
    pub tz_overrides_ms: Option<&'a BTreeMap<i64, (i32, String)>>,
    /// Optional reference-time (`now_ms`) offset in seconds for deterministic calendar-year decisions.
    pub now_offset_override: Option<i32>,
}

fn format_freshness_header(accounts: &[Value], now_ms: i64, stale: bool) -> String {
    let newest_age_ms = accounts
        .iter()
        .filter_map(|acc| {
            first_timestamp(acc, &["quota_checked_at", "quota_as_of"])
                .map(|ts| (now_ms - ts).max(0))
        })
        .min();
    match (stale, newest_age_ms) {
        (true, Some(age)) => format!(
            "Cached ({} ago, saved snapshot) — run pdd accounts --fresh for live check",
            format_compact_age(age)
        ),
        (true, None) => {
            "Cached (saved snapshot) — run pdd accounts --fresh for live check".to_string()
        }
        (false, Some(age)) => format!(
            "Cached ({} ago) — run pdd accounts --fresh for live check",
            format_compact_age(age)
        ),
        (false, None) => "Cached — run pdd accounts --fresh for live check".to_string(),
    }
}

fn format_provider_pool_summary(
    title: &str,
    rows: &[TableAccount<'_>],
    live_usage: &BTreeMap<String, BTreeMap<String, LiveSeatUsage>>,
    now_ms: i64,
) -> String {
    let mut total = 0usize;
    let mut ready = 0usize;
    let mut cooling = 0usize;
    let mut reauth = 0usize;
    let mut paused = 0usize;
    let mut draining = 0usize;
    let mut active_panes = 0usize;
    let mut seat_seen: BTreeSet<(String, String)> = BTreeSet::new();
    let mut active_seat_seen: BTreeSet<(String, String)> = BTreeSet::new();
    let mut reset_credits_by_seat: BTreeMap<(String, String), i64> = BTreeMap::new();
    let mut active_seat_labels: Vec<String> = Vec::new();

    for row in rows {
        let prov = account_text(row.source, "provider").unwrap_or("-");
        let acc_id = account_text(row.source, "account_id").filter(|id| !id.is_empty());
        let first_seat_occurrence = match acc_id {
            Some(id) => seat_seen.insert((prov.to_string(), id.to_string())),
            None => true,
        };
        if first_seat_occurrence {
            total += 1;
            match row.state {
                "ready" => ready += 1,
                "cooling" => cooling += 1,
                "reauth_required" => reauth += 1,
                "paused" => paused += 1,
                "draining" => draining += 1,
                _ => {}
            }
        }
        if let Some(id) = acc_id {
            if let Some(usage) = live_usage.get(prov).and_then(|m| m.get(id)) {
                if usage.count > 0 && active_seat_seen.insert((prov.to_string(), id.to_string())) {
                    active_panes += usage.count;
                    active_seat_labels.push(truncate_display_field(&row.label));
                }
            }
        }
        if row.state != "reauth_required" {
            if let Some(id) = acc_id {
                let credits = extract_account_reset_credits(row.source, now_ms);
                if let Some(c) = credits.available_count() {
                    if c > 0 {
                        let entry = reset_credits_by_seat
                            .entry((prov.to_string(), id.to_string()))
                            .or_insert(0);
                        if c > *entry {
                            *entry = c;
                        }
                    }
                }
            }
        }
    }
    let saved_resets: i64 = reset_credits_by_seat.values().sum();

    let mut parts = vec![
        format!("{total} seat{}", if total == 1 { "" } else { "s" }),
        format!("{ready} ready"),
    ];
    if cooling > 0 {
        parts.push(format!("{cooling} cooling"));
    }
    if reauth > 0 {
        parts.push(format!("{reauth} reauth"));
    }
    if paused > 0 {
        parts.push(format!("{paused} paused"));
    }
    if draining > 0 {
        parts.push(format!("{draining} draining"));
    }
    if active_panes > 0 {
        let shown: Vec<&str> = active_seat_labels
            .iter()
            .take(3)
            .map(String::as_str)
            .collect();
        let cap_suffix = if active_seat_labels.len() > 3 {
            format!(" +{}", active_seat_labels.len() - 3)
        } else {
            String::new()
        };
        parts.push(format!(
            "{active_panes} active ({}{cap_suffix})",
            shown.join(", ")
        ));
    }
    if saved_resets > 0 {
        parts.push(format!(
            "{saved_resets} saved reset{}",
            if saved_resets == 1 { "" } else { "s" }
        ));
    }
    redact_secrets(&format!("  {title}: {}", parts.join(" · ")), &[])
}

const MAX_ATTENTION_REAUTH_SEATS: usize = 5;
const MAX_ATTENTION_COOLING_PINS: usize = 5;
const MAX_ATTENTION_EXPIRY_ALERTS: usize = 5;
const MAX_ATTENTION_PENDING_INVITES: usize = 5;
const MAX_ATTENTION_DISPLAY_FIELD_CHARS: usize = 64;

fn truncate_display_field(text: &str) -> String {
    if text.chars().count() <= MAX_ATTENTION_DISPLAY_FIELD_CHARS {
        return text.to_string();
    }
    let prefix: String = text
        .chars()
        .take(MAX_ATTENTION_DISPLAY_FIELD_CHARS - 3)
        .collect();
    format!("{prefix}...")
}

/// Returns a faithful, shell-independent CLI argument ONLY when the raw identifier is a portable
/// bare token (`[A-Za-z0-9._:-]`, `1..=64` chars, not starting with `-`, unchanged by sanitization
/// and secret redaction) that needs zero quoting across POSIX shells, PowerShell, and Windows
/// `cmd.exe`. Any identifier with whitespace, quotes, or shell metacharacters returns `None` so
/// callers suppress the executable recommendation rather than emitting shell-dependent quoting.
fn safe_command_arg(raw: Option<&str>) -> Option<String> {
    let orig = raw?;
    if orig.is_empty()
        || orig.len() > MAX_ATTENTION_DISPLAY_FIELD_CHARS
        || orig.starts_with('-')
        || !orig
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b':'))
    {
        return None;
    }
    if sanitize_status_text(Some(orig)) != orig || redact_secrets(orig, &[]) != orig {
        return None;
    }
    Some(orig.to_string())
}

fn invite_is_visible(
    inv: &Value,
    provider_filter: Option<&str>,
    enrolled_keys: &BTreeSet<(String, String)>,
    enrolled_ids: &BTreeSet<String>,
) -> bool {
    let provider_field = inv.get("provider");
    let inv_prov = provider_field
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty());
    if let Some(pf) = provider_filter {
        if inv_prov != Some(pf) {
            return false;
        }
    }
    let Some(id) = inv
        .get("account_id")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    else {
        return true;
    };
    match inv_prov {
        Some(prov) => !enrolled_keys.contains(&(prov.to_string(), id.to_string())),
        // Only legacy invites that omit `provider` fall back to raw account_id dedup;
        // malformed provider values (null, empty, non-string) are never suppressed by ID alone.
        None if provider_field.is_none() => !enrolled_ids.contains(id),
        None => true,
    }
}

fn format_pending_invite_attention_line(
    inv: &Value,
    invite_id_counts: &BTreeMap<&str, usize>,
) -> String {
    let raw_id_opt = inv.get("invite_id").and_then(Value::as_str);
    let clean_id = sanitize_status_text(raw_id_opt);
    let inv_id_display = if clean_id.is_empty() {
        "-".to_string()
    } else {
        truncate_display_field(&clean_id)
    };
    let raw_lbl = sanitize_status_text(inv.get("label").and_then(Value::as_str));
    let lbl = if raw_lbl.is_empty() {
        "-".to_string()
    } else {
        truncate_display_field(&raw_lbl)
    };
    let raw_prov = sanitize_status_text(inv.get("provider").and_then(Value::as_str));
    let prov = if raw_prov.is_empty() {
        "-".to_string()
    } else {
        truncate_display_field(&raw_prov)
    };
    let raw_owner = sanitize_status_text(inv.get("owner_login").and_then(Value::as_str));
    let owner = if raw_owner.is_empty() {
        "unknown".to_string()
    } else {
        truncate_display_field(&raw_owner)
    };
    let unique_invite_id = raw_id_opt
        .filter(|id| !id.is_empty() && id.trim() == *id)
        .is_some_and(|id| invite_id_counts.get(id) == Some(&1));
    let action = if unique_invite_id {
        match safe_command_arg(raw_id_opt) {
            Some(inv_id_arg) => format!("accept: pdd accounts accept {inv_id_arg}"),
            None => "inspect invite in pdd accounts --json before accepting".to_string(),
        }
    } else {
        "inspect invite in pdd accounts --json before accepting".to_string()
    };
    redact_secrets(
        &format!(
            "  • Pending share invite {inv_id_display} for \"{lbl}\" ({prov}) from {owner} — {action}"
        ),
        &[],
    )
}

#[cfg(test)]
fn render_accounts_table_with_usage(
    accounts: &[Value],
    pending_invites: &[Value],
    active_by_provider: &Map<String, Value>,
    live_usage: &BTreeMap<String, BTreeMap<String, LiveSeatUsage>>,
    now_ms: i64,
    color: bool,
) -> String {
    render_accounts_overview(
        accounts,
        pending_invites,
        active_by_provider,
        live_usage,
        now_ms,
        color,
        &OverviewRenderOptions::default(),
    )
}

pub fn render_accounts_overview(
    accounts: &[Value],
    pending_invites: &[Value],
    active_by_provider: &Map<String, Value>,
    live_usage: &BTreeMap<String, BTreeMap<String, LiveSeatUsage>>,
    now_ms: i64,
    color: bool,
    opts: &OverviewRenderOptions<'_>,
) -> String {
    let mut lines = Vec::new();
    let all_accounts = accounts;
    let enrolled_keys: BTreeSet<(String, String)> = all_accounts
        .iter()
        .filter_map(|a| {
            let prov = a.get("provider").and_then(Value::as_str)?;
            let id = a.get("account_id").and_then(Value::as_str)?;
            if prov.is_empty() || id.is_empty() {
                None
            } else {
                Some((prov.to_string(), id.to_string()))
            }
        })
        .collect();
    let enrolled_ids: BTreeSet<String> = all_accounts
        .iter()
        .filter_map(|a| {
            a.get("account_id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(String::from)
        })
        .collect();
    let mut invite_id_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for inv in pending_invites {
        if let Some(id) = inv.get("invite_id").and_then(Value::as_str) {
            *invite_id_counts.entry(id).or_insert(0) += 1;
        }
    }
    let visible_accounts: Vec<Value> = accounts
        .iter()
        .filter(|acc| {
            if let Some(prov_filter) = opts.provider_filter {
                if account_text(acc, "provider") != Some(prov_filter) {
                    return false;
                }
            }
            if opts.active_only {
                let prov = account_text(acc, "provider").unwrap_or("");
                let acc_id = account_text(acc, "account_id").filter(|id| !id.is_empty());
                let live_count = acc_id
                    .and_then(|id| live_usage.get(prov)?.get(id))
                    .map_or(0, |u| u.count);
                if live_count == 0 {
                    return false;
                }
            }
            true
        })
        .cloned()
        .collect();
    let accounts = visible_accounts.as_slice();
    if accounts.is_empty() {
        if all_accounts.is_empty() {
            lines.push(
                "No Cloud accounts enrolled. Run pdd accounts add or pdd accounts import."
                    .to_string(),
            );
        } else if opts.active_only {
            lines.push("No active Cloud seats right now.".to_string());
        } else if let Some(prov) = opts.provider_filter {
            lines.push(format!("No enrolled {prov} Cloud accounts."));
        } else {
            lines.push(
                "No Cloud accounts enrolled. Run pdd accounts add or pdd accounts import."
                    .to_string(),
            );
        }
    } else {
        let date = |ms: Option<i64>| match ms
            .and_then(|ts| DateTime::from_timestamp_millis(ts).map(|utc| (ts, utc)))
        {
            Some((ts, utc)) => {
                if let Some((off_secs, _)) = opts.tz_overrides_ms.and_then(|m| m.get(&ts)) {
                    if let Some(off) = chrono::FixedOffset::east_opt(*off_secs) {
                        return utc.with_timezone(&off).format("%a %m/%d %H:%M").to_string();
                    }
                }
                if opts.tz_overrides_ms.is_some() {
                    if let Some(fallback_off) = opts
                        .now_offset_override
                        .and_then(chrono::FixedOffset::east_opt)
                    {
                        return utc
                            .with_timezone(&fallback_off)
                            .format("%a %m/%d %H:%M")
                            .to_string();
                    }
                }
                utc.with_timezone(&Local)
                    .format("%a %m/%d %H:%M")
                    .to_string()
            }
            None => MISSING.to_string(),
        };
        let mut groups: BTreeMap<(usize, &str), Vec<TableAccount<'_>>> = BTreeMap::new();
        // provider, label, deliberate pin (vs merely selected before cooling)
        let mut cooling_selections: Vec<(String, String, bool)> = Vec::new();
        for account in accounts {
            let provider = account_text(account, "provider").unwrap_or("-");
            let provider_rank = PROVIDERS
                .iter()
                .position(|name| *name == provider)
                .unwrap_or(PROVIDERS.len());
            let account_id = account_text(account, "account_id").filter(|id| !id.is_empty());
            let active = active_by_provider.get(provider).filter(|entry| {
                account_id.is_some() && account_text(entry, "account_id") == account_id
            });
            let state = account_text(account, "state").unwrap_or("ready");
            // A cooling seat is still selected when the saved state turned
            // rotation off; show it instead of hiding the pin.
            let selected_cooling = state == "cooling"
                && active.is_some_and(|entry| {
                    entry.get("auto_rotate").and_then(Value::as_bool) == Some(false)
                });
            let live_entry = account_id.and_then(|id| live_usage.get(provider)?.get(id));
            let live_count = live_entry.map_or(0, |u| u.count);
            let sel_state = selection_state_for_seat(state, active, live_count);
            let (local_rank, local_badge, local_color) = match sel_state {
                "active" => {
                    let is_pinned = live_entry.is_some_and(|u| u.any_pinned)
                        || active.is_some_and(|entry| {
                            entry.get("auto_rotate").and_then(Value::as_bool) == Some(false)
                        });
                    let badge = if is_pinned {
                        format!("● active ({live_count}) · pinned")
                    } else {
                        format!("● active ({live_count})")
                    };
                    (0u8, badge, Some(32))
                }
                "pinned" => (1u8, "◆ pinned".to_string(), Some(33)),
                "default" => (1u8, "◆ default".to_string(), Some(36)),
                _ => (2u8, String::new(), None),
            };
            let five = account_timestamp(account, "five_hour_reset_at");
            let week = account_timestamp(account, "weekly_reset_at");
            let label = sanitize_status_text(
                account_text(account, "label").or_else(|| account_text(account, "account_id")),
            );
            if selected_cooling {
                let deliberate_pin = active.is_some_and(|entry| {
                    entry.get("pinned_while_cooling").and_then(Value::as_bool) == Some(true)
                });
                cooling_selections.push((provider.to_string(), label.clone(), deliberate_pin));
            }
            let quota_groups: Vec<QuotaGroup> = if provider == "agy" && state != "reauth_required" {
                account
                    .get("agy_quota_groups")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                    .filter_map(QuotaGroup::from_json)
                    .collect()
            } else {
                Vec::new()
            };
            let wake = if state == "cooling" {
                cooling_return(account, five, week).or_else(|| {
                    quota_groups
                        .iter()
                        .filter_map(|group| group.active_cooling_until(now_ms))
                        .min()
                })
            } else {
                None
            };
            groups
                .entry((provider_rank, provider))
                .or_default()
                .push(TableAccount {
                    source: account,
                    local_rank,
                    local_badge,
                    local_color,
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
                    week_reset: week,
                    quota_groups,
                    shared_with: extract_shared_with(account),
                    wake,
                });
        }
        let mut owned_reauth = Vec::new();
        let mut sections = Vec::new();
        let mut pool_summary_lines = Vec::new();
        for ((provider_rank, provider), mut group) in groups {
            let title = PROVIDER_NAMES.get(provider_rank).map_or_else(
                || sanitize_status_text(Some(provider)),
                |name| name.to_string(),
            );
            group.sort_by_key(TableAccount::sort_key);
            pool_summary_lines.push(format_provider_pool_summary(
                &title, &group, live_usage, now_ms,
            ));
            let mut rows = Vec::new();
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
                // STATUS: seat state only, plus `extra-credits` while spending credits now.
                // Whether credits are on, off or blocked lives in `policy` and `why`.
                let in_use = !sign_in
                    && matches!(
                        extract_extra_credits_display(account).map(|ec| ec.indicator),
                        Some(ExtraCreditsIndicator::Active)
                    );
                let (status, status_color) = if sign_in {
                    ("sign in".to_string(), Some(31))
                } else if in_use {
                    ("extra-credits".to_string(), Some(36))
                } else {
                    let base_color = STATES
                        .iter()
                        .position(|state| *state == row.state)
                        .map(|i| STATUS_COLORS[i]);
                    (sanitize_status_text(Some(row.state)), base_color)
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
                let reset_ts = (row.state == "cooling")
                    .then_some(row.wake)
                    .flatten()
                    .or(row.week_reset);
                let any_group_cooling = row
                    .quota_groups
                    .iter()
                    .any(|group| group.active_cooling_until(now_ms).is_some());
                let quota_reset = if row.quota_groups.is_empty() {
                    Cell::text(date(current(reset_ts)))
                } else if row.state == "cooling" && !any_group_cooling {
                    match current(row.wake) {
                        Some(wake) => Cell::text(date(Some(wake))),
                        None => Cell::default(),
                    }
                } else {
                    Cell::default()
                };
                let count = if has_credits {
                    credits
                        .available_count()
                        .filter(|_| !sign_in)
                        .map_or_else(|| MISSING.to_string(), |count| count.to_string())
                } else {
                    String::new()
                };
                // Codex seats always show an amount or —; other providers only when known.
                let credit_balance = extract_credit_balance(account)
                    .filter(|_| !sign_in)
                    .unwrap_or_else(|| {
                        if provider == "codex" {
                            MISSING.to_string()
                        } else {
                            String::new()
                        }
                    });
                let interpreter = if provider == "codex" {
                    if account["interpreter_enabled"].as_bool() == Some(true) {
                        "on"
                    } else {
                        "off"
                    }
                } else {
                    ""
                };
                let cells = vec![
                    Cell::text(format!("  {}", row.label)),
                    Cell::text(&owner),
                    quota(row.five),
                    quota(row.week),
                    quota_reset,
                    Cell {
                        word: status,
                        color: status_color,
                    },
                    Cell {
                        word: row.local_badge.clone(),
                        color: row.local_color,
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
                    Cell::text(credit_balance),
                    Cell::text(interpreter),
                    Cell::text(format_shared_with(&row.shared_with)),
                    {
                        let checked = SeatCheckAges::of(account, now_ms);
                        Cell {
                            word: checked.text(),
                            color: checked.stale().then_some(33),
                        }
                    },
                ];
                if sign_in && owned {
                    let raw_id = account
                        .get("account_id")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty() && s.trim() == *s);
                    let raw_prov = account
                        .get("provider")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty() && s.trim() == *s);
                    let exact_supported_provider =
                        raw_prov.filter(|p| matches!(*p, "codex" | "claude" | "agy"));
                    let raw_lbl = account.get("label").and_then(Value::as_str);
                    let id_unique_in_full_pool = raw_id.is_some_and(|aid| {
                        all_accounts
                            .iter()
                            .filter(|a| a.get("account_id").and_then(Value::as_str) == Some(aid))
                            .count()
                            == 1
                    });
                    let same_label_count = match (exact_supported_provider, raw_lbl) {
                        (Some(rp), Some(rl)) if !rl.is_empty() => all_accounts
                            .iter()
                            .filter(|a| {
                                a.get("provider").and_then(Value::as_str) == Some(rp)
                                    && a.get("label").and_then(Value::as_str) == Some(rl)
                            })
                            .count(),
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
                    let display_label = redact_secrets(&row.label, &[]).trim().to_string();
                    let raw_reason = extract_effective_reauth_reason(account, true);
                    let reason_label = raw_reason
                        .as_deref()
                        .map(humanize_reauth_reason)
                        .filter(|s| !s.is_empty());
                    let action_hint = raw_reason
                        .as_deref()
                        .and_then(|r| reauth_reason_action_hint(r, Some(provider)));
                    owned_reauth.push(OwnedReauthSeat {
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
                        email: email
                            .map(|value| truncate_display_field(&redact_secrets(&value, &[]))),
                        reason_label,
                        action_hint,
                    });
                }
                let group_rows: Vec<_> = row
                    .quota_groups
                    .iter()
                    .map(|group| group.cells(now_ms, date))
                    .collect();
                rows.push((cells, group_rows));
            }
            sections.push((title.to_uppercase(), rows));
        }
        let show_local = sections
            .iter()
            .any(|(_, rows)| rows.iter().any(|(seat, _)| !seat[6].word.is_empty()));
        let show_credits = sections
            .iter()
            .any(|(_, rows)| rows.iter().any(|(seat, _)| !seat[7].word.is_empty()));
        let show_interpreter = sections
            .iter()
            .any(|(_, rows)| rows.iter().any(|(seat, _)| !seat[10].word.is_empty()));
        let show_shared = sections
            .iter()
            .any(|(_, rows)| rows.iter().any(|(seat, _)| !seat[11].word.is_empty()));
        let header = vec![
            sections[0].0.as_str(),
            "",
            "5H",
            "WEEK",
            "WEEK RESETS",
            "STATUS",
            if show_local { "LOCAL" } else { "" },
            if show_credits { "RC" } else { "" },
            if show_credits { "RC EXPIRES" } else { "" },
            "CREDITS",
            if show_interpreter { "INTERPRETER" } else { "" },
            if show_shared { "SHARED WITH" } else { "" },
            "CHECKED",
        ];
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
        // 1. Freshness header
        lines.push(format_freshness_header(accounts, now_ms, opts.stale));
        lines.push(String::new());

        // 2. Compact Pool Summary (1 line per provider)
        lines.push("Pool Summary".to_string());
        lines.extend(pool_summary_lines);
        lines.push(String::new());

        // 3. Actionable ⚠ Attention block (re-auth fixes, cooling pins, expiring resets, pending invites)
        let visible_invites: Vec<&Value> = if opts.active_only {
            Vec::new()
        } else {
            pending_invites
                .iter()
                .filter(|inv| {
                    invite_is_visible(inv, opts.provider_filter, &enrolled_keys, &enrolled_ids)
                })
                .collect()
        };

        let mut attention_lines: Vec<String> = Vec::new();
        if let Some(hint) = format_owned_reauth_hint(&owned_reauth) {
            for (idx, part) in hint.lines().enumerate() {
                if idx == 0 {
                    attention_lines.push(format!("  • {part}"));
                } else {
                    attention_lines.push(format!("    {}", part.trim_start()));
                }
            }
        }
        for (provider, label, deliberate_pin) in
            cooling_selections.iter().take(MAX_ATTENTION_COOLING_PINS)
        {
            let clean_label = redact_secrets(label, &[]).trim().to_string();
            let shown = if clean_label.is_empty() {
                "?".to_string()
            } else {
                truncate_display_field(&clean_label)
            };
            let exact_provider = match provider.as_str() {
                "codex" => Some(("codex", "pdd codex")),
                "claude" => Some(("claude", "pdd claude")),
                "agy" => Some(("agy", "pdd agy")),
                _ => None,
            };
            match (exact_provider, *deliberate_pin) {
                (Some((prov, wrapper_cmd)), true) => {
                    attention_lines.push(format!(
                        "  • Cooling seat \"{shown}\" is deliberately pinned; plain `{wrapper_cmd}` stays on it. Run `pdd accounts use` with a ready seat label to switch, or `pdd accounts next --provider {prov}` to clear the pin."
                    ));
                }
                (Some((prov, _)), false) => {
                    attention_lines.push(format!(
                        "  • Cooling seat \"{shown}\" is selected with auto-rotate off; run `pdd accounts next --provider {prov}` to switch to a ready seat."
                    ));
                }
                (None, true) => {
                    attention_lines.push(format!(
                        "  • Cooling seat \"{shown}\" is deliberately pinned; select a ready seat in pdd accounts status to switch."
                    ));
                }
                (None, false) => {
                    attention_lines.push(format!(
                        "  • Cooling seat \"{shown}\" is selected with auto-rotate off; select a ready seat in pdd accounts status to switch."
                    ));
                }
            }
        }
        if cooling_selections.len() > MAX_ATTENTION_COOLING_PINS {
            let extra = cooling_selections.len() - MAX_ATTENTION_COOLING_PINS;
            attention_lines.push(format!("  • +{extra} more cooling pins"));
        }
        let reset_summary = summarize_accounts_reset_status(accounts, now_ms);
        let expiry_alerts = reset_summary.expiry_alerts();
        for alert in expiry_alerts.iter().take(MAX_ATTENTION_EXPIRY_ALERTS) {
            let lbl = sanitize_status_text(alert.get("label").and_then(Value::as_str));
            let prov = sanitize_status_text(alert.get("provider").and_then(Value::as_str));
            let count = alert
                .get("available_count")
                .and_then(Value::as_i64)
                .unwrap_or(1);
            let exp_local = format_timestamp_with_tz_and_relative(
                alert.get("expires_at").and_then(Value::as_str),
                now_ms,
                opts.tz_name,
                opts.tz_overrides_ms,
                opts.now_offset_override,
            );
            let reset_word = if count == 1 {
                "1 saved reset".to_string()
            } else {
                format!("{count} saved resets")
            };
            // Look up the unsanitized raw label/provider from `accounts` (since `expiry_alerts`
            // already sanitizes display strings) so control-char mutated labels fall back cleanly
            // to `<label>` instead of suggesting a silently altered target name.
            let alert_id = alert
                .get("account_id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty() && s.trim() == *s);
            let alert_prov = alert
                .get("provider")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty());
            // Require that `account_id` is globally unique in `all_accounts` AND matches the
            // alert's provider/label so a sanitized malformed provider can never borrow another
            // seat's raw identity when two seats share an account_id.
            let matched_raw = match (alert_id, alert_prov) {
                (Some(aid), Some(ap)) => {
                    let mut id_matches = all_accounts
                        .iter()
                        .filter(|a| a.get("account_id").and_then(Value::as_str) == Some(aid));
                    match (id_matches.next(), id_matches.next()) {
                        (Some(only), None)
                            if only.get("provider").and_then(Value::as_str) == Some(ap)
                                && sanitize_status_text(
                                    only.get("label").and_then(Value::as_str),
                                ) == lbl =>
                        {
                            Some(only)
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            // Never fall back to pre-sanitized alert fields, never drop an invalid provider while
            // keeping a concrete label, and verify `(provider, label)` is unique across the full
            // unfiltered enrollment set so `--active` cannot mask a duplicate-label collision.
            let raw_lbl_opt = matched_raw.and_then(|a| a.get("label").and_then(Value::as_str));
            let raw_prov_opt = matched_raw.and_then(|a| a.get("provider").and_then(Value::as_str));
            let unique_target = match (alert_id, raw_prov_opt, raw_lbl_opt) {
                (Some(aid), Some(rp), Some(rl)) => {
                    let unique_pair = all_accounts
                        .iter()
                        .filter(|a| {
                            a.get("provider").and_then(Value::as_str) == Some(rp)
                                && a.get("label").and_then(Value::as_str) == Some(rl)
                        })
                        .count()
                        == 1;
                    let collides_with_other_id = all_accounts.iter().any(|a| {
                        a.get("account_id").and_then(Value::as_str) == Some(rl)
                            && a.get("account_id").and_then(Value::as_str) != Some(aid)
                    });
                    unique_pair && !collides_with_other_id
                }
                _ => false,
            };
            let reset_eligible_provider = matches!(raw_prov_opt, Some("codex" | "claude"));
            let reset_action = if unique_target && reset_eligible_provider {
                match (
                    safe_command_arg(raw_lbl_opt),
                    safe_command_arg(raw_prov_opt),
                ) {
                    (Some(quoted_lbl), Some(quoted_prov)) => {
                        format!(
                            "run pdd accounts reset {quoted_lbl} --provider {quoted_prov} --dry-run"
                        )
                    }
                    _ => "select an unambiguous seat in pdd accounts status before resetting"
                        .to_string(),
                }
            } else {
                "select an unambiguous seat in pdd accounts status before resetting".to_string()
            };
            let shown_lbl = truncate_display_field(&lbl);
            let shown_prov = truncate_display_field(&prov);
            attention_lines.push(redact_secrets(
                &format!(
                    "  • Expiring reset on \"{shown_lbl}\" ({shown_prov}): {reset_word}, expires {exp_local} — {reset_action}"
                ),
                &[],
            ));
        }
        if expiry_alerts.len() > MAX_ATTENTION_EXPIRY_ALERTS {
            let extra = expiry_alerts.len() - MAX_ATTENTION_EXPIRY_ALERTS;
            attention_lines.push(format!(
                "  • +{extra} more expiring resets — run pdd accounts status for full list"
            ));
        }
        for inv in visible_invites.iter().take(MAX_ATTENTION_PENDING_INVITES) {
            attention_lines.push(format_pending_invite_attention_line(inv, &invite_id_counts));
        }
        if visible_invites.len() > MAX_ATTENTION_PENDING_INVITES {
            let extra = visible_invites.len() - MAX_ATTENTION_PENDING_INVITES;
            attention_lines.push(format!("  • +{extra} more pending share invites"));
        }
        if !attention_lines.is_empty() {
            lines.push("⚠ Attention".to_string());
            lines.extend(attention_lines);
            lines.push(String::new());
        }

        // 4. Priority-sorted seat table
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
        lines.push(String::new());
        let legend = if show_credits {
            "● active (N) = running on this machine now   ◆ default/pinned = saved selection   % = quota left   RC = reset credits left   times are your time zone"
        } else {
            "● active (N) = running on this machine now   ◆ default/pinned = saved selection   % = quota left   times are your time zone"
        };
        lines.push(legend.to_string());
    }

    if accounts.is_empty() && !opts.active_only {
        let visible_invites: Vec<&Value> = pending_invites
            .iter()
            .filter(|inv| {
                invite_is_visible(inv, opts.provider_filter, &enrolled_keys, &enrolled_ids)
            })
            .collect();
        if !visible_invites.is_empty() {
            lines.push(String::new());
            lines.push("⚠ Attention".to_string());
            let total_invites = visible_invites.len();
            for inv in visible_invites
                .into_iter()
                .take(MAX_ATTENTION_PENDING_INVITES)
            {
                lines.push(format_pending_invite_attention_line(inv, &invite_id_counts));
            }
            if total_invites > MAX_ATTENTION_PENDING_INVITES {
                let extra = total_invites - MAX_ATTENTION_PENDING_INVITES;
                lines.push(format!("  • +{extra} more pending share invites"));
            }
        }
    }
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    use super::render_accounts_table;
    use serde_json::{json, Map, Value};
    use std::collections::{BTreeMap, BTreeSet};

    /// The row without its trailing `CHECKED` cell.
    fn before_checked(line: &str) -> &str {
        line.rsplit_once("  quota ")
            .map_or(line, |(head, _)| head)
            .trim_end()
    }

    fn seat(id: &str, state: &str) -> Value {
        json!({ "account_id": id, "label": id, "provider": "codex", "state": state })
    }

    /// Labels with a local badge (`● active` / `◆ default` / `◆ pinned`), in table order, plus all labels in table order.
    fn render(accounts: &[Value], last_leased: &str, live: &[&str]) -> (Vec<String>, Vec<String>) {
        let mut active = Map::new();
        active.insert("codex".to_string(), json!({ "account_id": last_leased }));
        let mut seats = BTreeMap::new();
        if !live.is_empty() {
            let ids: BTreeSet<String> = live.iter().map(|s| s.to_string()).collect();
            seats.insert("codex".to_string(), ids);
        }
        let out = render_accounts_table(accounts, &[], &active, &seats, 0, false);
        let rows: Vec<&str> = out.lines().filter(|l| l.starts_with("  seat-")).collect();
        let label = |l: &str| l[2..].split_whitespace().next().unwrap().to_string();
        (
            rows.iter()
                .filter(|l| {
                    l.contains("● active") || l.contains("◆ default") || l.contains("◆ pinned")
                })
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
    fn two_live_sessions_on_two_seats_and_saved_default_are_distinctly_labeled() {
        let accounts = [
            seat("seat-a", "ready"),
            seat("seat-b", "ready"),
            seat("seat-c", "ready"),
        ];
        let mut active = Map::new();
        active.insert("codex".to_string(), json!({ "account_id": "seat-c" }));
        let mut usage = BTreeMap::new();
        let mut codex_usage = BTreeMap::new();
        codex_usage.insert(
            "seat-a".to_string(),
            super::sessions::LiveSeatUsage {
                count: 2,
                pids: vec![101, 102],
                any_pinned: false,
            },
        );
        codex_usage.insert(
            "seat-b".to_string(),
            super::sessions::LiveSeatUsage {
                count: 1,
                pids: vec![103],
                any_pinned: true,
            },
        );
        usage.insert("codex".to_string(), codex_usage);
        let out =
            super::render_accounts_table_with_usage(&accounts, &[], &active, &usage, 0, false);
        assert!(out
            .lines()
            .any(|l| l.contains("seat-a") && l.contains("● active (2)")));
        assert!(out
            .lines()
            .any(|l| l.contains("seat-b") && l.contains("● active (1) · pinned")));
        assert!(out
            .lines()
            .any(|l| l.contains("seat-c") && l.contains("◆ default")));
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
                        false,
                    );
                    let group = output
                        .lines()
                        .find(|line| line.starts_with("    Gemini"))
                        .unwrap();
                    assert_eq!(
                        group.split_whitespace().collect::<Vec<_>>(),
                        ["Gemini", *expected, "92%", "—"]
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
        let output = render_accounts_table(&accounts, &[], &active, &BTreeMap::new(), 0, false);
        let seats: Vec<_> = output
            .lines()
            .filter_map(|line| line.get(2..)?.strip_prefix("seat-"))
            .map(|line| line.split_whitespace().next().unwrap())
            .collect();
        assert_eq!(seats, ["e", "b", "c", "a", "d"]);
        assert!(output
            .lines()
            .any(|line| line.starts_with("  seat-e") && line.contains("◆ default")));
        assert!(!output.lines().any(|line| line.starts_with("Antigravity:")));
    }

    #[test]
    fn ready_seats_sort_by_soonest_weekly_reset_then_weekly_left_and_group_fallback() {
        let accounts = [
            json!({
                "account_id": "seat-late-high", "label": "seat-late-high", "provider": "codex",
                "state": "ready", "weekly_used_percent": 0, "weekly_reset_at": "2026-12-15T12:00:00Z"
            }),
            json!({
                "account_id": "seat-no-reset", "label": "seat-no-reset", "provider": "codex",
                "state": "ready", "weekly_used_percent": 0
            }),
            json!({
                "account_id": "seat-soon-low", "label": "seat-soon-low", "provider": "codex",
                "state": "ready", "weekly_used_percent": 80, "weekly_reset_at": "2026-12-10T08:00:00Z"
            }),
            json!({
                "account_id": "seat-soon-high", "label": "seat-soon-high", "provider": "codex",
                "state": "ready", "weekly_used_percent": 20, "weekly_reset_at": "2026-12-10T08:00:00Z"
            }),
            json!({
                "account_id": "seat-marked", "label": "seat-marked", "provider": "codex",
                "state": "ready", "weekly_used_percent": 95, "weekly_reset_at": "2026-12-16T00:00:00Z"
            }),
        ];
        let (stars, order) = render(&accounts, "seat-marked", &[]);
        assert_eq!(stars, ["seat-marked"]);
        assert_eq!(
            order,
            [
                "seat-marked",
                "seat-soon-high",
                "seat-soon-low",
                "seat-late-high",
                "seat-no-reset",
            ]
        );

        // Antigravity falls back to the earliest group weekly reset_time when account-level weekly_reset_at is missing.
        let agy_accounts = [
            json!({
                "account_id": "agy-later", "label": "agy-later", "provider": "agy",
                "agy_quota_groups": [
                    { "name": "Gemini", "buckets": [
                        { "window": "weekly", "remaining_percent": 100, "reset_time": "2026-12-15T18:00:00Z" }
                    ] }
                ]
            }),
            json!({
                "account_id": "agy-sooner", "label": "agy-sooner", "provider": "agy",
                "agy_quota_groups": [
                    { "name": "Gemini", "buckets": [
                        { "window": "weekly", "remaining_percent": 60, "reset_time": "2026-12-15T06:00:00Z" }
                    ] },
                    { "name": "Claude", "buckets": [
                        { "window": "weekly", "remaining_percent": 50, "reset_time": "2026-12-14T23:00:00Z" }
                    ] }
                ]
            }),
            json!({
                "account_id": "agy-none", "label": "agy-none", "provider": "agy",
                "agy_quota_groups": [
                    { "name": "Gemini", "buckets": [
                        { "window": "weekly", "remaining_percent": 100 }
                    ] }
                ]
            }),
        ];
        let out =
            render_accounts_table(&agy_accounts, &[], &Map::new(), &BTreeMap::new(), 0, false);
        let agy_order: Vec<_> = out
            .lines()
            .filter_map(|l| l.strip_prefix("  agy-"))
            .map(|l| l.split_whitespace().next().unwrap())
            .collect();
        assert_eq!(agy_order, ["sooner", "later", "none"]);
    }

    #[test]
    fn footer_drops_footnotes_and_summaries_and_hints_only_owned_reauth_seats() {
        // Borrowed-only reauth_required seats emit ZERO re-sign-in footer hint and no (1) suffixes or provider summaries.
        let borrowed_only = [
            json!({
                "account_id": "b1", "label": "b1", "provider": "codex",
                "state": "reauth_required", "is_owner": false, "owner_login": "teammate"
            }),
            json!({
                "account_id": "b2", "label": "b2", "provider": "claude",
                "state": "cooling", "is_owner": false, "owner_login": "teammate"
            }),
        ];
        let out =
            render_accounts_table(&borrowed_only, &[], &Map::new(), &BTreeMap::new(), 0, false);
        let tail: Vec<&str> = out.lines().rev().take(2).collect();
        assert!(tail[0].starts_with("● active (N) = running on this machine now"));
        assert!(!out.contains("(1)"));
        assert!(!out.contains("Re-sign in"));
        assert!(out.contains("Pool Summary"));
        assert!(out.contains("  Codex: 1 seat · 0 ready · 1 reauth"));
        assert!(out
            .lines()
            .any(|l| l.contains("b1") && l.contains("sign in") && !l.contains("sign in (")));

        // Single owned reauth_required seat with shell-safe label gets a concrete copy-pasteable command.
        let one_owned = [
            json!({
                "account_id": "cx6", "label": "cx6", "provider": "codex",
                "state": "reauth_required", "is_owner": true
            }),
            json!({
                "account_id": "b1", "label": "b1", "provider": "codex",
                "state": "reauth_required", "is_owner": false, "owner_login": "teammate"
            }),
        ];
        let out = render_accounts_table(&one_owned, &[], &Map::new(), &BTreeMap::new(), 0, false);
        assert!(
            out.contains("⚠ Attention")
                && out.contains(
                    "Re-sign in your seat (cx6): pdd accounts add --provider codex --label cx6 --replace"
                ),
            "{out}"
        );
        assert!(!out.lines().last().unwrap().contains("b1"));

        // Multiple owned reauth_required seats in one provider use a single concise hint line.
        let two_owned = [
            json!({
                "account_id": "cx6", "label": "cx6", "provider": "codex",
                "state": "reauth_required", "is_owner": true
            }),
            json!({
                "account_id": "cx5", "label": "cx5", "provider": "codex",
                "state": "reauth_required", "is_owner": true
            }),
        ];
        let out = render_accounts_table(&two_owned, &[], &Map::new(), &BTreeMap::new(), 0, false);
        assert!(out.contains("Re-sign in your seats (cx6, cx5): select an unambiguous seat in pdd accounts status before replacing") && !out.contains("--label <label>") && !out.contains("add --provider codex --replace"), "{out}");

        // Single owned seat with an unsafe/secret label never substitutes it into --label and redacts secrets.
        let unsafe_owned = [json!({
            "account_id": "id-only", "label": "bad+label Authorization: Bearer ghp_SYNTHETIC_FIXTURE",
            "provider": "codex", "state": "reauth_required", "is_owner": true
        })];
        let out =
            render_accounts_table(&unsafe_owned, &[], &Map::new(), &BTreeMap::new(), 0, false);
        let hint = out.lines().find(|l| l.contains("Re-sign in")).unwrap();
        assert!(!hint.contains("SYNTHETIC_FIXTURE"));
        assert!(
            hint.ends_with("select an unambiguous seat in pdd accounts status before replacing")
                && !hint.contains("<label>"),
            "{hint}"
        );

        // Unsupported provider owned seat emits no pdd accounts add command.
        let unsupported = [json!({
            "account_id": "u1", "label": "u1", "provider": "custom",
            "state": "reauth_required", "is_owner": true
        })];
        let out = render_accounts_table(&unsupported, &[], &Map::new(), &BTreeMap::new(), 0, false);
        assert!(
            out.contains("Sign-in required for your seat (u1)."),
            "{out}"
        );
    }

    #[test]
    fn shared_with_column_renders_owned_recipients_only_and_hides_when_empty() {
        // Absent or borrowed-only shared_with hides the SHARED WITH column and never leaks other owners' shares.
        let borrowed_with_shares = [
            json!({
                "account_id": "mine", "label": "mine", "provider": "codex",
                "state": "ready", "is_owner": true, "shared_with": []
            }),
            json!({
                "account_id": "theirs", "label": "theirs", "provider": "codex",
                "state": "ready", "is_owner": false, "owner_login": "owner-a",
                "shared_with": ["secret-recipient", { "github_login": "other-user" }]
            }),
        ];
        let out = render_accounts_table(
            &borrowed_with_shares,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            0,
            false,
        );
        assert!(!out.contains("SHARED WITH"));
        assert!(!out.contains("secret-recipient"));
        assert!(!out.contains("other-user"));

        // Owned seats with string and object shared_with entries show the SHARED WITH column,
        // skip inactive entries, deduplicate case-insensitively, sanitize/redact, and cap at 3 +N.
        let owned_shared = [
            json!({
                "account_id": "s1", "label": "s1", "provider": "codex",
                "state": "ready", "is_owner": true,
                "shared_with": [
                    "alice",
                    { "github_login": "ALICE" },
                    { "login": "bob", "state": "active" },
                    { "target": "acme/eng" },
                    { "org": "pdd-org" },
                    { "github_login": "revoked-user", "state": "revoked" }
                ]
            }),
            json!({
                "account_id": "s2", "label": "s2", "provider": "codex",
                "state": "ready", "is_owner": true,
                "shared_with": [
                    "\x1b[31mcarol\x1b[0m\nAuthorization: Bearer ghp_SYNTHETIC_FIXTURE"
                ]
            }),
            json!({
                "account_id": "s3", "label": "s3", "provider": "codex",
                "state": "ready", "is_owner": false, "owner_login": "teammate",
                "shared_with": ["must-not-leak"]
            }),
        ];
        let compact =
            render_accounts_table(&owned_shared, &[], &Map::new(), &BTreeMap::new(), 0, false);
        assert!(compact
            .lines()
            .find(|l| l.starts_with("CODEX"))
            .unwrap()
            .contains("SHARED WITH"));
        let s1 = compact.lines().find(|l| l.contains("  s1")).unwrap();
        assert!(
            before_checked(s1).ends_with("alice, bob, acme/eng +1"),
            "{s1}"
        );
        assert!(!compact.contains("revoked-user"));
        assert!(!compact.contains("must-not-leak"));
        assert!(!compact.contains("SYNTHETIC_FIXTURE"));
        let s2 = compact.lines().find(|l| l.contains("  s2")).unwrap();
        assert!(s2.contains("carol Authorization=[redacted]"), "{s2}");
    }

    #[test]
    fn interpreter_column_renders_for_codex_only_without_footer_line() {
        let mixed = [
            json!({
                "account_id": "cx-on", "label": "cx-on", "provider": "codex",
                "state": "ready", "is_owner": true, "interpreter_enabled": true
            }),
            json!({
                "account_id": "cx-off", "label": "cx-off", "provider": "codex",
                "state": "ready", "is_owner": true, "interpreter_enabled": false
            }),
            json!({
                "account_id": "cl-1", "label": "cl-1", "provider": "claude",
                "state": "ready", "is_owner": true
            }),
            json!({
                "account_id": "ag-1", "label": "ag-1", "provider": "agy",
                "state": "ready", "is_owner": true,
                "agy_quota_groups": [
                    { "name": "Gemini Models", "buckets": [
                        { "window": "5h", "remaining_percent": 80 },
                        { "window": "weekly", "remaining_percent": 90 }
                    ] }
                ]
            }),
        ];
        let out = render_accounts_table(&mixed, &[], &Map::new(), &BTreeMap::new(), 0, false);
        let header = out.lines().find(|l| l.starts_with("CODEX")).unwrap();
        let rc_exp = header.find("RC EXPIRES").expect("RC EXPIRES header");
        let interp = header.find("INTERPRETER").expect("INTERPRETER header");
        assert!(interp > rc_exp);
        assert!(!out.contains("Prompt Interpreter on:"));
        assert!(!out.contains("Prompt Interpreter:"));
        assert!(!out.contains("Private Prompt Interpreter"));

        let cx_on = out.lines().find(|l| l.contains("cx-on")).unwrap();
        let cx_off = out.lines().find(|l| l.contains("cx-off")).unwrap();
        let cl_1 = out.lines().find(|l| l.contains("cl-1")).unwrap();
        let ag_1 = out.lines().find(|l| l.contains("ag-1")).unwrap();
        assert!(before_checked(cx_on).ends_with("  on"));
        assert!(before_checked(cx_off).ends_with("  off"));
        assert!(before_checked(cl_1).ends_with("ready"));
        assert!(before_checked(ag_1).ends_with("ready"));

        // Non-Codex tables (Claude / Antigravity only) omit the INTERPRETER column entirely.
        let non_codex =
            render_accounts_table(&mixed[2..], &[], &Map::new(), &BTreeMap::new(), 0, false);
        assert!(!non_codex.contains("INTERPRETER"));
    }

    #[test]
    fn cooling_seat_falls_back_to_cooling_until_when_weekly_reset_is_missing() {
        let cooling_iso = "2026-12-11T23:00:00Z";
        let expected_date = chrono::DateTime::from_timestamp_millis(
            crate::core::types::parse_iso_to_epoch_ms(cooling_iso).unwrap(),
        )
        .unwrap()
        .with_timezone(&chrono::Local)
        .format("%a %m/%d %H:%M")
        .to_string();

        let accounts = [
            json!({
                "account_id": "glt-claude",
                "label": "glt-claude",
                "provider": "claude",
                "state": "cooling",
                "is_owner": false,
                "owner_login": "gltanaka",
                "weekly_reset_at": null,
                "cooling_until": cooling_iso,
            }),
            json!({
                "account_id": "ready-no-reset",
                "label": "ready-no-reset",
                "provider": "claude",
                "state": "ready",
                "is_owner": true,
                "weekly_reset_at": null,
                "cooling_until": cooling_iso,
            }),
            json!({
                "account_id": "cooling-no-dates",
                "label": "cooling-no-dates",
                "provider": "claude",
                "state": "cooling",
                "is_owner": true,
                "weekly_reset_at": null,
                "cooling_until": null,
            }),
        ];

        let out = render_accounts_table(&accounts, &[], &Map::new(), &BTreeMap::new(), 0, false);
        let cooling_row = out.lines().find(|l| l.contains("glt-claude")).unwrap();
        assert!(
            cooling_row.contains(&expected_date),
            "cooling row should show cooling_until ({expected_date}), got: {cooling_row}"
        );
        assert!(
            before_checked(cooling_row).ends_with("cooling"),
            "{cooling_row}"
        );

        let ready_row = out.lines().find(|l| l.contains("ready-no-reset")).unwrap();
        assert!(
            !ready_row.contains(&expected_date),
            "ready row must not borrow cooling_until: {ready_row}"
        );

        let no_dates_row = out
            .lines()
            .find(|l| l.contains("cooling-no-dates"))
            .unwrap();
        assert!(
            no_dates_row.contains("—  cooling")
                || no_dates_row.contains("—                cooling"),
            "cooling row with no timestamps still shows dash: {no_dates_row}"
        );
    }

    #[test]
    fn cooling_until_takes_precedence_over_weekly_reset_for_flat_codex_and_claude_rows() {
        let fmt_iso = |iso: &str| {
            chrono::DateTime::from_timestamp_millis(
                crate::core::types::parse_iso_to_epoch_ms(iso).unwrap(),
            )
            .unwrap()
            .with_timezone(&chrono::Local)
            .format("%a %m/%d %H:%M")
            .to_string()
        };
        let cooling_iso = "2026-12-11T15:30:00Z";
        let weekly_iso = "2026-12-18T00:00:00Z";
        let cooling_str = fmt_iso(cooling_iso);
        let weekly_str = fmt_iso(weekly_iso);

        let accounts = [
            json!({
                "account_id": "cx-cool",
                "label": "cx-cool",
                "provider": "codex",
                "state": "cooling",
                "is_owner": true,
                "weekly_used_percent": 40.0,
                "weekly_reset_at": weekly_iso,
                "cooling_until": cooling_iso,
            }),
            json!({
                "account_id": "cl-cool",
                "label": "cl-cool",
                "provider": "claude",
                "state": "cooling",
                "is_owner": true,
                "weekly_used_percent": 30.0,
                "weekly_reset_at": weekly_iso,
                "cooling_until": cooling_iso,
            }),
            json!({
                "account_id": "cl-ready",
                "label": "cl-ready",
                "provider": "claude",
                "state": "ready",
                "is_owner": true,
                "weekly_used_percent": 30.0,
                "weekly_reset_at": weekly_iso,
                "cooling_until": cooling_iso,
            }),
        ];

        let out = render_accounts_table(&accounts, &[], &Map::new(), &BTreeMap::new(), 0, false);
        for label in ["cx-cool", "cl-cool"] {
            let row = out.lines().find(|l| l.contains(label)).unwrap();
            assert!(
                row.contains(&cooling_str),
                "{label} must display cooling_until ({cooling_str}), got: {row}"
            );
            assert!(
                !row.contains(&weekly_str),
                "{label} must not show weekly_reset_at ({weekly_str}) while cooling: {row}"
            );
        }
        let ready_row = out.lines().find(|l| l.contains("cl-ready")).unwrap();
        assert!(
            ready_row.contains(&weekly_str) && !ready_row.contains(&cooling_str),
            "ready seat must show weekly_reset_at ({weekly_str}), got: {ready_row}"
        );
    }

    #[test]
    fn grouped_antigravity_rows_show_per_group_and_account_level_cooldowns() {
        let fmt_ms = |ms: i64| {
            chrono::DateTime::from_timestamp_millis(ms)
                .unwrap()
                .with_timezone(&chrono::Local)
                .format("%a %m/%d %H:%M")
                .to_string()
        };
        let now_ms = crate::core::types::parse_iso_to_epoch_ms("2026-12-11T10:00:00Z").unwrap();
        let gem_cool_iso = "2026-12-11T14:00:00Z";
        let gem_cool_ms = crate::core::types::parse_iso_to_epoch_ms(gem_cool_iso).unwrap();
        let claude_cool_ms =
            crate::core::types::parse_iso_to_epoch_ms("2026-12-11T16:45:00Z").unwrap();
        let expired_cool_iso = "2026-12-11T08:00:00Z";
        let week_reset_iso = "2026-12-18T00:00:00Z";
        let week_reset_ms = crate::core::types::parse_iso_to_epoch_ms(week_reset_iso).unwrap();
        let acct_cool_iso = "2026-12-11T19:15:00Z";
        let acct_cool_ms = crate::core::types::parse_iso_to_epoch_ms(acct_cool_iso).unwrap();

        let accounts = [
            // (b) Grouped AGY seat with per-group cooling_until (ISO + numeric ms) and expired/ready siblings.
            json!({
                "account_id": "agy-per-group",
                "label": "agy-per-group",
                "provider": "agy",
                "state": "cooling",
                "is_owner": true,
                "cooling_until": acct_cool_iso,
                "agy_quota_groups": [
                    {
                        "name": "Gemini Models",
                        "state": "cooling",
                        "cooling_until": gem_cool_iso,
                        "buckets": [
                            { "window": "5h", "remaining_percent": 0 },
                            { "window": "weekly", "remaining_percent": 20, "reset_time": week_reset_iso }
                        ]
                    },
                    {
                        "name": "Claude and GPT models",
                        "cooling_until_ms": claude_cool_ms,
                        "buckets": [
                            { "window": "5h", "remaining_percent": 0 },
                            { "window": "weekly", "remaining_percent": 50, "reset_time": week_reset_iso }
                        ]
                    },
                    {
                        "name": "Expired Cooldown",
                        "cooling_until": expired_cool_iso,
                        "buckets": [
                            { "window": "weekly", "remaining_percent": 80, "reset_time": week_reset_iso }
                        ]
                    },
                    {
                        "name": "Ready Group",
                        "state": "ready",
                        "cooling_until": gem_cool_iso,
                        "buckets": [
                            { "window": "weekly", "remaining_percent": 90, "reset_time": week_reset_iso }
                        ]
                    }
                ]
            }),
            // (c) Grouped AGY seat in cooling state with ONLY account-level cooling_until (no per-group cooldown).
            json!({
                "account_id": "agy-acct-cool",
                "label": "agy-acct-cool",
                "provider": "agy",
                "state": "cooling",
                "is_owner": true,
                "cooling_until": acct_cool_iso,
                "agy_quota_groups": [
                    {
                        "name": "Gemini Models",
                        "buckets": [
                            { "window": "5h", "remaining_percent": 40 },
                            { "window": "weekly", "remaining_percent": 60, "reset_time": week_reset_iso }
                        ]
                    }
                ]
            }),
        ];

        let out =
            render_accounts_table(&accounts, &[], &Map::new(), &BTreeMap::new(), now_ms, false);
        let lines: Vec<&str> = out.lines().collect();

        let per_group_parent = lines.iter().find(|l| l.contains("agy-per-group")).unwrap();
        assert!(
            !per_group_parent.contains(&fmt_ms(acct_cool_ms)),
            "parent row stays clean when child groups carry their own cooldowns: {per_group_parent}"
        );

        let gem_row = lines.iter().find(|l| l.starts_with("    Gemini")).unwrap();
        assert!(
            gem_row.contains(&fmt_ms(gem_cool_ms)) && !gem_row.contains(&fmt_ms(week_reset_ms)),
            "Gemini child row must render per-group cooling_until over weekly reset: {gem_row}"
        );

        let claude_row = lines
            .iter()
            .find(|l| l.starts_with("    Claude/GPT"))
            .unwrap();
        assert!(
            claude_row.contains(&fmt_ms(claude_cool_ms))
                && !claude_row.contains(&fmt_ms(week_reset_ms)),
            "Claude/GPT child row must render numeric cooling_until_ms over weekly reset: {claude_row}"
        );

        let expired_row = lines
            .iter()
            .find(|l| l.starts_with("    Expired Cooldown"))
            .unwrap();
        assert!(
            expired_row.contains(&fmt_ms(week_reset_ms)),
            "expired per-group cooling_until must fall back to weekly reset: {expired_row}"
        );

        let ready_group_row = lines
            .iter()
            .find(|l| l.starts_with("    Ready Group"))
            .unwrap();
        assert!(
            ready_group_row.contains(&fmt_ms(week_reset_ms))
                && !ready_group_row.contains(&fmt_ms(gem_cool_ms)),
            "ready child group must ignore stale cooling_until: {ready_group_row}"
        );

        let acct_cool_parent = lines.iter().find(|l| l.contains("agy-acct-cool")).unwrap();
        assert!(
            acct_cool_parent.contains(&fmt_ms(acct_cool_ms)),
            "cooling grouped parent with no per-group cooldown must display account-level cooling_until ({}): {acct_cool_parent}",
            fmt_ms(acct_cool_ms)
        );
    }

    #[test]
    fn cooling_seat_selected_with_auto_rotate_off_is_marked_and_hinted() {
        let accounts = [seat("seat-a", "cooling"), seat("seat-b", "ready")];
        let mut active = Map::new();
        active.insert(
            "codex".to_string(),
            json!({ "account_id": "seat-a", "auto_rotate": false }),
        );
        let out = render_accounts_table(&accounts, &[], &active, &BTreeMap::new(), 0, false);
        assert!(out
            .lines()
            .any(|l| l.starts_with("  seat-a") && l.contains("◆ pinned")));
        assert!(out.contains("Cooling seat \"seat-a\" is selected with auto-rotate off"));
        assert!(out.contains("pdd accounts next --provider codex"));

        let mut pinned = Map::new();
        pinned.insert(
            "codex".to_string(),
            json!({ "account_id": "seat-a", "auto_rotate": false, "pinned_while_cooling": true }),
        );
        let out = render_accounts_table(&accounts, &[], &pinned, &BTreeMap::new(), 0, false);
        assert!(out.contains("Cooling seat \"seat-a\" is deliberately pinned"));
        assert!(
            out.contains("Run `pdd accounts use` with a ready seat label to switch")
                && !out.contains("<seat>"),
            "{out}"
        );

        for auto_rotate in [Some(true), None] {
            let mut rotating = Map::new();
            rotating.insert(
                "codex".to_string(),
                json!({ "account_id": "seat-a", "auto_rotate": auto_rotate }),
            );
            let out = render_accounts_table(&accounts, &[], &rotating, &BTreeMap::new(), 0, false);
            assert!(
                !out.lines().any(|l| l.starts_with("  seat-a")
                    && (l.contains("◆ pinned") || l.contains("◆ default"))),
                "{auto_rotate:?}"
            );
            assert!(!out.contains("Cooling seat"), "{auto_rotate:?}");
        }
    }

    #[test]
    fn extra_credits_indicator_shows_balance_to_owner_and_teammates() {
        let owner_active = json!({
            "account_id": "cx-own",
            "label": "cx-own",
            "provider": "codex",
            "state": "cooling",
            "is_owner": true,
            "funding_mode": "paid_active",
            "overage_credits": { "enabled": true, "balance": 42.5 },
            "paid_credits_policy": { "enabled": true }
        });
        let borrower_eligible = json!({
            "account_id": "cx-shared",
            "label": "cx-shared",
            "provider": "codex",
            "state": "ready",
            "is_owner": false,
            "owner_login": "teammate",
            "funding_mode": "paid_eligible",
            "overage_credits": { "enabled": true, "balance": 99.99 },
            "paid_credits_policy": { "enabled": true }
        });
        let borrower_off = json!({
            "account_id": "cx-off",
            "label": "cx-off",
            "provider": "codex",
            "state": "cooling",
            "is_owner": false,
            "owner_login": "teammate",
            "overage_credits": { "enabled": true, "balance": 46343.53 },
            "paid_credits_policy": { "enabled": false }
        });
        let borrower_blocked = json!({
            "account_id": "cx-blocked",
            "label": "cx-blocked",
            "provider": "codex",
            "state": "cooling",
            "is_owner": false,
            "owner_login": "teammate",
            "funding_mode": "paid_blocked",
            "overage_credits": { "enabled": true, "balance": 4.5 },
            "paid_credits_policy": { "enabled": true }
        });
        let no_credits = json!({
            "account_id": "cx-none",
            "label": "cx-none",
            "provider": "codex",
            "state": "cooling",
            "is_owner": true,
            "funding_mode": "paid_blocked",
            "overage_credits": { "enabled": false, "balance": 0 },
            "paid_credits_policy": { "enabled": true }
        });
        let provider_off = json!({
            "account_id": "cx-provider-off",
            "label": "cx-provider-off",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "funding_mode": "included",
            "overage_credits": { "enabled": false, "balance": 12.5 },
            "paid_credits_policy": { "enabled": true }
        });
        let unlimited = json!({
            "account_id": "cx-unlimited",
            "label": "cx-unlimited",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "funding_mode": "paid_eligible",
            "overage_credits": { "enabled": true, "unlimited": true },
            "paid_credits_policy": { "enabled": true }
        });
        let claude_plain = json!({
            "account_id": "cl-plain",
            "label": "cl-plain",
            "provider": "claude",
            "state": "ready",
            "is_owner": true
        });
        let out = render_accounts_table(
            &[
                owner_active,
                borrower_eligible,
                borrower_off,
                borrower_blocked,
                no_credits,
                provider_off,
                unlimited,
                claude_plain,
            ],
            &[],
            &Map::new(),
            &BTreeMap::new(),
            0,
            false,
        );
        let line = |label: &str| out.lines().find(|l| l.contains(label)).unwrap().to_string();
        assert!(
            out.lines()
                .find(|l| l.starts_with("CODEX"))
                .unwrap()
                .contains("CREDITS"),
            "out={out}"
        );
        // STATUS shows only the seat state; on/off/blocked lives in `policy` and `why`.
        assert!(
            !out.contains("(credits"),
            "no credit state in STATUS: {out}"
        );
        assert!(
            !out.contains("extra-credits ("),
            "no amount in STATUS: {out}"
        );
        assert!(line("cx-own").contains("extra-credits"), "in use: {out}");
        assert!(line("cx-own").contains("42.50"), "out={out}");
        assert!(line("cx-shared").contains("99.99"), "out={out}");
        assert!(line("cx-off").contains("46343.53"), "out={out}");
        assert!(line("cx-blocked").contains("4.50"), "out={out}");
        assert!(line("cx-provider-off").contains("12.50"), "out={out}");
        assert!(line("cx-unlimited").contains("unlimited"), "out={out}");
        // A Claude seat without a balance has an empty CREDITS cell.
        assert!(
            before_checked(&line("cl-plain")).ends_with("ready"),
            "out={out}"
        );
    }

    #[test]
    fn checked_column_shows_quota_and_sign_in_ages_with_old_markers() {
        let now = crate::core::types::parse_iso_to_epoch_ms("2026-12-12T12:00:00Z").unwrap();
        let accounts = vec![
            json!({
                "account_id": "maya-agy", "label": "maya-agy", "provider": "agy",
                "state": "cooling", "is_owner": true,
                "quota_as_of": "2026-12-12T11:40:00Z",
                "last_refresh_at": "2026-12-12T10:00:00Z",
                "access_token_expires_at": "2026-12-12T11:00:00Z",
            }),
            json!({
                "account_id": "fresh", "label": "fresh", "provider": "agy",
                "state": "ready", "is_owner": true,
                "quota_as_of": "2026-12-12T11:57:00Z",
                "last_refresh_at": "2026-12-12T10:00:00Z",
                "access_token_expires_at": "2026-12-12T13:00:00Z",
            }),
            json!({
                "account_id": "blank", "label": "blank", "provider": "agy",
                "state": "ready", "is_owner": true,
            }),
        ];
        let out = render_accounts_table(&accounts, &[], &Map::new(), &BTreeMap::new(), now, false);
        let header = out.lines().find(|l| l.starts_with("ANTIGRAVITY")).unwrap();
        assert!(header.ends_with("  CHECKED"), "{header}");
        let line = |label: &str| {
            out.lines()
                .find(|l| l.starts_with(&format!("  {label}")))
                .unwrap()
        };
        for (label, status, checked) in [
            ("maya-agy", "cooling", "quota 20m old · sign-in 2h old"),
            ("fresh", "ready", "quota 3m · sign-in 2h"),
            ("blank", "ready", "quota unknown · sign-in unknown"),
        ] {
            let row = line(label);
            assert!(row.ends_with(&format!("  {checked}")), "{out}");
            assert!(before_checked(row).ends_with(status), "{out}");
        }
        // The STATUS word stays the Cloud state; only the CHECKED cell turns yellow.
        let colored =
            render_accounts_table(&accounts, &[], &Map::new(), &BTreeMap::new(), now, true);
        assert!(colored.contains("\x1b[33mquota 20m old · sign-in 2h old\x1b[0m"));
        assert!(colored.contains("quota 3m · sign-in 2h"));
        assert!(!colored.contains("\x1b[33mquota 3m"));
        assert!(!out.contains("stale"));
    }

    #[test]
    fn overview_scales_to_large_pool_with_capped_active_summary_attention_and_filters() {
        use super::sessions::LiveSeatUsage;
        use super::{render_accounts_overview, OverviewRenderOptions};

        let now = crate::core::types::parse_iso_to_epoch_ms("2026-12-14T12:00:00Z").unwrap();
        let mut accounts = Vec::new();
        for i in 1..=40 {
            let state = if i <= 32 {
                "ready"
            } else if i <= 37 {
                "cooling"
            } else if i <= 39 {
                "paused"
            } else {
                "reauth_required"
            };
            let mut acc = json!({
                "account_id": format!("acc_cx_{i}"),
                "label": format!("cx{i}"),
                "provider": "codex",
                "state": state,
                "is_owner": true,
                "quota_checked_at": "2026-12-14T11:57:00Z",
                "five_hour_used_percent": 10,
                "weekly_used_percent": 20,
                "weekly_reset_at": format!("2026-12-{:02}T12:00:00Z", 15 + (i % 10)),
            });
            if i == 1 {
                acc["reset_credits_available"] = json!(2);
                acc["next_reset_credit_expires_at"] = json!("2026-12-14T14:00:00Z");
            } else if i == 4 {
                acc["reset_credits_available"] = json!(1);
            }
            accounts.push(acc);
        }
        accounts.push(json!({
            "account_id": "acc_cl_1",
            "label": "cl-one",
            "provider": "claude",
            "state": "ready",
            "is_owner": true,
            "quota_checked_at": "2026-12-14T11:57:00Z",
        }));

        let invites = vec![json!({
            "invite_id": "inv_team_42",
            "label": "team-cx",
            "provider": "codex",
            "owner_login": "alex"
        })];
        let mut live_codex = BTreeMap::new();
        for id in ["acc_cx_1", "acc_cx_4", "acc_cx_7", "acc_cx_9"] {
            live_codex.insert(
                id.to_string(),
                LiveSeatUsage {
                    count: 1,
                    pids: vec![100],
                    any_pinned: false,
                },
            );
        }
        let mut live_usage = BTreeMap::new();
        live_usage.insert("codex".to_string(), live_codex);

        let full = render_accounts_overview(
            &accounts,
            &invites,
            &Map::new(),
            &live_usage,
            now,
            false,
            &OverviewRenderOptions::default(),
        );
        assert!(
            full.starts_with("Cached (3m ago) — run pdd accounts --fresh for live check"),
            "{full}"
        );
        assert!(full.contains("Pool Summary"), "{full}");
        assert!(
            full.contains(
                "  Codex: 40 seats · 32 ready · 5 cooling · 1 reauth · 2 paused · 4 active ("
            ),
            "{full}"
        );
        assert!(
            full.contains("+1)"),
            "active panes should cap at 3 +1: {full}"
        );
        assert!(full.contains("3 saved resets"), "{full}");
        assert!(full.contains("  Claude: 1 seat · 1 ready"), "{full}");
        assert!(full.contains("⚠ Attention"), "{full}");
        assert!(full.contains("Re-sign in your seat (cx40)"), "{full}");
        assert!(
            full.contains(r#"Expiring reset on "cx1" (codex)"#),
            "{full}"
        );
        assert!(full.contains("inv_team_42"), "{full}");

        let claude_only = render_accounts_overview(
            &accounts,
            &invites,
            &Map::new(),
            &live_usage,
            now,
            false,
            &OverviewRenderOptions {
                stale: false,
                provider_filter: Some("claude"),
                active_only: false,
                ..Default::default()
            },
        );
        assert!(claude_only.contains("cl-one"), "{claude_only}");
        assert!(!claude_only.contains("cx1"), "{claude_only}");
        assert!(!claude_only.contains("inv_team_42"), "{claude_only}");

        let active_only = render_accounts_overview(
            &accounts,
            &invites,
            &Map::new(),
            &live_usage,
            now,
            false,
            &OverviewRenderOptions {
                stale: false,
                provider_filter: None,
                active_only: true,
                ..Default::default()
            },
        );
        assert!(active_only.contains("cx1"), "{active_only}");
        assert!(active_only.contains("cx9"), "{active_only}");
        assert!(!active_only.contains("  cx2 "), "{active_only}");
        assert!(!active_only.contains("cl-one"), "{active_only}");
    }

    #[test]
    fn overview_sorts_shuffled_seats_by_priority_order() {
        let now_ms = crate::core::types::parse_iso_to_epoch_ms("2026-12-28T10:00:00Z").unwrap();
        // Deliberately scrambled input covering every state and rank tier.
        let accounts = vec![
            json!({ "account_id": "id_reauth", "label": "seat-reauth", "provider": "codex", "state": "reauth_required", "is_owner": true }),
            json!({ "account_id": "id_paused", "label": "seat-paused", "provider": "codex", "state": "paused", "is_owner": true }),
            json!({ "account_id": "id_draining", "label": "seat-draining", "provider": "codex", "state": "draining", "is_owner": true }),
            json!({ "account_id": "id_cool_late", "label": "seat-cool-late", "provider": "codex", "state": "cooling", "cooling_until": "2026-12-28T15:00:00Z", "is_owner": true }),
            json!({ "account_id": "id_ready_late", "label": "seat-ready-late", "provider": "codex", "state": "ready", "weekly_used_percent": 10, "weekly_reset_at": "2027-01-05T00:00:00Z", "is_owner": true }),
            json!({ "account_id": "id_ready_low", "label": "seat-ready-low", "provider": "codex", "state": "ready", "weekly_used_percent": 60, "weekly_reset_at": "2027-01-01T00:00:00Z", "is_owner": true }),
            json!({ "account_id": "id_cool_early", "label": "seat-cool-early", "provider": "codex", "state": "cooling", "cooling_until": "2026-12-28T11:00:00Z", "is_owner": true }),
            json!({ "account_id": "id_pinned", "label": "seat-pinned", "provider": "codex", "state": "ready", "weekly_used_percent": 80, "weekly_reset_at": "2027-01-10T00:00:00Z", "is_owner": true }),
            json!({ "account_id": "id_ready_best", "label": "seat-ready-best", "provider": "codex", "state": "ready", "weekly_used_percent": 20, "weekly_reset_at": "2027-01-01T00:00:00Z", "is_owner": true }),
            json!({ "account_id": "id_active", "label": "seat-active", "provider": "codex", "state": "cooling", "cooling_until": "2026-12-28T20:00:00Z", "is_owner": true }),
        ];
        let mut live_usage: BTreeMap<String, BTreeMap<String, super::LiveSeatUsage>> =
            BTreeMap::new();
        live_usage.entry("codex".to_string()).or_default().insert(
            "id_active".to_string(),
            super::LiveSeatUsage {
                count: 1,
                pids: vec![4242],
                any_pinned: false,
            },
        );
        let mut active_map = Map::new();
        active_map.insert(
            "codex".to_string(),
            json!({ "account_id": "id_pinned", "label": "seat-pinned", "provider": "codex" }),
        );
        let out = super::render_accounts_overview(
            &accounts,
            &[],
            &active_map,
            &live_usage,
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        let expected_order = [
            "seat-active",
            "seat-pinned",
            "seat-ready-best",
            "seat-ready-low",
            "seat-ready-late",
            "seat-cool-early",
            "seat-cool-late",
            "seat-draining",
            "seat-paused",
            "seat-reauth",
        ];
        let table_start = out.find("CODEX").expect("CODEX table header");
        let table = &out[table_start..];
        let positions: Vec<usize> = expected_order
            .iter()
            .map(|lbl| {
                table
                    .find(lbl)
                    .unwrap_or_else(|| panic!("missing {lbl} in\n{table}"))
            })
            .collect();
        for pair in positions.windows(2) {
            assert!(
                pair[0] < pair[1],
                "expected strict priority ordering {expected_order:?}, got positions {positions:?} in\n{table}"
            );
        }
    }

    #[test]
    fn overview_sanitizes_hostile_attention_reset_and_invite_fields_and_caps_large_attention() {
        let now_ms = crate::core::types::parse_iso_to_epoch_ms("2026-12-28T10:00:00Z").unwrap();
        let mut accounts = Vec::new();
        for i in 1..=12 {
            // Seat 1 has safe spaces & apostrophe (must be shell-quoted verbatim with full fidelity).
            // Seat 2 has CR/LF injection (must fall back to <label> placeholder, never mutated ID).
            let (label, expiry) = match i {
                1 => ("my 'seat' prod".to_string(), "2026-12-28T11:00:00Z"),
                2 => ("bad\r\ninjected".to_string(), "2026-12-28T12:00:00Z"),
                _ => (format!("cx-{i}"), "2026-12-28T16:00:00Z"),
            };
            accounts.push(json!({
                "account_id": format!("acc_cx_{i}"),
                "label": label,
                "provider": "codex",
                "state": "ready",
                "is_owner": true,
                "quota_checked_at": "2026-12-28T09:57:00Z",
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": expiry
            }));
        }
        let mut invites = Vec::new();
        for i in 1..=8 {
            // Invite 1: safe ID with spaces/apostrophe -> quoted verbatim.
            // Invite 2: newline-mutated ID -> safe placeholder <invite-id> (never altered ID).
            // Invite 3: shares account_id "acc_cx_1" with enrolled Codex seat, but is for Claude
            //           -> must remain visible (provider-qualified dedup!).
            let (inv_id, lbl, prov, owner, acc_id) = match i {
                1 => (
                    "inv 'one' team".to_string(),
                    "team 'lbl'\r\n\x1b[31m".to_string(),
                    "codex",
                    "owner\nfake".to_string(),
                    None,
                ),
                2 => (
                    "inv $(rm -rf)\nline2".to_string(),
                    "guest-2".to_string(),
                    "codex",
                    "owner-2".to_string(),
                    None,
                ),
                3 => (
                    "inv-claude-same-id".to_string(),
                    "claude-seat".to_string(),
                    "claude",
                    "owner-3".to_string(),
                    Some("acc_cx_1"),
                ),
                _ => (
                    format!("inv-{i}"),
                    format!("guest-{i}"),
                    "codex",
                    format!("owner-{i}"),
                    None,
                ),
            };
            let mut inv = json!({
                "invite_id": inv_id,
                "label": lbl,
                "provider": prov,
                "owner_login": owner
            });
            if let Some(aid) = acc_id {
                inv["account_id"] = json!(aid);
            }
            invites.push(inv);
        }
        let out = super::render_accounts_overview(
            &accounts,
            &invites,
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            out.contains("+7 more expiring resets"),
            "expected capped expiry alerts in:\n{out}"
        );
        assert!(
            out.contains("+3 more pending share invites"),
            "expected capped pending invites in:\n{out}"
        );
        assert!(!out.contains("\x1b["), "raw ANSI leaked:\n{out}");
        let reset_lines: Vec<&str> = out
            .lines()
            .filter(|l| l.contains("Expiring reset on"))
            .collect();
        assert_eq!(
            reset_lines.len(),
            5,
            "expected 5 capped reset lines:\n{out}"
        );
        assert!(
            reset_lines[0]
                .contains("select an unambiguous seat in pdd accounts status before resetting")
                && !reset_lines[0].contains("pdd accounts reset "),
            "spaces/apostrophes require shell-dependent quoting and must suppress executable reset: {}",
            reset_lines[0]
        );
        assert!(
            reset_lines[2].contains("run pdd accounts reset cx-10 --provider codex --dry-run"),
            "clean portable bare label must emit runnable dry-run: {}",
            reset_lines[2]
        );
        assert!(
            reset_lines[1]
                .contains("select an unambiguous seat in pdd accounts status before resetting")
                && !reset_lines[1].contains("pdd accounts reset ")
                && !reset_lines[1].contains('<')
                && !reset_lines[1].contains('>'),
            "unsanitizable label must suppress executable reset command and avoid shell redirection: {}",
            reset_lines[1]
        );
        let invite_lines: Vec<&str> = out
            .lines()
            .filter(|l| l.contains("Pending share invite"))
            .collect();
        assert_eq!(
            invite_lines.len(),
            5,
            "expected 5 capped invite lines:\n{out}"
        );
        assert!(
            invite_lines[0].contains("inspect invite in pdd accounts --json before accepting")
                && !invite_lines[0].contains("pdd accounts accept "),
            "spaces/apostrophes require shell-dependent quoting and must suppress executable accept: {}",
            invite_lines[0]
        );
        assert!(
            invite_lines[2].contains("accept: pdd accounts accept inv-claude-same-id"),
            "clean portable bare invite_id must emit runnable accept: {}",
            invite_lines[2]
        );
        assert!(
            invite_lines[1].contains("inspect invite in pdd accounts --json before accepting")
                && !invite_lines[1].contains("pdd accounts accept ")
                && !invite_lines[1].contains('<')
                && !invite_lines[1].contains('>'),
            "newline-mutated invite id must suppress executable accept command and avoid shell redirection: {}",
            invite_lines[1]
        );
        // Trailing newline or leading whitespace must NOT be trimmed silently into a different ID.
        assert_eq!(super::safe_command_arg(Some("inv-42\n")), None);
        assert_eq!(super::safe_command_arg(Some(" inv-42")), None);
        assert_eq!(
            super::safe_command_arg(Some("inv-42")),
            Some("inv-42".to_string())
        );
        assert_eq!(super::safe_command_arg(Some("--help")), None);

        // Whitespace-padded enrolled provider (" codex ") must NOT suppress a valid "codex" invite,
        // and duplicate (provider, label) seats must emit `<label>` placeholder for reset dry-run.
        let edge_accounts = vec![
            json!({
                "account_id": "acc_shared_id",
                "label": "dup-label",
                "provider": " codex ",
                "state": "ready",
                "is_owner": true
            }),
            json!({
                "account_id": "acc_dup_1",
                "label": "dup-label",
                "provider": "codex",
                "state": "ready",
                "is_owner": true,
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": "2026-12-28T11:00:00Z"
            }),
            json!({
                "account_id": "acc_dup_2",
                "label": "dup-label",
                "provider": "codex",
                "state": "ready",
                "is_owner": true
            }),
        ];
        let edge_invites = vec![json!({
            "invite_id": "inv-legit-codex",
            "account_id": "acc_shared_id",
            "label": "real-codex",
            "provider": "codex",
            "owner_login": "owner-a"
        })];
        let edge_out = super::render_accounts_overview(
            &edge_accounts,
            &edge_invites,
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions {
                stale: false,
                provider_filter: Some("codex"),
                active_only: false,
                ..Default::default()
            },
        );
        assert!(
            edge_out.contains("inv-legit-codex"),
            "malformed ' codex ' seat must not hide legitimate codex invite:\n{edge_out}"
        );
        assert!(
            edge_out.contains("select an unambiguous seat in pdd accounts status before resetting")
                && !edge_out.contains("pdd accounts reset dup-label")
                && !edge_out.contains("pdd accounts reset <label>"),
            "duplicate (provider, label) must suppress executable reset command:\n{edge_out}"
        );

        // Malformed provider ("codex\n") sanitizing to "codex" sharing account_id with another
        // codex seat must NEVER borrow the other seat's label for the reset dry-run command.
        let collision_accounts = vec![
            json!({
                "account_id": "acc_collide",
                "label": "innocent-seat",
                "provider": "codex",
                "state": "ready",
                "is_owner": true
            }),
            json!({
                "account_id": "acc_collide",
                "label": "expiring-seat",
                "provider": "codex\n",
                "state": "ready",
                "is_owner": true,
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": "2026-12-28T11:00:00Z"
            }),
        ];
        let collision_out = super::render_accounts_overview(
            &collision_accounts,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            collision_out
                .contains("select an unambiguous seat in pdd accounts status before resetting")
                && !collision_out.contains("pdd accounts reset innocent-seat")
                && !collision_out.contains("pdd accounts reset <label>"),
            "sanitized provider collision must suppress executable reset command, never borrow wrong seat:\n{collision_out}"
        );

        // Legacy omitted-provider invite suppresses matching enrolled account_id, whereas
        // malformed provider values (null, empty string, integer) are NOT suppressed by ID alone.
        let mut ek = BTreeSet::new();
        ek.insert(("codex".to_string(), "acc_1".to_string()));
        let mut ei = BTreeSet::new();
        ei.insert("acc_1".to_string());
        assert!(!super::invite_is_visible(
            &json!({ "invite_id": "i1", "account_id": "acc_1" }),
            None,
            &ek,
            &ei,
        ));
        for bad_prov in [Value::Null, json!(""), json!(42)] {
            assert!(
                super::invite_is_visible(
                    &json!({ "invite_id": "i2", "account_id": "acc_1", "provider": bad_prov }),
                    None,
                    &ek,
                    &ei,
                ),
                "malformed provider {bad_prov} must not trigger omitted-provider dedup"
            );
        }
        assert!(
            invite_lines
                .iter()
                .any(|l| l.contains("inv-claude-same-id")),
            "Claude invite sharing an enrolled Codex account_id must remain visible:\n{out}"
        );

        // Duplicate seat labels across 4 distinct active account IDs still report `+1` overflow,
        // and per-timestamp `tz_overrides_ms` renders PDT and PST deterministically in one overview.
        let dst_now = crate::core::types::parse_iso_to_epoch_ms("2026-11-01T07:00:00Z").unwrap();
        let pdt_iso = "2026-11-01T08:30:00Z";
        let pst_iso = "2026-11-01T10:30:00Z";
        let pdt_ms = crate::core::types::parse_iso_to_epoch_ms(pdt_iso).unwrap();
        let pst_ms = crate::core::types::parse_iso_to_epoch_ms(pst_iso).unwrap();
        let mut tz_map = BTreeMap::new();
        tz_map.insert(pdt_ms, (-7 * 3600, "PDT".to_string()));
        tz_map.insert(pst_ms, (-8 * 3600, "PST".to_string()));
        let dup_active_accounts = vec![
            json!({ "account_id": "id_w1", "label": "work", "provider": "codex", "state": "ready", "is_owner": true, "reset_credits_available": 1, "next_reset_credit_expires_at": pdt_iso }),
            json!({ "account_id": "id_w2", "label": "work", "provider": "codex", "state": "ready", "is_owner": true, "reset_credits_available": 1, "next_reset_credit_expires_at": pst_iso }),
            json!({ "account_id": "id_h", "label": "home", "provider": "codex", "state": "ready", "is_owner": true }),
            json!({ "account_id": "id_t", "label": "team", "provider": "codex", "state": "ready", "is_owner": true }),
        ];
        let mut dup_live: BTreeMap<String, BTreeMap<String, super::LiveSeatUsage>> =
            BTreeMap::new();
        for id in ["id_w1", "id_w2", "id_h", "id_t"] {
            dup_live.entry("codex".to_string()).or_default().insert(
                id.to_string(),
                super::LiveSeatUsage {
                    count: 1,
                    pids: vec![1234],
                    any_pinned: false,
                },
            );
        }
        let dst_out = super::render_accounts_overview(
            &dup_active_accounts,
            &[],
            &Map::new(),
            &dup_live,
            dst_now,
            false,
            &super::OverviewRenderOptions {
                tz_name: Some("America/Los_Angeles"),
                tz_overrides_ms: Some(&tz_map),
                now_offset_override: Some(-7 * 3600),
                ..Default::default()
            },
        );
        assert!(
            dst_out.contains("4 active (work, work, home +1)"),
            "4 distinct active account IDs with duplicate label must still report +1 overflow:\n{dst_out}"
        );
        assert!(
            dst_out.contains("1:30 AM PDT") && dst_out.contains("2:30 AM PST"),
            "cross-DST overview must render both PDT and PST deterministically:\n{dst_out}"
        );

        // Duplicate same-provider label hidden by `--active` must NEVER emit `--label work --replace`
        // or shell-redirection `<label>`, and duplicate (provider, account_id) rows must not double-count active panes.
        let hidden_dup_accounts = vec![
            json!({
                "account_id": "acc_work_1",
                "label": "work",
                "provider": "codex",
                "state": "reauth_required",
                "is_owner": true
            }),
            json!({
                "account_id": "acc_work_2",
                "label": "work",
                "provider": "codex",
                "state": "ready",
                "is_owner": true
            }),
        ];
        let mut active_work_1: BTreeMap<String, BTreeMap<String, super::LiveSeatUsage>> =
            BTreeMap::new();
        active_work_1
            .entry("codex".to_string())
            .or_default()
            .insert(
                "acc_work_1".to_string(),
                super::LiveSeatUsage {
                    count: 1,
                    pids: vec![4242],
                    any_pinned: false,
                },
            );
        let active_dup_out = super::render_accounts_overview(
            &hidden_dup_accounts,
            &[],
            &Map::new(),
            &active_work_1,
            now_ms,
            false,
            &super::OverviewRenderOptions {
                active_only: true,
                ..Default::default()
            },
        );
        assert!(
            active_dup_out
                .contains("select an unambiguous seat in pdd accounts status before replacing")
                && !active_dup_out.contains("--label work --replace")
                && !active_dup_out.contains("--label <label>"),
            "hidden duplicate label under --active must suppress concrete reauth target:\n{active_dup_out}"
        );

        let dup_id_rows = vec![
            json!({
                "account_id": "acc_same_id",
                "label": "dup-row",
                "provider": "codex",
                "state": "ready",
                "is_owner": true,
                "reset_credits_available": 2
            }),
            json!({
                "account_id": "acc_same_id",
                "label": "dup-row",
                "provider": "codex",
                "state": "ready",
                "is_owner": true,
                "reset_credits_available": 2
            }),
        ];
        let mut same_id_live: BTreeMap<String, BTreeMap<String, super::LiveSeatUsage>> =
            BTreeMap::new();
        same_id_live.entry("codex".to_string()).or_default().insert(
            "acc_same_id".to_string(),
            super::LiveSeatUsage {
                count: 1,
                pids: vec![5151],
                any_pinned: false,
            },
        );
        let dup_id_out = super::render_accounts_overview(
            &dup_id_rows,
            &[],
            &Map::new(),
            &same_id_live,
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            dup_id_out.contains("1 seat · 1 ready")
                && !dup_id_out.contains("2 seats")
                && dup_id_out.contains("1 active (dup-row)")
                && !dup_id_out.contains("2 active")
                && dup_id_out.contains("2 saved resets")
                && !dup_id_out.contains("4 saved resets"),
            "duplicate (provider, account_id) rows must not inflate seat, ready, active, or saved reset counts:\n{dup_id_out}"
        );

        // Duplicate account_id across providers (and padded account_id) must suppress concrete
        // reauth `--replace` commands even when `(provider, label)` is unique.
        let dup_acc_id_reauth = vec![
            json!({
                "account_id": "shared_id_9",
                "label": "cx-unique",
                "provider": "codex",
                "state": "reauth_required",
                "reauth_reason": "refresh_token_reused",
                "is_owner": true
            }),
            json!({
                "account_id": "shared_id_9",
                "label": "cl-other",
                "provider": "claude",
                "state": "ready",
                "is_owner": true
            }),
        ];
        let dup_id_reauth_out = super::render_accounts_overview(
            &dup_acc_id_reauth,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions {
                provider_filter: Some("codex"),
                ..Default::default()
            },
        );
        assert!(
            dup_id_reauth_out
                .contains("select an unambiguous seat in pdd accounts status before replacing")
                && !dup_id_reauth_out.contains("--label cx-unique --replace")
                && !dup_id_reauth_out.contains("--label <label>")
                && dup_id_reauth_out.contains(
                    "Check for older pdd versions or stock codex logins on machines sharing this seat."
                ),
            "cross-provider duplicate account_id must suppress reauth command while preserving #4382 hint:\n{dup_id_reauth_out}"
        );

        let multi_ambig_reauth = vec![
            json!({
                "account_id": "acc_m1",
                "label": "work",
                "provider": "codex",
                "state": "reauth_required",
                "reauth_reason": "refresh_token_reused",
                "is_owner": true
            }),
            json!({
                "account_id": "acc_m2",
                "label": "work",
                "provider": "codex",
                "state": "reauth_required",
                "is_owner": true
            }),
        ];
        let multi_ambig_out = super::render_accounts_overview(
            &multi_ambig_reauth,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            multi_ambig_out
                .contains("select an unambiguous seat in pdd accounts status before replacing")
                && !multi_ambig_out.contains("pdd accounts add --provider codex --replace")
                && multi_ambig_out.contains(
                    "Check for older pdd versions or stock codex logins on machines sharing this seat."
                ),
            "multi-seat ambiguous reauth must suppress executable replacement command and preserve #4382 hint:\n{multi_ambig_out}"
        );

        let padded_id_reauth = vec![json!({
            "account_id": " acc_padded ",
            "label": "cx-padded",
            "provider": "codex",
            "state": "reauth_required",
            "is_owner": true
        })];
        let padded_id_out = super::render_accounts_overview(
            &padded_id_reauth,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            padded_id_out
                .contains("select an unambiguous seat in pdd accounts status before replacing")
                && !padded_id_out.contains("--label cx-padded --replace"),
            "padded account_id must suppress reauth replacement command:\n{padded_id_out}"
        );

        // Duplicate invite_id across providers (hidden by --provider filter) must suppress
        // concrete `pdd accounts accept` recommendations, and oversized fields are truncated.
        let huge_owner = "o".repeat(120);
        let dup_invites = vec![
            json!({
                "invite_id": "inv_dup_1",
                "label": "team-cx",
                "provider": "codex",
                "owner_login": huge_owner
            }),
            json!({
                "invite_id": "inv_dup_1",
                "label": "team-cl",
                "provider": "claude",
                "owner_login": "bob"
            }),
        ];
        let dup_inv_out = super::render_accounts_overview(
            &[],
            &dup_invites,
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions {
                provider_filter: Some("codex"),
                ..Default::default()
            },
        );
        assert!(
            dup_inv_out.contains("inspect invite in pdd accounts --json before accepting")
                && !dup_inv_out.contains("pdd accounts accept inv_dup_1")
                && !dup_inv_out.contains(&"o".repeat(80)),
            "duplicate invite_id hidden by provider filter must suppress accept and bound display length:\n{dup_inv_out}"
        );

        // Incomplete tz_overrides_ms with now_offset_override uses deterministic fixed-offset
        // fallback (UTC-8 -> Sat 01/10 16:00) without touching chrono::Local.
        let empty_overrides = BTreeMap::new();
        let det_accounts = vec![json!({
            "account_id": "acc_det",
            "label": "det-seat",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "weekly_reset_at": "2099-01-11T00:00:00Z"
        })];
        let det_out = super::render_accounts_overview(
            &det_accounts,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions {
                tz_name: Some("America/Los_Angeles"),
                tz_overrides_ms: Some(&empty_overrides),
                now_offset_override: Some(-8 * 3600),
                ..Default::default()
            },
        );
        assert!(
            det_out.contains("01/10 16:00"),
            "incomplete tz_overrides_ms with now_offset_override must render deterministically:\n{det_out}"
        );

        assert_eq!(
            super::truncate_display_field(&"x".repeat(120))
                .chars()
                .count(),
            64
        );
        let long_id = "i".repeat(100);
        let long_lbl = "l".repeat(100);
        let bounded_accounts = vec![
            json!({
                "account_id": "acc_long_reset",
                "label": long_lbl,
                "provider": "codex",
                "state": "ready",
                "is_owner": true,
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": "2026-12-28T11:00:00Z"
            }),
            json!({
                "account_id": "acc_agy_reset",
                "label": "agy-seat",
                "provider": "agy",
                "state": "ready",
                "is_owner": true,
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": "2026-12-28T11:00:00Z"
            }),
            json!({
                "account_id": "acc_bad_cool",
                "label": "cool-custom",
                "provider": "custom;rm",
                "state": "cooling",
                "is_owner": true
            }),
        ];
        let mut bad_cool_active = Map::new();
        bad_cool_active.insert(
            "custom;rm".to_string(),
            json!({ "account_id": "acc_bad_cool", "auto_rotate": false, "pinned_while_cooling": true }),
        );
        let long_invites = vec![json!({
            "invite_id": long_id,
            "label": "team-long",
            "provider": "codex",
            "owner_login": "owner-a"
        })];
        let bounded_out = super::render_accounts_overview(
            &bounded_accounts,
            &long_invites,
            &bad_cool_active,
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        let attention_block: String = bounded_out
            .lines()
            .filter(|l| l.starts_with("  • "))
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            !attention_block.contains(&long_id)
                && !attention_block.contains(&long_lbl)
                && !attention_block.contains("pdd accounts accept ")
                && !attention_block.contains("pdd accounts reset ")
                && !attention_block.contains("pdd accounts next --provider custom")
                && attention_block
                    .contains("inspect invite in pdd accounts --json before accepting")
                && attention_block
                    .contains("select an unambiguous seat in pdd accounts status before resetting")
                && attention_block
                    .contains("select a ready seat in pdd accounts status to switch"),
            "oversized IDs, non-reset providers, and unsupported cooling providers must stay bounded and suppress executable commands:\n{attention_block}"
        );

        // Portable bare-token checks: <=64-char ASCII [A-Za-z0-9._:-] passes verbatim across all
        // shells; >64 chars, spaces, quotes, and Windows/POSIX metacharacters are rejected.
        let plain_64 = "a".repeat(64);
        assert_eq!(
            super::safe_command_arg(Some(&plain_64)),
            Some(plain_64.clone())
        );
        assert_eq!(super::safe_command_arg(Some(&"a".repeat(65))), None);
        for bad in [
            "my 'seat' prod",
            "seat<redir",
            "seat>out",
            "inv&calc",
            "inv|pipe",
            "inv%PATH%",
            "inv^caret",
            "inv$var",
        ] {
            assert_eq!(
                super::safe_command_arg(Some(bad)),
                None,
                "must reject {bad}"
            );
        }

        // Mixed-provider reauth with one supported (`codex`) and one unsupported (`custom`) seat
        // must NOT emit executable `pdd accounts add --replace`, while preserving #4382 hint.
        let mixed_unsupported = vec![
            json!({
                "account_id": "acc_mix_cx",
                "label": "cx-ok",
                "provider": "codex",
                "state": "reauth_required",
                "reauth_reason": "refresh_token_reused",
                "is_owner": true
            }),
            json!({
                "account_id": "acc_mix_custom",
                "label": "custom-ok",
                "provider": "custom",
                "state": "reauth_required",
                "is_owner": true
            }),
        ];
        let mixed_out = super::render_accounts_overview(
            &mixed_unsupported,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            mixed_out
                .contains("select an unambiguous seat in pdd accounts status before replacing")
                && !mixed_out.contains("run pdd accounts add --replace")
                && mixed_out.contains(
                    "Check for older pdd versions or stock codex logins on machines sharing this seat."
                ),
            "mixed supported + unsupported reauth group must suppress executable --replace while preserving #4382 hint:\n{mixed_out}"
        );

        // Rows without an account_id are excluded from distinct-seat saved-reset totals.
        let no_id_resets = vec![
            json!({ "label": "ghost-a", "provider": "codex", "state": "ready", "is_owner": true, "reset_credits_available": 2 }),
            json!({ "label": "ghost-b", "provider": "codex", "state": "ready", "is_owner": true, "reset_credits_available": 2 }),
        ];
        let no_id_out = super::render_accounts_overview(
            &no_id_resets,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            !no_id_out.contains("saved reset"),
            "rows without account_id must not inflate distinct-seat saved-reset totals:\n{no_id_out}"
        );

        // Sanitized-provider collapse (`"codex"` + `"codex\n"`) must NEVER enter the same-provider
        // replacement branch or emit `pdd accounts add --provider codex --replace`, while preserving #4382 hint.
        let collapsed_prov_reauth = vec![
            json!({
                "account_id": "acc_col_1",
                "label": "cx-real",
                "provider": "codex",
                "state": "reauth_required",
                "reauth_reason": "refresh_token_reused",
                "is_owner": true
            }),
            json!({
                "account_id": "acc_col_2",
                "label": "cx-spoof",
                "provider": "codex\n",
                "state": "reauth_required",
                "is_owner": true
            }),
        ];
        let collapsed_out = super::render_accounts_overview(
            &collapsed_prov_reauth,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            collapsed_out
                .contains("select an unambiguous seat in pdd accounts status before replacing")
                && !collapsed_out.contains("pdd accounts add --provider codex --replace")
                && collapsed_out.contains(
                    "Check for older pdd versions or stock codex logins on machines sharing this seat."
                ),
            "sanitized-provider collapse must suppress executable --replace while preserving #4382 hint:\n{collapsed_out}"
        );

        // Duplicate account rows where first lacks credits and second has 2 credits must still report
        // `2 saved resets` (order-independent), and a label matching another seat's account_id must
        // suppress executable `pdd accounts reset`.
        let order_and_id_collide = vec![
            json!({
                "account_id": "acc_order_1",
                "label": "acc_other_id",
                "provider": "codex",
                "state": "ready",
                "is_owner": true
            }),
            json!({
                "account_id": "acc_order_1",
                "label": "acc_other_id",
                "provider": "codex",
                "state": "ready",
                "is_owner": true,
                "reset_credits_available": 2,
                "next_reset_credit_expires_at": "2026-12-28T11:00:00Z"
            }),
            json!({
                "account_id": "acc_other_id",
                "label": "innocent-b",
                "provider": "codex",
                "state": "ready",
                "is_owner": true
            }),
        ];
        let order_out = super::render_accounts_overview(
            &order_and_id_collide,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            order_out.contains("2 saved resets")
                && !order_out.contains("pdd accounts reset acc_other_id")
                && order_out.contains(
                    "select an unambiguous seat in pdd accounts status before resetting"
                ),
            "duplicate-row credits must be order-independent and label-vs-ID collisions must suppress reset command:\n{order_out}"
        );

        // Secret-shaped identifiers must be rejected by safe_command_arg so redaction can never
        // rewrite a runnable command target into `[redacted]`.
        assert_eq!(
            super::safe_command_arg(Some("ghp_SYNTHETIC_FIXTURE_1234567890")),
            None
        );

        // Isolated label-vs-ID collision test with TWO distinct unique account_ids: deleting
        // `label_collides_with_other_id` would cause both assertions below to fail.
        let iso_reset_collide = vec![
            json!({
                "account_id": "acc_unique_a",
                "label": "acc_unique_b",
                "provider": "codex",
                "state": "ready",
                "is_owner": true,
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": "2026-12-28T11:00:00Z"
            }),
            json!({
                "account_id": "acc_unique_b",
                "label": "seat-b",
                "provider": "codex",
                "state": "ready",
                "is_owner": true
            }),
        ];
        let iso_reset_out = super::render_accounts_overview(
            &iso_reset_collide,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            !iso_reset_out.contains("pdd accounts reset acc_unique_b")
                && iso_reset_out
                    .contains("select an unambiguous seat in pdd accounts status before resetting"),
            "isolated label-vs-ID collision must suppress reset command:\n{iso_reset_out}"
        );

        let iso_reauth_collide = vec![
            json!({
                "account_id": "acc_unique_a",
                "label": "acc_unique_b",
                "provider": "codex",
                "state": "reauth_required",
                "reauth_reason": "refresh_token_reused",
                "is_owner": true
            }),
            json!({
                "account_id": "acc_unique_b",
                "label": "seat-b",
                "provider": "codex",
                "state": "ready",
                "is_owner": true
            }),
        ];
        let iso_reauth_out = super::render_accounts_overview(
            &iso_reauth_collide,
            &[],
            &Map::new(),
            &BTreeMap::new(),
            now_ms,
            false,
            &super::OverviewRenderOptions::default(),
        );
        assert!(
            !iso_reauth_out.contains("--label acc_unique_b --replace")
                && iso_reauth_out.contains(
                    "select an unambiguous seat in pdd accounts status before replacing"
                )
                && iso_reauth_out.contains(
                    "Check for older pdd versions or stock codex logins on machines sharing this seat."
                ),
            "isolated label-vs-ID collision must suppress reauth command while keeping #4382 hint:\n{iso_reauth_out}"
        );
    }
}
