// Prompt: prompts/cli/metrics-model.prompt.md

//! Pure-Rust DST-exact IANA timezone parser (TZif v1/v2/v3 + POSIX TZ rule fallback).
//!
//! Reads `/usr/share/zoneinfo/<IANA>` directly with zero external crates so standup windows
//! produce exact 23h spring-forward and 25h fall-back transitions across any IANA zone.

use chrono::{DateTime, Datelike, NaiveDate, TimeZone, Timelike, Utc};
use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::sync::{Mutex, OnceLock};

pub const DAY_MS: i64 = 86_400_000;
pub const HOUR_MS: i64 = 3_600_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LocalDateParts {
    /// Monday = 0 .. Sunday = 6 (matches JS `WEEKDAY_INDEX`).
    pub weekday: u32,
    pub year: i32,
    pub month: u32,
    pub day: u32,
    pub hour: u32,
    pub minute: u32,
    pub second: u32,
}

#[derive(Debug, Clone)]
struct TzifRule {
    transitions: Vec<i64>,
    type_indices: Vec<u8>,
    ut_offsets: Vec<i32>,
    posix_footer: String,
}

fn tz_cache() -> &'static Mutex<HashMap<String, Option<TzifRule>>> {
    static CACHE: OnceLock<Mutex<HashMap<String, Option<TzifRule>>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

fn zoneinfo_roots() -> &'static [&'static str] {
    &[
        "/usr/share/zoneinfo",
        "/usr/lib/zoneinfo",
        "/var/db/timezone/zoneinfo",
    ]
}

fn is_safe_iana_name(tz: &str) -> bool {
    if tz.is_empty() || tz.len() > 128 || tz.starts_with('/') || tz.ends_with('/') {
        return false;
    }
    if tz.contains("..") || tz.contains('\\') || tz.contains('\0') {
        return false;
    }
    tz.bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'/' | b'_' | b'-' | b'+' | b'.'))
}

fn read_be_u32(bytes: &[u8], off: usize) -> Option<u32> {
    let slice = bytes.get(off..off + 4)?;
    Some(u32::from_be_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_be_i32(bytes: &[u8], off: usize) -> Option<i32> {
    let slice = bytes.get(off..off + 4)?;
    Some(i32::from_be_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_be_i64(bytes: &[u8], off: usize) -> Option<i64> {
    let slice = bytes.get(off..off + 8)?;
    Some(i64::from_be_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn parse_tzif_block(bytes: &[u8], start: usize, wide64: bool) -> Option<(TzifRule, usize)> {
    if bytes.get(start..start + 4)? != b"TZif" {
        return None;
    }
    let isutcnt = read_be_u32(bytes, start + 20)? as usize;
    let isstdcnt = read_be_u32(bytes, start + 24)? as usize;
    let leapcnt = read_be_u32(bytes, start + 28)? as usize;
    let timecnt = read_be_u32(bytes, start + 32)? as usize;
    let typecnt = read_be_u32(bytes, start + 36)? as usize;
    let charcnt = read_be_u32(bytes, start + 40)? as usize;
    if typecnt == 0 || timecnt > 100_000 || typecnt > 2048 {
        return None;
    }
    let mut off = start + 44;
    let t_size = if wide64 { 8 } else { 4 };
    let mut transitions = Vec::with_capacity(timecnt);
    for _ in 0..timecnt {
        let ts = if wide64 {
            read_be_i64(bytes, off)?
        } else {
            i64::from(read_be_i32(bytes, off)?)
        };
        transitions.push(ts);
        off += t_size;
    }
    let type_indices = bytes.get(off..off + timecnt)?.to_vec();
    off += timecnt;

    let mut ut_offsets = Vec::with_capacity(typecnt);
    for _ in 0..typecnt {
        let gmtoff = read_be_i32(bytes, off)?;
        ut_offsets.push(gmtoff);
        off += 6;
    }
    off += charcnt;
    let leap_entry = if wide64 { 12 } else { 8 };
    off += leapcnt.checked_mul(leap_entry)?;
    off += isstdcnt;
    off += isutcnt;
    if off > bytes.len() {
        return None;
    }
    Some((
        TzifRule {
            transitions,
            type_indices,
            ut_offsets,
            posix_footer: String::new(),
        },
        off,
    ))
}

fn parse_tzif(bytes: &[u8]) -> Option<TzifRule> {
    if bytes.len() < 44 || &bytes[0..4] != b"TZif" {
        return None;
    }
    let ver = bytes[4];
    let (v1, v1_end) = parse_tzif_block(bytes, 0, false)?;
    if matches!(ver, b'2' | b'3' | b'4') && v1_end + 44 <= bytes.len() {
        if let Some((mut v2, v2_end)) = parse_tzif_block(bytes, v1_end, true) {
            if v2_end < bytes.len() {
                let tail = String::from_utf8_lossy(&bytes[v2_end..]).trim().to_string();
                v2.posix_footer = tail;
            }
            return Some(v2);
        }
    }
    Some(v1)
}

fn load_tzif(iana: &str) -> Option<TzifRule> {
    if iana == "UTC" || iana == "Etc/UTC" || iana == "Etc/GMT" || iana == "GMT" || iana == "Z" {
        return Some(TzifRule {
            transitions: Vec::new(),
            type_indices: Vec::new(),
            ut_offsets: vec![0],
            posix_footer: "UTC0".to_string(),
        });
    }
    if !is_safe_iana_name(iana) {
        return None;
    }
    {
        let cache = tz_cache().lock().unwrap_or_else(|e| e.into_inner());
        if let Some(hit) = cache.get(iana) {
            return hit.clone();
        }
    }
    let mut loaded = None;
    for root in zoneinfo_roots() {
        let p = Path::new(root).join(iana);
        if let Ok(bytes) = fs::read(&p) {
            if let Some(rule) = parse_tzif(&bytes) {
                loaded = Some(rule);
                break;
            }
        }
    }
    let mut cache = tz_cache().lock().unwrap_or_else(|e| e.into_inner());
    cache.insert(iana.to_string(), loaded.clone());
    loaded
}

fn parse_posix_offset_secs(s: &str) -> Option<(i32, usize)> {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let sign = if i < bytes.len() && bytes[i] == b'+' {
        i += 1;
        1i32
    } else if i < bytes.len() && bytes[i] == b'-' {
        i += 1;
        -1i32
    } else {
        1i32
    };
    let h_start = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == h_start {
        return None;
    }
    let hours: i32 = s[h_start..i].parse().ok()?;
    let mut mins = 0i32;
    let mut secs = 0i32;
    if i < bytes.len() && bytes[i] == b':' {
        i += 1;
        let m_start = i;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
        mins = s[m_start..i].parse().ok()?;
        if i < bytes.len() && bytes[i] == b':' {
            i += 1;
            let s_start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            secs = s[s_start..i].parse().ok()?;
        }
    }
    // POSIX sign convention is inverted from ISO: PST8 means UTC-8 (-28800s).
    let total = sign * (hours * 3600 + mins * 60 + secs);
    Some((-total, i))
}

fn skip_posix_abbr(s: &str) -> usize {
    let b = s.as_bytes();
    if b.first() == Some(&b'<') {
        for (idx, &ch) in b.iter().enumerate().skip(1) {
            if ch == b'>' {
                return idx + 1;
            }
        }
        b.len()
    } else {
        let mut i = 0;
        while i < b.len() && b[i].is_ascii_alphabetic() {
            i += 1;
        }
        i
    }
}

fn eval_posix_rule_utc(rule_spec: &str, year: i32, cur_offset_secs: i32) -> Option<i64> {
    let mut parts = rule_spec.splitn(2, '/');
    let date_part = parts.next()?.trim();
    let time_part = parts.next().unwrap_or("2").trim();
    let time_secs: i64 = {
        let tp = time_part.split(':').collect::<Vec<_>>();
        let neg = tp[0].starts_with('-');
        let h: i64 = tp[0].trim_start_matches(['+', '-']).parse().ok()?;
        let m: i64 = tp.get(1).and_then(|v| v.parse().ok()).unwrap_or(0);
        let s: i64 = tp.get(2).and_then(|v| v.parse().ok()).unwrap_or(0);
        let mag = h * 3600 + m * 60 + s;
        if neg {
            -mag
        } else {
            mag
        }
    };

    let day_date = if let Some(rest) = date_part.strip_prefix('M') {
        let nums: Vec<u32> = rest.split('.').filter_map(|p| p.parse().ok()).collect();
        if nums.len() != 3 {
            return None;
        }
        let (month, week, target_dow) = (nums[0], nums[1], nums[2]);
        let first = NaiveDate::from_ymd_opt(year, month, 1)?;
        let first_dow = first.weekday().num_days_from_sunday();
        let diff = (target_dow + 7 - first_dow) % 7;
        let mut day = 1 + diff + (week.saturating_sub(1)) * 7;
        let next_month = if month == 12 {
            NaiveDate::from_ymd_opt(year + 1, 1, 1)?
        } else {
            NaiveDate::from_ymd_opt(year, month + 1, 1)?
        };
        let days_in_month = (next_month - first).num_days() as u32;
        while day > days_in_month {
            day -= 7;
        }
        NaiveDate::from_ymd_opt(year, month, day)?
    } else if let Some(rest) = date_part.strip_prefix('J') {
        let j: i64 = rest.parse().ok()?;
        let is_leap = NaiveDate::from_ymd_opt(year, 2, 29).is_some();
        let ord = if is_leap && j >= 60 { j + 1 } else { j };
        NaiveDate::from_yo_opt(year, ord as u32)?
    } else {
        let ord: u32 = date_part.parse().ok()?;
        NaiveDate::from_yo_opt(year, ord + 1)?
    };

    let midnight_utc = day_date.and_hms_opt(0, 0, 0)?.and_utc().timestamp();
    Some(midnight_utc + time_secs - i64::from(cur_offset_secs))
}

fn posix_offset_for_utc(posix: &str, utc_sec: i64) -> Option<i32> {
    let s = posix.trim();
    if s.is_empty() {
        return None;
    }
    let idx1 = skip_posix_abbr(s);
    let (std_off, consumed) = parse_posix_offset_secs(&s[idx1..])?;
    let rest = &s[idx1 + consumed..];
    if rest.is_empty() {
        return Some(std_off);
    }
    let dst_abbr_len = skip_posix_abbr(rest);
    if dst_abbr_len == 0 {
        return Some(std_off);
    }
    let after_dst_abbr = &rest[dst_abbr_len..];
    let (dst_off, after_dst_off) = if let Some((off, len)) = parse_posix_offset_secs(after_dst_abbr)
    {
        (off, &after_dst_abbr[len..])
    } else {
        (std_off + 3600, after_dst_abbr)
    };
    let Some(rules_str) = after_dst_off.strip_prefix(',') else {
        return Some(std_off);
    };
    let (start_rule, end_rule) = rules_str.split_once(',')?;
    let year = DateTime::from_timestamp(utc_sec, 0)?.year();
    let start_utc = eval_posix_rule_utc(start_rule, year, std_off)?;
    let end_utc = eval_posix_rule_utc(end_rule, year, dst_off)?;
    let in_dst = if start_utc < end_utc {
        utc_sec >= start_utc && utc_sec < end_utc
    } else {
        utc_sec >= start_utc || utc_sec < end_utc
    };
    Some(if in_dst { dst_off } else { std_off })
}

impl TzifRule {
    fn offset_secs_at(&self, utc_sec: i64) -> i32 {
        if self.transitions.is_empty() {
            return posix_offset_for_utc(&self.posix_footer, utc_sec)
                .unwrap_or_else(|| self.ut_offsets.first().copied().unwrap_or(0));
        }
        if utc_sec >= *self.transitions.last().unwrap_or(&i64::MIN) && !self.posix_footer.is_empty()
        {
            if let Some(off) = posix_offset_for_utc(&self.posix_footer, utc_sec) {
                return off;
            }
        }
        match self.transitions.binary_search(&utc_sec) {
            Ok(idx) => {
                let ti = self.type_indices.get(idx).copied().unwrap_or(0) as usize;
                self.ut_offsets.get(ti).copied().unwrap_or(0)
            }
            Err(0) => self.ut_offsets.first().copied().unwrap_or(0),
            Err(idx) => {
                let ti = self.type_indices.get(idx - 1).copied().unwrap_or(0) as usize;
                self.ut_offsets.get(ti).copied().unwrap_or(0)
            }
        }
    }
}

/// Validate an IANA timezone name (defaults blank/None to `"UTC"`).
pub fn validate_timezone(timezone: Option<&str>) -> Result<String, String> {
    let raw = match timezone {
        Some(s) if !s.trim().is_empty() => s.trim(),
        _ => return Ok("UTC".to_string()),
    };
    if load_tzif(raw).is_some() {
        Ok(raw.to_string())
    } else {
        Err(format!("Invalid IANA timezone \"{raw}\"."))
    }
}

/// Extract local wall-clock parts for a UTC millisecond timestamp in `timezone`.
pub fn local_date_parts(ms: i64, timezone: &str) -> Result<LocalDateParts, String> {
    let tz = validate_timezone(Some(timezone))?;
    let rule = load_tzif(&tz).ok_or_else(|| format!("Invalid IANA timezone \"{timezone}\"."))?;
    let utc_sec = ms.div_euclid(1000);
    let offset_sec = i64::from(rule.offset_secs_at(utc_sec));
    let local_sec = utc_sec + offset_sec;
    let dt = DateTime::from_timestamp(local_sec, 0)
        .ok_or_else(|| format!("Timestamp out of range: {ms}"))?;
    Ok(LocalDateParts {
        weekday: dt.weekday().num_days_from_monday(),
        year: dt.year(),
        month: dt.month(),
        day: dt.day(),
        hour: dt.hour(),
        minute: dt.minute(),
        second: dt.second(),
    })
}

fn parts_as_utc_ms(p: LocalDateParts) -> i64 {
    Utc.with_ymd_and_hms(p.year, p.month, p.day, p.hour, p.minute, p.second)
        .single()
        .map(|d| d.timestamp_millis())
        .unwrap_or(0)
}

/// Resolve exact UTC milliseconds for a local wall-clock anchor (`year, month, day, hour`) in
/// `timezone`. Advances past spring-forward DST gaps to the first valid instant after the gap.
pub fn local_anchor_utc_ms(
    year: i32,
    month: u32,
    day: u32,
    hour: u32,
    timezone: &str,
) -> Result<i64, String> {
    let tz = validate_timezone(Some(timezone))?;
    let target_utc = Utc
        .with_ymd_and_hms(year, month, day, hour, 0, 0)
        .single()
        .ok_or_else(|| format!("Invalid calendar date {year:04}-{month:02}-{day:02}"))?
        .timestamp_millis();
    let mut guess = target_utc;
    for _ in 0..6 {
        let diff = parts_as_utc_ms(local_date_parts(guess, &tz)?) - target_utc;
        if diff == 0 {
            return Ok(guess);
        }
        guess -= diff;
    }
    if parts_as_utc_ms(local_date_parts(guess, &tz)?) < target_utc {
        let mut lo = guess;
        let mut hi = guess + 3 * HOUR_MS;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if parts_as_utc_ms(local_date_parts(mid, &tz)?) >= target_utc {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        return Ok(lo);
    }
    Ok(guess)
}

/// Validate a `YYYY-MM-DD` calendar date string.
pub fn parse_calendar_date(raw: &str) -> Result<(String, i32, u32, u32), String> {
    let text = raw.trim();
    let parts: Vec<&str> = text.split('-').collect();
    if parts.len() != 3 || parts[0].len() != 4 || parts[1].len() != 2 || parts[2].len() != 2 {
        return Err(format!("Invalid date \"{raw}\". Expected YYYY-MM-DD."));
    }
    let y: i32 = parts[0]
        .parse()
        .map_err(|_| format!("Invalid date \"{raw}\". Expected YYYY-MM-DD."))?;
    let m: u32 = parts[1]
        .parse()
        .map_err(|_| format!("Invalid date \"{raw}\". Expected YYYY-MM-DD."))?;
    let d: u32 = parts[2]
        .parse()
        .map_err(|_| format!("Invalid date \"{raw}\". Expected YYYY-MM-DD."))?;
    if NaiveDate::from_ymd_opt(y, m, d).is_none() {
        return Err(format!(
            "Invalid calendar date \"{text}\". Expected YYYY-MM-DD."
        ));
    }
    Ok((text.to_string(), y, m, d))
}

pub fn prev_calendar_date(year: i32, month: u32, day: u32) -> (i32, u32, u32) {
    let d = NaiveDate::from_ymd_opt(year, month, day)
        .and_then(|n| n.pred_opt())
        .unwrap_or_else(|| NaiveDate::from_ymd_opt(1970, 1, 1).expect("epoch"));
    (d.year(), d.month(), d.day())
}

pub fn next_calendar_date(year: i32, month: u32, day: u32) -> (i32, u32, u32) {
    let d = NaiveDate::from_ymd_opt(year, month, day)
        .and_then(|n| n.succ_opt())
        .unwrap_or_else(|| NaiveDate::from_ymd_opt(1970, 1, 2).expect("epoch"));
    (d.year(), d.month(), d.day())
}

pub fn shift_calendar_days(year: i32, month: u32, day: u32, delta_days: i64) -> (i32, u32, u32) {
    let base = NaiveDate::from_ymd_opt(year, month, day)
        .unwrap_or_else(|| NaiveDate::from_ymd_opt(1970, 1, 1).expect("epoch"));
    let shifted = base + chrono::Duration::days(delta_days);
    (shifted.year(), shifted.month(), shifted.day())
}

pub fn utc_ms_to_iso(ms: i64) -> String {
    let secs = ms.div_euclid(1000);
    let nanos = (ms.rem_euclid(1000) as u32) * 1_000_000;
    DateTime::from_timestamp(secs, nanos)
        .map(|d| d.format("%Y-%m-%dT%H:%M:%S%.3fZ").to_string())
        .unwrap_or_else(|| "1970-01-01T00:00:00.000Z".to_string())
}

pub fn parse_timestamp_ms(raw: &str) -> Option<i64> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Ok(dt) = DateTime::parse_from_rfc3339(trimmed) {
        return Some(dt.timestamp_millis());
    }
    if let Ok(d) = NaiveDate::parse_from_str(trimmed, "%Y-%m-%d") {
        return d
            .and_hms_opt(0, 0, 0)
            .map(|dt| dt.and_utc().timestamp_millis());
    }
    None
}

pub fn format_short_date(ms: i64, timezone: &str) -> String {
    let Ok(p) = local_date_parts(ms, timezone) else {
        return utc_ms_to_iso(ms).chars().take(10).collect();
    };
    const WDAYS: [&str; 7] = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let wd = WDAYS.get(p.weekday as usize).copied().unwrap_or("Mon");
    let mo = MONTHS
        .get(p.month.saturating_sub(1) as usize)
        .copied()
        .unwrap_or("Jan");
    format!("{wd}, {mo} {}", p.day)
}

pub fn format_short_month(ms: i64, timezone: &str) -> String {
    let Ok(p) = local_date_parts(ms, timezone) else {
        return "Jan".to_string();
    };
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    MONTHS
        .get(p.month.saturating_sub(1) as usize)
        .copied()
        .unwrap_or("Jan")
        .to_string()
}

/// Convert a local wall-clock `(year, month, day, hour, minute)` in `timezone`
/// to exact UTC epoch milliseconds, matching JS `localWallToUtcMs`:
/// - On fall-back ambiguity, chooses the earlier occurrence.
/// - On spring-forward gap, finds the earliest minute whose local wall time >= target.
pub fn local_wall_to_utc_ms(
    year: i32,
    month: u32,
    day: u32,
    hour: u32,
    minute: u32,
    timezone: &str,
) -> Result<i64, String> {
    let tz = validate_timezone(Some(timezone))?;
    let target = Utc
        .with_ymd_and_hms(year, month, day, hour, minute, 0)
        .single()
        .ok_or_else(|| format!("Invalid calendar date {year:04}-{month:02}-{day:02}"))?
        .timestamp_millis();

    let offset_ms = |utc_ms: i64| -> Result<i64, String> {
        let whole_sec = utc_ms.div_euclid(1000) * 1000;
        let p = local_date_parts(whole_sec, &tz)?;
        Ok(parts_as_utc_ms(p) - whole_sec)
    };
    let wall_as_utc = |utc_ms: i64| -> Result<i64, String> {
        let p = local_date_parts(utc_ms, &tz)?;
        Ok(Utc
            .with_ymd_and_hms(p.year, p.month, p.day, p.hour, p.minute, 0)
            .single()
            .map(|dt| dt.timestamp_millis())
            .unwrap_or(0))
    };

    let c1 = target - offset_ms(target)?;
    let c2 = target - offset_ms(c1)?;
    let c3 = target - offset_ms(c2)?;
    if wall_as_utc(c3)? == target {
        for shift in [HOUR_MS, HOUR_MS / 2] {
            if wall_as_utc(c3 - shift)? == target {
                return Ok(c3 - shift);
            }
        }
        return Ok(c3);
    }
    let mut lo = (c3 - 3 * HOUR_MS).div_euclid(60_000);
    let mut hi = (c3 + 3 * HOUR_MS + 59_999).div_euclid(60_000);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if wall_as_utc(mid * 60_000)? >= target {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Ok(lo * 60_000)
}

/// Format UTC ms as `YYYY-MM-DD HH:MM` in `timezone`.
pub fn format_local_datetime(ms: i64, timezone: &str) -> String {
    match local_date_parts(ms, timezone) {
        Ok(p) => format!(
            "{:04}-{:02}-{:02} {:02}:{:02}",
            p.year, p.month, p.day, p.hour, p.minute
        ),
        Err(_) => utc_ms_to_iso(ms).chars().take(16).collect(),
    }
}

/// Format UTC ms as `Mon Nov 30` (without comma) in `timezone`.
pub fn format_day_label(ms: i64, timezone: &str) -> String {
    format_short_date(ms, timezone).replace(',', "")
}

pub fn now_utc_ms() -> i64 {
    Utc::now().timestamp_millis()
}
