// Prompt: prompts/cli/accounts-cli.prompt.md

//! Strictly read-only local live-session discovery across `codex`, `claude`, and `agy`,
//! selection-state classification (`active` / `pinned` / `default` / `none`),
//! and the offline `pdd accounts whoami` (alias `current`) command.

use super::super::format::sanitize_status_text;
use super::super::AccountsCliResult;
use crate::cloud::state::read_cloud_accounts_state;
use crate::core::types::parse_iso_to_epoch_ms;
use crate::wrappers::claude::{
    live_claude_holders, resolve_claude_runtime_root, shared_claude_runtime_dir,
    SHARED_CLAUDE_RUNTIME_VERSION,
};
use crate::wrappers::session::{
    default_is_pid_alive, is_safe_readable_dir, read_safe_json_regular_file,
    resolve_codex_runtime_root, shared_codex_runtime_dir_path,
};
use pdd_infra::fs_safe::{current_uid, resolve_absolute, resolve_pdd_state_base};
use pdd_infra::redact::{redact_json_value, redact_secrets};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const VALID_PROVIDERS: [&str; 3] = ["codex", "claude", "agy"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiveLocalSession {
    pub provider: String,
    pub account_id: Option<String>,
    pub label: String,
    pub owner_login: Option<String>,
    pub is_owner: Option<bool>,
    pub lease_id: Option<String>,
    pub mode: String,
    pub pid: Option<u32>,
    pub herdr_pane: Option<String>,
    pub expires_at: Option<String>,
}

impl LiveLocalSession {
    pub fn to_json(&self) -> Value {
        json!({
            "provider": self.provider,
            "account_id": self.account_id,
            "label": self.label,
            "owner_login": self.owner_login,
            "is_owner": self.is_owner,
            "lease_id": self.lease_id,
            "mode": self.mode,
            "pid": self.pid,
            "herdr_pane": self.herdr_pane,
            "expires_at": self.expires_at,
        })
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LiveSeatUsage {
    pub count: usize,
    pub pids: Vec<u32>,
    pub any_pinned: bool,
}

fn provider_rank(provider: &str) -> usize {
    VALID_PROVIDERS
        .iter()
        .position(|p| *p == provider)
        .unwrap_or(VALID_PROVIDERS.len())
}

fn clean_opt_str(value: Option<&str>) -> Option<String> {
    value
        .map(|s| redact_secrets(&sanitize_status_text(Some(s)), &[]))
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
}

fn lease_is_unexpired(meta: &Map<String, Value>, now_ms: i64) -> bool {
    if meta.get("invalidated").and_then(Value::as_bool) == Some(true) {
        return false;
    }
    meta.get("expires_at")
        .and_then(Value::as_str)
        .and_then(parse_iso_to_epoch_ms)
        .is_none_or(|ms| ms > now_ms)
}

fn make_session(
    provider: &str,
    meta: &Map<String, Value>,
    mode: &str,
    pid: Option<u32>,
    herdr_pane: Option<String>,
) -> LiveLocalSession {
    let account_id = clean_opt_str(meta.get("account_id").and_then(Value::as_str));
    let label = clean_opt_str(meta.get("label").and_then(Value::as_str))
        .or_else(|| account_id.clone())
        .unwrap_or_else(|| "-".to_string());
    let owner_login = clean_opt_str(meta.get("owner_login").and_then(Value::as_str));
    let is_owner = meta.get("is_owner").and_then(Value::as_bool);
    let lease_id = clean_opt_str(meta.get("lease_id").and_then(Value::as_str));
    let expires_at = clean_opt_str(meta.get("expires_at").and_then(Value::as_str));
    let pane = herdr_pane.or_else(|| {
        clean_opt_str(
            meta.get("herdr_pane_id")
                .or_else(|| meta.get("herdr_pane"))
                .and_then(Value::as_str),
        )
    });
    LiveLocalSession {
        provider: provider.to_string(),
        account_id,
        label,
        owner_login,
        is_owner,
        lease_id,
        mode: mode.to_string(),
        pid,
        herdr_pane: pane,
        expires_at,
    }
}

fn read_live_pids_with_records(
    pids_dir: &Path,
    uid: Option<u32>,
    is_pid_alive: &dyn Fn(u32) -> bool,
) -> Vec<(u32, Option<Map<String, Value>>)> {
    if !is_safe_readable_dir(pids_dir, uid) {
        return Vec::new();
    }
    let Ok(entries) = fs::read_dir(pids_dir) else {
        return Vec::new();
    };
    let mut pids = BTreeSet::new();
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        if name_str.ends_with(".lock") {
            continue;
        }
        if let Ok(pid) = name_str.parse::<u32>() {
            if pid > 0 && pid.to_string() == name_str && is_pid_alive(pid) {
                pids.insert(pid);
            }
        }
    }
    pids.into_iter()
        .map(|pid| {
            let record = read_safe_json_regular_file(&pids_dir.join(pid.to_string()), uid);
            (pid, record)
        })
        .collect()
}

fn read_settings_file_live_pids(
    sessions_dir: &Path,
    uid: Option<u32>,
    is_pid_alive: &dyn Fn(u32) -> bool,
) -> Vec<u32> {
    if !is_safe_readable_dir(sessions_dir, uid) {
        return Vec::new();
    }
    let Ok(entries) = fs::read_dir(sessions_dir) else {
        return Vec::new();
    };
    let mut pids = BTreeSet::new();
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        if let Some(pid) = name
            .strip_prefix("settings-")
            .and_then(|rest| rest.split('-').next())
            .and_then(|raw| raw.parse::<u32>().ok())
            .filter(|&pid| pid > 0 && is_pid_alive(pid))
        {
            pids.insert(pid);
        }
    }
    pids.into_iter().collect()
}

/// Which provider runtime tree to scan, and how.
#[derive(Clone, Copy)]
struct RuntimeScan<'a> {
    provider: &'a str,
    root: &'a Path,
    shared_dir: &'a Path,
    pin_prefix: &'a str,
    settings_pid_fallback: bool,
}

fn scan_runtime_root(
    scan: RuntimeScan<'_>,
    uid: Option<u32>,
    now_ms: i64,
    is_pid_alive: &dyn Fn(u32) -> bool,
    out: &mut Vec<LiveLocalSession>,
) {
    let RuntimeScan {
        provider,
        root,
        shared_dir,
        pin_prefix,
        settings_pid_fallback,
    } = scan;
    if !is_safe_readable_dir(root, uid) {
        return;
    }

    if is_safe_readable_dir(shared_dir, uid) {
        if let Some(meta) = read_safe_json_regular_file(&shared_dir.join("lease.json"), uid) {
            if lease_is_unexpired(&meta, now_ms) {
                let lease_id = meta
                    .get("lease_id")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty());
                for (pid, record) in
                    read_live_pids_with_records(&shared_dir.join("pids"), uid, is_pid_alive)
                {
                    let matches_lease = match lease_id {
                        Some(lid) => record
                            .as_ref()
                            .and_then(|r| r.get("lease_id").and_then(Value::as_str))
                            .map(str::trim)
                            .filter(|s| !s.is_empty())
                            .is_none_or(|holder_lid| holder_lid == lid),
                        None => true,
                    };
                    if matches_lease {
                        let pane = record.as_ref().and_then(|r| {
                            clean_opt_str(
                                r.get("herdr_pane_id")
                                    .or_else(|| r.get("herdr_pane"))
                                    .and_then(Value::as_str),
                            )
                        });
                        out.push(make_session(provider, &meta, "shared", Some(pid), pane));
                    }
                }
            }
        }
    }

    if let Ok(entries) = fs::read_dir(root) {
        for ent in entries.flatten() {
            let name = ent.file_name().to_string_lossy().into_owned();
            if !name.starts_with(pin_prefix) {
                continue;
            }
            let pin_dir = root.join(&name);
            if !is_safe_readable_dir(&pin_dir, uid) {
                continue;
            }
            let Some(meta) = read_safe_json_regular_file(&pin_dir.join("lease.json"), uid) else {
                continue;
            };
            if !lease_is_unexpired(&meta, now_ms) {
                continue;
            }
            let pid_records = read_live_pids_with_records(&pin_dir.join("pids"), uid, is_pid_alive);
            if !pid_records.is_empty() {
                for (pid, record) in pid_records {
                    let pane = record.as_ref().and_then(|r| {
                        clean_opt_str(
                            r.get("herdr_pane_id")
                                .or_else(|| r.get("herdr_pane"))
                                .and_then(Value::as_str),
                        )
                    });
                    out.push(make_session(provider, &meta, "pinned", Some(pid), pane));
                }
                continue;
            }
            if let Some(pid_u64) = meta.get("pid").and_then(Value::as_u64) {
                if pid_u64 > 0 && pid_u64 <= u64::from(u32::MAX) && is_pid_alive(pid_u64 as u32) {
                    out.push(make_session(
                        provider,
                        &meta,
                        "pinned",
                        Some(pid_u64 as u32),
                        None,
                    ));
                    continue;
                }
            }
            if settings_pid_fallback {
                for pid in
                    read_settings_file_live_pids(&pin_dir.join("sessions"), uid, is_pid_alive)
                {
                    out.push(make_session(provider, &meta, "pinned", Some(pid), None));
                }
            }
        }
    }
}

/// Strictly read-only scan of all live local `codex`, `claude`, and `agy` sessions on this machine.
pub fn collect_live_local_sessions(
    env: &BTreeMap<String, String>,
    now_ms: i64,
) -> Vec<LiveLocalSession> {
    collect_live_local_sessions_with_checker(env, now_ms, &default_is_pid_alive)
}

pub fn collect_live_local_sessions_with_checker(
    env: &BTreeMap<String, String>,
    now_ms: i64,
    is_pid_alive: &dyn Fn(u32) -> bool,
) -> Vec<LiveLocalSession> {
    let uid = Some(current_uid());
    let mut sessions = Vec::new();

    // 1. Codex (shared + pinned)
    let codex_root = resolve_absolute(&resolve_codex_runtime_root(env, None));
    let codex_shared = shared_codex_runtime_dir_path(env, None, None);
    scan_runtime_root(
        RuntimeScan {
            provider: "codex",
            root: &codex_root,
            shared_dir: &codex_shared,
            pin_prefix: "pdd-codex-pin-",
            settings_pid_fallback: false,
        },
        uid,
        now_ms,
        is_pid_alive,
        &mut sessions,
    );

    // 2. Claude (legacy root + pinned + v2 flock-backed holders)
    let claude_root = resolve_claude_runtime_root(env);
    let claude_legacy = shared_claude_runtime_dir(env, None);
    scan_runtime_root(
        RuntimeScan {
            provider: "claude",
            root: &claude_root,
            shared_dir: &claude_legacy,
            pin_prefix: "pdd-claude-pin-",
            settings_pid_fallback: true,
        },
        uid,
        now_ms,
        is_pid_alive,
        &mut sessions,
    );
    let claude_v2 = claude_legacy.join(SHARED_CLAUDE_RUNTIME_VERSION);
    if [&claude_root, &claude_legacy, &claude_v2]
        .into_iter()
        .all(|dir| is_safe_readable_dir(dir, uid))
    {
        if let Some(meta) = read_safe_json_regular_file(&claude_v2.join("lease.json"), uid) {
            if lease_is_unexpired(&meta, now_ms) {
                if let Some(lease_id) = meta
                    .get("lease_id")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    let holders = live_claude_holders(&claude_v2.join("pids"), false);
                    for (pid, holder) in holders {
                        if holder.get("lease_id").and_then(Value::as_str) == Some(lease_id) {
                            let pane = clean_opt_str(
                                holder
                                    .get("herdr_pane_id")
                                    .or_else(|| holder.get("herdr_pane"))
                                    .and_then(Value::as_str),
                            );
                            sessions.push(make_session("claude", &meta, "shared", Some(pid), pane));
                        }
                    }
                }
            }
        }
    }

    // 3. Antigravity (agy-runtime/lease-*)
    let agy_root = resolve_absolute(&resolve_pdd_state_base(env).join("agy-runtime"));
    if is_safe_readable_dir(&agy_root, uid) {
        if let Ok(entries) = fs::read_dir(&agy_root) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.starts_with("lease-") {
                    continue;
                }
                let dir = agy_root.join(&name);
                if !is_safe_readable_dir(&dir, uid) {
                    continue;
                }
                let Some(meta) = read_safe_json_regular_file(&dir.join("lease.json"), uid) else {
                    continue;
                };
                if !lease_is_unexpired(&meta, now_ms) {
                    continue;
                }
                let mode = if meta.get("auto_rotate").and_then(Value::as_bool) == Some(false) {
                    "pinned"
                } else {
                    "shared"
                };
                for (pid, record) in
                    read_live_pids_with_records(&dir.join("pids"), uid, is_pid_alive)
                {
                    let pane = record.as_ref().and_then(|r| {
                        clean_opt_str(
                            r.get("herdr_pane_id")
                                .or_else(|| r.get("herdr_pane"))
                                .and_then(Value::as_str),
                        )
                    });
                    sessions.push(make_session("agy", &meta, mode, Some(pid), pane));
                }
            }
        }
    }

    sessions.sort_by(|a, b| {
        provider_rank(&a.provider)
            .cmp(&provider_rank(&b.provider))
            .then_with(|| a.provider.cmp(&b.provider))
            .then_with(|| a.label.cmp(&b.label))
            .then_with(|| a.pid.cmp(&b.pid))
    });
    sessions
}

/// Aggregates live sessions by `provider -> account_id -> LiveSeatUsage`.
pub fn summarize_live_seats(
    sessions: &[LiveLocalSession],
) -> BTreeMap<String, BTreeMap<String, LiveSeatUsage>> {
    let mut map: BTreeMap<String, BTreeMap<String, LiveSeatUsage>> = BTreeMap::new();
    for session in sessions {
        let Some(ref account_id) = session.account_id else {
            continue;
        };
        let entry = map
            .entry(session.provider.clone())
            .or_default()
            .entry(account_id.clone())
            .or_default();
        entry.count += 1;
        if let Some(pid) = session.pid {
            if !entry.pids.contains(&pid) {
                entry.pids.push(pid);
            }
        }
        if session.mode == "pinned" {
            entry.any_pinned = true;
        }
    }
    for seats in map.values_mut() {
        for usage in seats.values_mut() {
            usage.pids.sort_unstable();
        }
    }
    map
}

/// Classifies one seat's local selection state (`active` / `pinned` / `default` / `none`).
pub fn selection_state_for_seat(
    state: &str,
    active_entry: Option<&Value>,
    live_count: usize,
) -> &'static str {
    if live_count > 0 {
        return "active";
    }
    if let Some(entry) = active_entry {
        if matches!(state, "paused" | "reauth_required") {
            return "none";
        }
        if entry.get("auto_rotate").and_then(Value::as_bool) == Some(false) {
            return "pinned";
        }
        if state != "cooling" {
            return "default";
        }
    }
    "none"
}

/// Formats aligned rows for the `Live Local Sessions` section of `pdd accounts status`.
pub fn format_live_local_sessions_section(sessions: &[LiveLocalSession]) -> Option<Vec<String>> {
    if sessions.is_empty() {
        return None;
    }
    struct Row {
        provider: String,
        label: String,
        pid: String,
        pane: String,
        mode: String,
    }
    let rows: Vec<Row> = sessions
        .iter()
        .map(|s| Row {
            provider: s.provider.clone(),
            label: s.label.clone(),
            pid: s
                .pid
                .map(|p| format!("pid {p}"))
                .unwrap_or_else(|| "pid -".to_string()),
            pane: s
                .herdr_pane
                .as_deref()
                .map(|p| format!("pane {p}"))
                .unwrap_or_default(),
            mode: format!("[{}]", s.mode),
        })
        .collect();
    let prov_w = rows
        .iter()
        .map(|r| r.provider.chars().count())
        .max()
        .unwrap_or(0);
    let label_w = rows
        .iter()
        .map(|r| r.label.chars().count())
        .max()
        .unwrap_or(0);
    let pid_w = rows
        .iter()
        .map(|r| r.pid.chars().count())
        .max()
        .unwrap_or(0);
    let pane_w = rows
        .iter()
        .map(|r| r.pane.chars().count())
        .max()
        .unwrap_or(0);

    let mut lines = vec!["Live Local Sessions".to_string()];
    for row in rows {
        let mut parts = vec![
            format!("{:<w$}", row.provider, w = prov_w),
            format!("{:<w$}", row.label, w = label_w),
            format!("{:<w$}", row.pid, w = pid_w),
        ];
        if pane_w > 0 {
            parts.push(format!("{:<w$}", row.pane, w = pane_w));
        }
        parts.push(row.mode);
        lines.push(format!("  {}", parts.join("  ")).trim_end().to_string());
    }
    Some(lines)
}

/// Offline `pdd accounts whoami` (alias `pdd accounts current`) implementation.
/// Never makes any network calls to PDD Cloud.
pub fn run_whoami_command(
    provider_filter: Option<&str>,
    json_output: bool,
    env: &BTreeMap<String, String>,
    now_ms: i64,
) -> AccountsCliResult {
    let normalized_filter = match provider_filter.map(str::trim).filter(|s| !s.is_empty()) {
        Some(raw) => {
            let lower = raw.to_ascii_lowercase();
            if !VALID_PROVIDERS.contains(&lower.as_str()) {
                let safe = redact_secrets(&sanitize_status_text(Some(raw)), &[]);
                return AccountsCliResult::new(
                    2,
                    format!(
                        "Unsupported provider \"{safe}\". Expected one of: codex, claude, agy."
                    ),
                );
            }
            Some(lower)
        }
        None => None,
    };

    let all_sessions = collect_live_local_sessions(env, now_ms);
    let live_sessions: Vec<LiveLocalSession> = all_sessions
        .iter()
        .filter(|s| normalized_filter.as_deref().is_none_or(|p| s.provider == p))
        .cloned()
        .collect();

    let saved = read_cloud_accounts_state(env);
    let mut defaults_json = Map::new();
    let mut default_rows: Vec<(String, String, &'static str)> = Vec::new();
    for prov in VALID_PROVIDERS {
        if normalized_filter.as_deref().is_some_and(|f| f != prov) {
            continue;
        }
        let Some(entry) = saved.active_for(prov) else {
            continue;
        };
        let state = entry
            .get("state")
            .and_then(Value::as_str)
            .unwrap_or("ready");
        let entry_val = Value::Object(entry.clone());
        let sel = selection_state_for_seat(state, Some(&entry_val), 0);
        if sel == "none" {
            continue;
        }
        let label = clean_opt_str(
            entry
                .get("label")
                .or_else(|| entry.get("account_id"))
                .and_then(Value::as_str),
        )
        .unwrap_or_else(|| "-".to_string());
        let account_id = clean_opt_str(entry.get("account_id").and_then(Value::as_str));
        let owner_login = clean_opt_str(entry.get("owner_login").and_then(Value::as_str));
        defaults_json.insert(
            prov.to_string(),
            json!({
                "account_id": account_id,
                "label": label,
                "owner_login": owner_login,
                "selection_state": sel,
            }),
        );
        default_rows.push((prov.to_string(), label, sel));
    }

    let env_seat = clean_opt_str(crate::wrappers::session::get_env_key(
        env,
        "PDD_ACTIVE_SEAT",
    ));
    let env_owner = clean_opt_str(crate::wrappers::session::get_env_key(
        env,
        "PDD_ACTIVE_ACCOUNT_OWNER",
    ));
    let env_pane = clean_opt_str(crate::wrappers::session::get_env_key(env, "HERDR_PANE_ID"));
    let env_wrapper = clean_opt_str(crate::wrappers::session::get_env_key(
        env,
        "HERDR_PDD_WRAPPER",
    ));

    let explicit_env_provider = env_wrapper
        .as_deref()
        .filter(|w| VALID_PROVIDERS.contains(w));
    let seat_tier_provider = explicit_env_provider.or_else(|| env_seat.as_ref().map(|_| "claude"));
    let pick_from_tier = |candidates: Vec<&LiveLocalSession>,
                          prefer_provider: Option<&str>,
                          require_provider: bool,
                          require_owner_compat: bool|
     -> Option<LiveLocalSession> {
        if candidates.is_empty() {
            return None;
        }
        let mut narrowed = candidates;
        if let Some(prov) = prefer_provider {
            let by_prov: Vec<&LiveLocalSession> = narrowed
                .iter()
                .copied()
                .filter(|s| s.provider == prov)
                .collect();
            if !by_prov.is_empty() {
                narrowed = by_prov;
            } else if require_provider {
                return None;
            }
        }
        if require_owner_compat {
            if let Some(owner) = env_owner.as_deref() {
                narrowed.retain(|s| s.owner_login.as_deref().is_none_or(|o| o == owner));
                if narrowed.is_empty() {
                    return None;
                }
            }
        }
        if narrowed.len() == 1 {
            Some(narrowed[0].clone())
        } else {
            None
        }
    };

    // Resolve current_pane identity against ALL live sessions before applying `--provider`
    // display filtering so filtering cannot drop the true match and pick an unrelated seat.
    // When both `HERDR_PANE_ID` and `PDD_ACTIVE_SEAT` are set, prefer an exact pane+seat match,
    // then the live owner of that Herdr pane (so a pane-less ephemeral child running inside an
    // interactive parent pane never hijacks `current_pane`), and fall back to a pane-less seat
    // match only when no live session owns the Herdr pane.
    let pane_has_live_owner = |pane: &str| {
        all_sessions
            .iter()
            .any(|s| s.herdr_pane.as_deref() == Some(pane))
    };
    let matched_session = match (env_pane.as_deref(), env_seat.as_deref()) {
        (Some(pane), Some(seat)) => pick_from_tier(
            all_sessions
                .iter()
                .filter(|s| s.herdr_pane.as_deref() == Some(pane) && s.label == seat)
                .collect(),
            seat_tier_provider,
            true,
            true,
        )
        .or_else(|| {
            pick_from_tier(
                all_sessions
                    .iter()
                    .filter(|s| s.herdr_pane.as_deref() == Some(pane))
                    .collect(),
                explicit_env_provider,
                explicit_env_provider.is_some(),
                false,
            )
        })
        .or_else(|| {
            (!pane_has_live_owner(pane))
                .then(|| {
                    pick_from_tier(
                        all_sessions
                            .iter()
                            .filter(|s| s.label == seat && s.herdr_pane.is_none())
                            .collect(),
                        seat_tier_provider,
                        true,
                        true,
                    )
                })
                .flatten()
        }),
        (None, Some(seat)) => pick_from_tier(
            all_sessions
                .iter()
                .filter(|s| s.label == seat && s.herdr_pane.is_none())
                .collect(),
            seat_tier_provider,
            true,
            true,
        ),
        (Some(pane), None) => pick_from_tier(
            all_sessions
                .iter()
                .filter(|s| s.herdr_pane.as_deref() == Some(pane))
                .collect(),
            explicit_env_provider,
            explicit_env_provider.is_some(),
            false,
        ),
        (None, None) => None,
    };

    let current_pane: Option<Value> = if let Some(ref s) = matched_session {
        normalized_filter
            .as_deref()
            .is_none_or(|f| s.provider == f)
            .then(|| {
                json!({
                    "provider": s.provider,
                    "seat": s.label,
                    "account_id": s.account_id,
                    "owner_login": s.owner_login,
                    "pid": s.pid,
                    "herdr_pane": s.herdr_pane,
                    "mode": s.mode,
                })
            })
    } else if let Some(ref seat) = env_seat {
        let inferred_provider = Some(explicit_env_provider.unwrap_or("claude").to_string());
        let matches_filter = normalized_filter
            .as_deref()
            .is_none_or(|f| inferred_provider.as_deref().is_none_or(|p| p == f));
        matches_filter.then(|| {
            json!({
                "provider": inferred_provider,
                "seat": seat,
                "account_id": Value::Null,
                "owner_login": env_owner,
                "pid": Value::Null,
                "herdr_pane": env_pane,
                "mode": Value::Null,
            })
        })
    } else {
        None
    };

    if json_output {
        let payload = json!({
            "provider_filter": normalized_filter,
            "current_pane": current_pane,
            "live_sessions": live_sessions.iter().map(LiveLocalSession::to_json).collect::<Vec<_>>(),
            "defaults": defaults_json,
        });
        let text = serde_json::to_string_pretty(&redact_json_value(&payload, &[]))
            .unwrap_or_else(|_| "{}".to_string());
        return AccountsCliResult::new(0, text);
    }

    if current_pane.is_none() && live_sessions.is_empty() && default_rows.is_empty() {
        return AccountsCliResult::new(0, "No active PDD Cloud seats on this machine.");
    }

    let mut lines = Vec::new();
    if let Some(ref pane) = current_pane {
        let seat = pane.get("seat").and_then(Value::as_str).unwrap_or("-");
        let mut details = Vec::new();
        if let Some(prov) = pane.get("provider").and_then(Value::as_str) {
            details.push(prov.to_string());
        }
        if let Some(owner) = pane.get("owner_login").and_then(Value::as_str) {
            details.push(format!("owner {owner}"));
        }
        if let Some(pid) = pane.get("pid").and_then(Value::as_u64) {
            details.push(format!("pid {pid}"));
        }
        if let Some(hp) = pane.get("herdr_pane").and_then(Value::as_str) {
            details.push(format!("pane {hp}"));
        }
        if details.is_empty() {
            lines.push(format!("Current pane: {seat}"));
        } else {
            lines.push(format!("Current pane: {seat} ({})", details.join(", ")));
        }
    }

    let live_providers: BTreeSet<&str> =
        live_sessions.iter().map(|s| s.provider.as_str()).collect();
    if !live_sessions.is_empty() {
        let prov_w = live_sessions
            .iter()
            .map(|s| s.provider.chars().count())
            .max()
            .unwrap_or(0);
        let label_w = live_sessions
            .iter()
            .map(|s| s.label.chars().count())
            .max()
            .unwrap_or(0);
        for s in &live_sessions {
            let mut meta = vec![s.mode.clone()];
            if let Some(pid) = s.pid {
                meta.push(format!("pid {pid}"));
            }
            if let Some(ref pane) = s.herdr_pane {
                meta.push(format!("pane {pane}"));
            }
            lines.push(format!(
                "{:<pw$}  {:<lw$}  ● active ({})",
                s.provider,
                s.label,
                meta.join(", "),
                pw = prov_w,
                lw = label_w
            ));
        }
    }

    for (prov, label, sel) in default_rows {
        if !live_providers.contains(prov.as_str()) {
            lines.push(format!("{prov:<6}  {label}  ◆ {sel} (no live session)"));
        }
    }

    AccountsCliResult::new(0, redact_secrets(&lines.join("\n"), &[]))
}

#[cfg(test)]
mod whoami_identity_tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn whoami_does_not_mix_ephemeral_child_seat_env_onto_parent_pane_session() {
        let tmp = tempdir().unwrap();
        let state_dir = tmp.path().join("state");
        let agy_lease_dir = state_dir.join("agy-runtime").join("lease-1111");
        let agy_pids = agy_lease_dir.join("pids");
        fs::create_dir_all(&agy_pids).unwrap();

        let my_pid = std::process::id();
        fs::write(
            agy_lease_dir.join("lease.json"),
            serde_json::to_vec(&json!({
                "lease_id": "lse_agy_parent",
                "account_id": "acc_agy_A",
                "label": "seat-A",
                "owner_login": "alice",
                "auto_rotate": false,
                "invalidated": false,
                "expires_at": "2099-01-01T00:00:00Z"
            }))
            .unwrap(),
        )
        .unwrap();
        fs::write(
            agy_pids.join(my_pid.to_string()),
            serde_json::to_vec(&json!({
                "pid": my_pid,
                "herdr_pane_id": "pane-shared-1"
            }))
            .unwrap(),
        )
        .unwrap();

        // Simulate a nested ephemeral Claude child on seat-B (owner bob) with its OWN live
        // pane-less PID record AND inheriting HERDR_PANE_ID=pane-shared-1 from the agy parent.
        let mut env = BTreeMap::new();
        env.insert(
            "PDD_STATE_DIR".to_string(),
            state_dir.to_string_lossy().into_owned(),
        );
        env.insert(
            "HOME".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );
        let cl_rt = shared_claude_runtime_dir(&env, None);
        let cl_pids = cl_rt.join("pids");
        fs::create_dir_all(&cl_pids).unwrap();
        fs::write(
            cl_rt.join("lease.json"),
            serde_json::to_vec(&json!({
                "lease_id": "lse_cl_ephemeral",
                "account_id": "acc_cl_B",
                "label": "seat-B",
                "owner_login": "bob",
                "auto_rotate": true,
                "expires_at": "2099-01-01T00:00:00Z"
            }))
            .unwrap(),
        )
        .unwrap();
        fs::write(
            cl_pids.join(my_pid.to_string()),
            serde_json::to_vec(&json!({
                "pid": my_pid,
                "lease_id": "lse_cl_ephemeral"
            }))
            .unwrap(),
        )
        .unwrap();
        env.insert("HERDR_PANE_ID".to_string(), "pane-shared-1".to_string());
        env.insert("PDD_ACTIVE_SEAT".to_string(), "seat-B".to_string());
        env.insert("PDD_ACTIVE_ACCOUNT_OWNER".to_string(), "bob".to_string());

        let res = run_whoami_command(None, true, &env, crate::core::types::now_epoch_ms());
        assert_eq!(res.exit_code, 0);
        let parsed: Value = serde_json::from_str(&res.message).unwrap();
        let cp = &parsed["current_pane"];
        // Every field of current_pane MUST come from the single matched live session (seat-A / alice / agy),
        // NEVER mixing seat-B/bob onto agy's acc_agy_A/pid!
        assert_eq!(cp["provider"], "agy");
        assert_eq!(cp["seat"], "seat-A");
        assert_eq!(cp["account_id"], "acc_agy_A");
        assert_eq!(cp["owner_login"], "alice");
        assert_eq!(cp["pid"], my_pid);
        assert_eq!(cp["mode"], "pinned");
        assert_eq!(cp["herdr_pane"], "pane-shared-1");
    }

    #[test]
    fn whoami_disambiguates_duplicate_labels_and_plain_terminal_never_claims_other_herdr_pane() {
        let tmp = tempdir().unwrap();
        let state_dir = tmp.path().join("state");
        let my_pid = std::process::id();
        let now_ms = crate::core::types::now_epoch_ms();

        let mut base_env = BTreeMap::new();
        base_env.insert(
            "PDD_STATE_DIR".to_string(),
            state_dir.to_string_lossy().into_owned(),
        );
        base_env.insert(
            "HOME".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );

        let codex_rt = shared_codex_runtime_dir_path(&base_env, None, None);
        let codex_pids = codex_rt.join("pids");
        fs::create_dir_all(&codex_pids).unwrap();
        fs::write(
            codex_rt.join("lease.json"),
            serde_json::to_vec(&json!({
                "lease_id": "lse_cx_team",
                "account_id": "acc_cx_team",
                "label": "team",
                "owner_login": "alice",
                "auto_rotate": true,
                "expires_at": "2099-01-01T00:00:00Z"
            }))
            .unwrap(),
        )
        .unwrap();
        fs::write(
            codex_pids.join(my_pid.to_string()),
            serde_json::to_vec(&json!({ "pid": my_pid, "lease_id": "lse_cx_team" })).unwrap(),
        )
        .unwrap();

        let agy_dir = state_dir.join("agy-runtime").join("lease-2222");
        let agy_pids = agy_dir.join("pids");
        fs::create_dir_all(&agy_pids).unwrap();
        fs::write(
            agy_dir.join("lease.json"),
            serde_json::to_vec(&json!({
                "lease_id": "lse_agy_team",
                "account_id": "acc_agy_team",
                "label": "team",
                "owner_login": "bob",
                "auto_rotate": true,
                "invalidated": false,
                "expires_at": "2099-01-01T00:00:00Z"
            }))
            .unwrap(),
        )
        .unwrap();
        fs::write(
            agy_pids.join(my_pid.to_string()),
            serde_json::to_vec(&json!({ "pid": my_pid })).unwrap(),
        )
        .unwrap();

        let cl_rt = shared_claude_runtime_dir(&base_env, None);
        let cl_pids = cl_rt.join("pids");
        fs::create_dir_all(&cl_pids).unwrap();
        fs::write(
            cl_rt.join("lease.json"),
            serde_json::to_vec(&json!({
                "lease_id": "lse_cl_shared",
                "account_id": "acc_cl_shared",
                "label": "shared-cl",
                "owner_login": "carol",
                "auto_rotate": true,
                "expires_at": "2099-01-01T00:00:00Z"
            }))
            .unwrap(),
        )
        .unwrap();
        fs::write(
            cl_pids.join(my_pid.to_string()),
            serde_json::to_vec(&json!({
                "pid": my_pid,
                "lease_id": "lse_cl_shared",
                "herdr_pane_id": "pane-7"
            }))
            .unwrap(),
        )
        .unwrap();

        // Assert every seeded runtime fixture is actually discovered before testing selection.
        let discovered = collect_live_local_sessions(&base_env, now_ms);
        assert!(
            discovered
                .iter()
                .any(|s| s.provider == "codex" && s.account_id.as_deref() == Some("acc_cx_team")),
            "expected codex fixture to be discovered: {discovered:?}"
        );
        assert!(
            discovered
                .iter()
                .any(|s| s.provider == "agy" && s.account_id.as_deref() == Some("acc_agy_team")),
            "expected agy fixture to be discovered: {discovered:?}"
        );
        assert!(
            discovered.iter().any(|s| s.provider == "claude"
                && s.account_id.as_deref() == Some("acc_cl_shared")
                && s.herdr_pane.as_deref() == Some("pane-7")),
            "expected claude fixture with pane-7 to be discovered: {discovered:?}"
        );

        let mut env1 = base_env.clone();
        env1.insert("PDD_ACTIVE_SEAT".to_string(), "team".to_string());
        env1.insert("PDD_ACTIVE_ACCOUNT_OWNER".to_string(), "bob".to_string());
        env1.insert("HERDR_PDD_WRAPPER".to_string(), "agy".to_string());
        let res1 = run_whoami_command(None, true, &env1, now_ms);
        assert_eq!(res1.exit_code, 0);
        let parsed1: Value = serde_json::from_str(&res1.message).unwrap();
        assert_eq!(parsed1["current_pane"]["provider"], "agy");
        assert_eq!(parsed1["current_pane"]["account_id"], "acc_agy_team");
        assert_eq!(parsed1["current_pane"]["owner_login"], "bob");

        // Plain terminal with PDD_ACTIVE_SEAT=shared-cl must never claim pane-7's Claude session.
        let mut env2 = base_env.clone();
        env2.insert("PDD_ACTIVE_SEAT".to_string(), "shared-cl".to_string());
        env2.insert("PDD_ACTIVE_ACCOUNT_OWNER".to_string(), "carol".to_string());
        let res2 = run_whoami_command(None, true, &env2, now_ms);
        assert_eq!(res2.exit_code, 0);
        let parsed2: Value = serde_json::from_str(&res2.message).unwrap();
        assert_eq!(parsed2["current_pane"]["provider"], "claude");
        assert_eq!(parsed2["current_pane"]["seat"], "shared-cl");
        assert!(
            parsed2["current_pane"]["herdr_pane"].is_null(),
            "plain terminal must never inherit another window's Herdr pane-7: {}",
            parsed2["current_pane"]
        );

        // Plain Claude terminal (PDD_ACTIVE_SEAT=team, owner=bob, no HERDR_PDD_WRAPPER)
        // filtered with `--provider codex` must NEVER claim Alice's Codex `team` seat.
        let mut env3 = base_env.clone();
        env3.insert("PDD_ACTIVE_SEAT".to_string(), "team".to_string());
        env3.insert("PDD_ACTIVE_ACCOUNT_OWNER".to_string(), "bob".to_string());
        let res3 = run_whoami_command(Some("codex"), true, &env3, now_ms);
        assert_eq!(res3.exit_code, 0);
        let parsed3: Value = serde_json::from_str(&res3.message).unwrap();
        assert!(
            parsed3["current_pane"].is_null(),
            "plain Claude terminal with --provider codex must not claim Alice's Codex seat: {}",
            parsed3["current_pane"]
        );

        // Two ambiguous plain-terminal Claude sessions on the same account (one pinned, one shared)
        // must fall back to env-only rather than fabricating an arbitrary PID/mode.
        let cl_pin_a = resolve_claude_runtime_root(&base_env).join("pdd-claude-pin-a");
        let cl_pin_b = resolve_claude_runtime_root(&base_env).join("pdd-claude-pin-b");
        for (dir, mode_flag) in [(&cl_pin_a, false), (&cl_pin_b, false)] {
            fs::create_dir_all(dir.join("pids")).unwrap();
            fs::write(
                dir.join("lease.json"),
                serde_json::to_vec(&json!({
                    "lease_id": "lse_cl_dup",
                    "account_id": "acc_cl_dup",
                    "label": "dup-cl",
                    "owner_login": "dave",
                    "auto_rotate": mode_flag,
                    "expires_at": "2099-01-01T00:00:00Z"
                }))
                .unwrap(),
            )
            .unwrap();
            fs::write(
                dir.join("pids").join(my_pid.to_string()),
                serde_json::to_vec(&json!({ "pid": my_pid, "lease_id": "lse_cl_dup" })).unwrap(),
            )
            .unwrap();
        }
        let discovered_dup = collect_live_local_sessions(&base_env, now_ms);
        assert_eq!(
            discovered_dup
                .iter()
                .filter(|s| s.provider == "claude" && s.label == "dup-cl")
                .count(),
            2,
            "expected two live Claude sessions on dup-cl: {discovered_dup:?}"
        );
        let mut env4 = base_env;
        env4.insert("PDD_ACTIVE_SEAT".to_string(), "dup-cl".to_string());
        env4.insert("PDD_ACTIVE_ACCOUNT_OWNER".to_string(), "dave".to_string());
        let res4 = run_whoami_command(None, true, &env4, now_ms);
        assert_eq!(res4.exit_code, 0);
        let parsed4: Value = serde_json::from_str(&res4.message).unwrap();
        assert_eq!(parsed4["current_pane"]["provider"], "claude");
        assert_eq!(parsed4["current_pane"]["seat"], "dup-cl");
        assert!(
            parsed4["current_pane"]["pid"].is_null(),
            "ambiguous duplicate sessions must not fabricate a PID: {}",
            parsed4["current_pane"]
        );
        assert!(
            parsed4["current_pane"]["mode"].is_null(),
            "ambiguous duplicate sessions must not fabricate a mode: {}",
            parsed4["current_pane"]
        );

        // Ambiguous Herdr pane ownership (2+ live sessions on the same HERDR_PANE_ID) must NOT
        // fall through to a pane-less ephemeral Claude child matching PDD_ACTIVE_SEAT.
        let ambig_a = resolve_claude_runtime_root(&env4).join("pdd-claude-pin-ambig-a");
        let ambig_b = resolve_claude_runtime_root(&env4).join("pdd-claude-pin-ambig-b");
        let eph_cl = resolve_claude_runtime_root(&env4).join("pdd-claude-pin-eph-only");
        for (dir, label, owner, pane) in [
            (&ambig_a, "owner-a", "alice", Some("pane-ambig")),
            (&ambig_b, "owner-b", "erin", Some("pane-ambig")),
            (&eph_cl, "eph-child-cl", "erin", None),
        ] {
            fs::create_dir_all(dir.join("pids")).unwrap();
            let mut rec = json!({
                "lease_id": format!("lse_{label}"),
                "account_id": format!("acc_{label}"),
                "label": label,
                "owner_login": owner,
                "auto_rotate": false,
                "pid": my_pid,
                "expires_at": "2099-01-01T00:00:00.000Z"
            });
            if let Some(p) = pane {
                rec["herdr_pane_id"] = json!(p);
            }
            fs::write(dir.join("lease.json"), serde_json::to_vec(&rec).unwrap()).unwrap();
        }
        let mut env5 = env4;
        env5.insert("HERDR_PANE_ID".to_string(), "pane-ambig".to_string());
        env5.insert("PDD_ACTIVE_SEAT".to_string(), "eph-child-cl".to_string());
        env5.insert("PDD_ACTIVE_ACCOUNT_OWNER".to_string(), "erin".to_string());
        let res5 = run_whoami_command(None, true, &env5, now_ms);
        assert_eq!(res5.exit_code, 0);
        let parsed5: Value = serde_json::from_str(&res5.message).unwrap();
        assert!(
            parsed5["current_pane"]["pid"].is_null(),
            "ambiguous pane ownership must not fall through to pane-less ephemeral child: {}",
            parsed5["current_pane"]
        );
        assert!(
            parsed5["current_pane"]["account_id"].is_null(),
            "ambiguous pane ownership must stay env-only instead of picking pane-less child: {}",
            parsed5["current_pane"]
        );
    }
}
