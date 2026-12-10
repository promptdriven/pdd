// Prompt: prompts/cli/pdd-agy.prompt.md

//! Pure model-group-aware Antigravity (`pdd agy`) seat evaluation and ranking.

use crate::cli::import_auth::strip_ansi_text;
use crate::core::types::{iso_from_epoch_ms, parse_iso_to_epoch_ms};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeSet;
use std::sync::OnceLock;

/// Any known remaining quota at or below this percentage (e.g., `0.8%` weekly
/// remaining displayed as `0%` in `pdd accounts list`) is treated as depleted.
pub(crate) const DEPLETED_REMAINING_FLOOR_PCT: f64 = 1.0;

/// Default local model-group cooldown duration when no reset timestamp is
/// supplied by the quota error or cached account buckets (15 minutes).
pub(crate) const DEFAULT_GROUP_COOLING_MS: i64 = 15 * 60 * 1000;
const MAX_GROUP_COOLING_MS: i64 = 7 * 24 * 60 * 60 * 1000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum AgyModelGroup {
    Gemini,
    ClaudeGpt,
}

impl AgyModelGroup {
    pub(crate) fn display_name(self) -> &'static str {
        match self {
            Self::Gemini => "Gemini",
            Self::ClaudeGpt => "Claude/GPT",
        }
    }

    pub(crate) fn other(self) -> Self {
        match self {
            Self::Gemini => Self::ClaudeGpt,
            Self::ClaudeGpt => Self::Gemini,
        }
    }
}

pub(crate) type GroupCoolingSet = BTreeSet<(String, AgyModelGroup)>;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct GroupCoolingEntry {
    pub(crate) account_id: String,
    pub(crate) model_group: AgyModelGroup,
    pub(crate) marked_at: String,
    pub(crate) until: String,
    #[serde(default)]
    pub(crate) reason: String,
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct GroupCoolingStore {
    #[serde(default)]
    pub(crate) entries: Vec<GroupCoolingEntry>,
}

impl GroupCoolingStore {
    pub(crate) fn prune_expired(&mut self, now_ms: i64) {
        self.entries.retain(|entry| {
            !entry.account_id.is_empty()
                && parse_iso_to_epoch_ms(&entry.until).is_some_and(|until| until > now_ms)
        });
    }

    pub(crate) fn record(
        &mut self,
        account_id: &str,
        model_group: AgyModelGroup,
        now_ms: i64,
        until_ms: i64,
        reason: &str,
    ) {
        if account_id.is_empty() {
            return;
        }
        self.prune_expired(now_ms);
        let bounded_until = until_ms
            .max(now_ms + 1_000)
            .min(now_ms + MAX_GROUP_COOLING_MS);
        let clean_reason = reason.trim().chars().take(240).collect::<String>();
        self.entries
            .retain(|e| !(e.account_id == account_id && e.model_group == model_group));
        self.entries.push(GroupCoolingEntry {
            account_id: account_id.to_string(),
            model_group,
            marked_at: iso_from_epoch_ms(now_ms),
            until: iso_from_epoch_ms(bounded_until),
            reason: clean_reason,
        });
    }

    pub(crate) fn active_cooling_pairs(
        &self,
        accounts: Option<&[Value]>,
        now_ms: i64,
    ) -> GroupCoolingSet {
        let mut out = GroupCoolingSet::new();
        for entry in &self.entries {
            if entry.account_id.is_empty() {
                continue;
            }
            let Some(until_ms) = parse_iso_to_epoch_ms(&entry.until) else {
                continue;
            };
            if until_ms <= now_ms {
                continue;
            }
            if let (Some(list), Some(marked_ms)) =
                (accounts, parse_iso_to_epoch_ms(&entry.marked_at))
            {
                if let Some(acc) = list.iter().find(|a| {
                    a["provider"] == "agy" && account_id(a) == Some(entry.account_id.as_str())
                }) {
                    let quota_as_of_ms = acc
                        .get("quota_as_of")
                        .and_then(Value::as_str)
                        .and_then(parse_iso_to_epoch_ms);
                    if quota_as_of_ms.is_some_and(|as_of| as_of > marked_ms)
                        && !extract_group_quota(acc, entry.model_group).is_depleted()
                    {
                        continue;
                    }
                }
            }
            out.insert((entry.account_id.clone(), entry.model_group));
        }
        out
    }
}

pub(crate) fn compute_group_cooldown_until_ms(
    reason: &str,
    account: Option<&Value>,
    group: AgyModelGroup,
    now_ms: i64,
) -> i64 {
    static ISO_RE: OnceLock<Regex> = OnceLock::new();
    static WEEKLY_RE: OnceLock<Regex> = OnceLock::new();
    let iso_re = ISO_RE.get_or_init(|| {
        Regex::new(r"\b(20\d{2}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z)\b").expect("iso re")
    });
    if let Some(iso_ms) = iso_re
        .captures(reason)
        .and_then(|c| c.get(1))
        .and_then(|m| parse_iso_to_epoch_ms(m.as_str()))
        .filter(|&ts| ts > now_ms)
    {
        return iso_ms.min(now_ms + MAX_GROUP_COOLING_MS);
    }
    if let Some(acc) = account {
        let wants_weekly = WEEKLY_RE
            .get_or_init(|| Regex::new(r"(?i)weekly|7[ -]?day|seven[ -]?day").expect("weekly re"))
            .is_match(reason);
        if let Some(groups) = acc.get("agy_quota_groups").and_then(Value::as_array) {
            if let Some(entry) = groups.iter().find(|item| {
                item.get("name")
                    .and_then(Value::as_str)
                    .is_some_and(|name| group_name_matches(name, group))
            }) {
                let buckets = entry
                    .get("buckets")
                    .and_then(Value::as_array)
                    .map_or(&[][..], Vec::as_slice);
                let preferred_windows: &[&str] = if wants_weekly {
                    &["weekly", "week", "7d", "5h", "5_hour", "five_hour"]
                } else {
                    &["5h", "5_hour", "five_hour", "weekly", "week", "7d"]
                };
                for alias in preferred_windows {
                    if let Some(ts) = buckets
                        .iter()
                        .find(|b| {
                            b.get("window")
                                .and_then(Value::as_str)
                                .is_some_and(|w| w.eq_ignore_ascii_case(alias))
                        })
                        .and_then(|b| b.get("reset_time"))
                        .and_then(Value::as_str)
                        .and_then(parse_iso_to_epoch_ms)
                        .filter(|&ts| ts > now_ms)
                    {
                        return ts.min(now_ms + MAX_GROUP_COOLING_MS);
                    }
                }
            }
        }
    }
    now_ms + DEFAULT_GROUP_COOLING_MS
}

/// Only send an account-wide `POST /v1/accounts/{id}/usage-report` (`limit_reached: true`)
/// when no other Antigravity model group on the seat is known to be healthy.
/// This ensures exhausting Gemini never wipes healthy Claude/GPT quota on Cloud (and vice versa).
pub(crate) fn should_report_account_wide_exhaustion(
    account: Option<&Value>,
    exhausted_group: AgyModelGroup,
    active_cooling: &GroupCoolingSet,
) -> bool {
    let Some(acc) = account else {
        return true;
    };
    let Some(groups) = acc.get("agy_quota_groups").and_then(Value::as_array) else {
        return true;
    };
    let other_group = exhausted_group.other();
    let has_other_group = groups.iter().any(|item| {
        item.get("name")
            .and_then(Value::as_str)
            .is_some_and(|name| group_name_matches(name, other_group))
    });
    if !has_other_group {
        return true;
    }
    let other_cooling =
        account_id(acc).is_some_and(|id| active_cooling.contains(&(id.to_string(), other_group)));
    let other_depleted = extract_group_quota(acc, other_group).is_depleted();
    other_cooling || other_depleted
}

#[derive(Debug, Default, Clone, Copy, PartialEq)]
pub(crate) struct GroupQuota {
    pub(crate) five_hour_left: Option<f64>,
    pub(crate) weekly_left: Option<f64>,
    pub(crate) weekly_reset_ms: Option<i64>,
}

impl GroupQuota {
    pub(crate) fn is_depleted(self) -> bool {
        self.five_hour_left
            .is_some_and(|pct| pct <= DEPLETED_REMAINING_FLOOR_PCT)
            || self
                .weekly_left
                .is_some_and(|pct| pct <= DEPLETED_REMAINING_FLOOR_PCT)
    }

    pub(crate) fn effective_left_pct(self) -> Option<i64> {
        let min_pct = match (self.five_hour_left, self.weekly_left) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        min_pct.map(|pct| pct.round().clamp(0.0, 100.0) as i64)
    }
}

/// Inspect forwarded Antigravity arguments (up to `--`) for `--model` / `-m`
/// and map the requested model name to its Antigravity quota group.
pub(crate) fn parse_requested_model_group(rest_args: &[String]) -> Option<AgyModelGroup> {
    let mut last_model: Option<&str> = None;
    let mut idx = 0usize;
    while idx < rest_args.len() {
        let token = rest_args[idx].as_str();
        if token == "--" {
            break;
        }
        if matches!(token, "--model" | "-m") {
            if let Some(next) = rest_args.get(idx + 1).map(String::as_str) {
                if next != "--" {
                    last_model = Some(next);
                    idx += 2;
                    continue;
                }
            }
        } else if let Some(val) = token
            .strip_prefix("--model=")
            .or_else(|| token.strip_prefix("-m="))
        {
            last_model = Some(val);
        }
        idx += 1;
    }
    classify_model_name(last_model?)
}

pub(crate) fn classify_model_name(raw: &str) -> Option<AgyModelGroup> {
    let lower = raw.trim().to_ascii_lowercase();
    if lower.is_empty() {
        return None;
    }
    if lower.contains("gemini") {
        Some(AgyModelGroup::Gemini)
    } else if lower.contains("claude") || lower.contains("gpt") {
        Some(AgyModelGroup::ClaudeGpt)
    } else {
        None
    }
}

fn group_name_matches(name: &str, group: AgyModelGroup) -> bool {
    let lower = name.trim().to_ascii_lowercase();
    match group {
        AgyModelGroup::Gemini => lower.contains("gemini"),
        AgyModelGroup::ClaudeGpt => lower.contains("claude") || lower.contains("gpt"),
    }
}

fn bucket_remaining_pct(bucket: &Value) -> Option<f64> {
    if let Some(rem) = bucket
        .get("remaining_percent")
        .and_then(Value::as_f64)
        .filter(|v| v.is_finite())
    {
        return Some(rem.clamp(0.0, 100.0));
    }
    bucket
        .get("used_percent")
        .and_then(Value::as_f64)
        .filter(|v| v.is_finite())
        .map(|used| (100.0 - used).clamp(0.0, 100.0))
}

fn fallback_account_quota(account: &Value) -> GroupQuota {
    let left_from_used = |key: &str| {
        account
            .get(key)
            .and_then(Value::as_f64)
            .filter(|v| v.is_finite())
            .map(|used| (100.0 - used).clamp(0.0, 100.0))
    };
    GroupQuota {
        five_hour_left: left_from_used("five_hour_used_percent"),
        weekly_left: left_from_used("weekly_used_percent"),
        weekly_reset_ms: account
            .get("weekly_reset_at")
            .and_then(Value::as_str)
            .and_then(parse_iso_to_epoch_ms),
    }
}

/// Extract the `5h` and `weekly` remaining percentages and weekly reset timestamp
/// for a specific Antigravity quota group, falling back to account-level fields
/// when `agy_quota_groups` does not supply a matching entry.
pub(crate) fn extract_group_quota(account: &Value, group: AgyModelGroup) -> GroupQuota {
    let Some(groups) = account.get("agy_quota_groups").and_then(Value::as_array) else {
        return fallback_account_quota(account);
    };
    let Some(entry) = groups.iter().find(|item| {
        item.get("name")
            .and_then(Value::as_str)
            .is_some_and(|name| group_name_matches(name, group))
    }) else {
        return fallback_account_quota(account);
    };
    let buckets = entry
        .get("buckets")
        .and_then(Value::as_array)
        .map_or(&[][..], Vec::as_slice);
    let find_bucket = |aliases: &[&str]| {
        buckets.iter().find(|bucket| {
            bucket
                .get("window")
                .and_then(Value::as_str)
                .is_some_and(|w| aliases.iter().any(|a| w.eq_ignore_ascii_case(a)))
        })
    };
    let five = find_bucket(&["5h", "5_hour", "five_hour"]);
    let week = find_bucket(&["weekly", "week", "7d"]);
    GroupQuota {
        five_hour_left: five.and_then(bucket_remaining_pct),
        weekly_left: week.and_then(bucket_remaining_pct),
        weekly_reset_ms: week
            .and_then(|b| b.get("reset_time"))
            .and_then(Value::as_str)
            .and_then(parse_iso_to_epoch_ms)
            .or_else(|| {
                account
                    .get("weekly_reset_at")
                    .and_then(Value::as_str)
                    .and_then(parse_iso_to_epoch_ms)
            }),
    }
}

pub(crate) fn account_base_unusable(account: &Value) -> bool {
    matches!(
        account["state"].as_str(),
        Some("cooling" | "paused" | "reauth_required" | "removed" | "revoked")
    ) || account["revoked"] == true
        || account["limit_reached"] == true
}

fn is_group_locally_cooling(
    account: &Value,
    group: AgyModelGroup,
    cooling: &GroupCoolingSet,
) -> bool {
    account_id(account).is_some_and(|id| cooling.contains(&(id.to_string(), group)))
}

fn is_group_depleted_or_cooling(
    account: &Value,
    group: AgyModelGroup,
    cooling: &GroupCoolingSet,
) -> bool {
    is_group_locally_cooling(account, group, cooling)
        || extract_group_quota(account, group).is_depleted()
}

pub(crate) fn account_unusable_for_group_with_cooling(
    account: &Value,
    group: AgyModelGroup,
    cooling: &GroupCoolingSet,
) -> bool {
    account_base_unusable(account) || is_group_depleted_or_cooling(account, group, cooling)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AgySelectionPlan {
    pub(crate) preferred_account_id: Option<String>,
    pub(crate) skip_account_ids: Vec<String>,
    pub(crate) used_gemini_fallback: bool,
    /// Secondary skip list when the primary tier (e.g. depleted-Gemini Claude
    /// seats, or Gemini-healthy seats on plain launch) turns out cooling live.
    pub(crate) fallback_skip_account_ids: Option<Vec<String>>,
    pub(crate) fallback_is_gemini_exhausted: bool,
}

fn account_id(account: &Value) -> Option<&str> {
    account
        .get("account_id")
        .and_then(Value::as_str)
        .filter(|id| !id.is_empty())
}

type CandidateRankKey = (bool, bool, i64, i64, i64);

fn candidate_rank_key(
    acc: &Value,
    group: AgyModelGroup,
    pinned_default_id: Option<&str>,
    prefer_also_claude: bool,
    cooling: &GroupCoolingSet,
) -> CandidateRankKey {
    let is_pinned = pinned_default_id.is_some_and(|pin| account_id(acc) == Some(pin));
    let also_claude =
        prefer_also_claude && !is_group_depleted_or_cooling(acc, AgyModelGroup::ClaudeGpt, cooling);
    let quota = extract_group_quota(acc, group);
    let reset = quota.weekly_reset_ms.unwrap_or(i64::MAX);
    let week_rank = quota
        .weekly_left
        .map_or(i64::MAX, |pct| -((pct * 100.0).round() as i64));
    let five_rank = quota
        .five_hour_left
        .map_or(i64::MAX, |pct| -((pct * 100.0).round() as i64));
    (!is_pinned, !also_claude, reset, week_rank, five_rank)
}

fn pick_preferred_account_id(
    candidates: &[(usize, &Value)],
    group: AgyModelGroup,
    pinned_default_id: Option<&str>,
    prefer_also_claude: bool,
    cooling: &GroupCoolingSet,
) -> Option<String> {
    if candidates.is_empty() {
        return None;
    }
    let mut ranked: Vec<(CandidateRankKey, usize, &Value)> = candidates
        .iter()
        .map(|(idx, acc)| {
            (
                candidate_rank_key(acc, group, pinned_default_id, prefer_also_claude, cooling),
                *idx,
                *acc,
            )
        })
        .collect();
    ranked.sort_by_key(|(key, idx, _)| (*key, *idx));
    // If multiple seats are completely tied on rank key (e.g. no quota telemetry
    // and no persistent pin), leave `current_account_id` unset so Cloud chooses.
    if ranked.len() > 1 && ranked[0].0 == ranked[1].0 {
        return None;
    }
    account_id(ranked[0].2).map(String::from)
}

fn skip_ids_outside(all_agy: &[(usize, &Value)], allowed: &[(usize, &Value)]) -> Vec<String> {
    let mut skip = Vec::new();
    for (_, acc) in all_agy {
        let Some(id) = account_id(acc) else {
            continue;
        };
        if !allowed.iter().any(|(_, a)| account_id(a) == Some(id))
            && !skip.iter().any(|existing| existing == id)
        {
            skip.push(id.to_string());
        }
    }
    skip
}

/// Compute the deterministic model-group-aware selection plan for an unpinned
/// `pdd agy` launch.
#[cfg(test)]
pub(crate) fn select_agy_candidate(
    accounts: &[Value],
    requested: Option<AgyModelGroup>,
    pinned_default_id: Option<&str>,
) -> AgySelectionPlan {
    select_agy_candidate_with_cooling(
        accounts,
        requested,
        pinned_default_id,
        &GroupCoolingSet::new(),
    )
}

pub(crate) fn select_agy_candidate_with_cooling(
    accounts: &[Value],
    requested: Option<AgyModelGroup>,
    pinned_default_id: Option<&str>,
    cooling: &GroupCoolingSet,
) -> AgySelectionPlan {
    let all_agy: Vec<(usize, &Value)> = accounts
        .iter()
        .enumerate()
        .filter(|(_, acc)| acc["provider"] == "agy")
        .collect();
    let usable_base: Vec<(usize, &Value)> = all_agy
        .iter()
        .copied()
        .filter(|(_, acc)| !account_base_unusable(acc))
        .collect();

    match requested {
        Some(AgyModelGroup::Gemini) => {
            let healthy: Vec<_> = all_agy
                .iter()
                .copied()
                .filter(|(_, acc)| {
                    !account_unusable_for_group_with_cooling(acc, AgyModelGroup::Gemini, cooling)
                })
                .collect();
            let preferred_account_id = pick_preferred_account_id(
                &healthy,
                AgyModelGroup::Gemini,
                pinned_default_id,
                false,
                cooling,
            );
            let skip_account_ids = if healthy.is_empty() {
                Vec::new()
            } else {
                skip_ids_outside(&all_agy, &healthy)
            };
            AgySelectionPlan {
                preferred_account_id,
                skip_account_ids,
                used_gemini_fallback: false,
                fallback_skip_account_ids: None,
                fallback_is_gemini_exhausted: false,
            }
        }
        Some(AgyModelGroup::ClaudeGpt) => {
            let claude_healthy: Vec<_> = usable_base
                .iter()
                .copied()
                .filter(|(_, acc)| {
                    !is_group_depleted_or_cooling(acc, AgyModelGroup::ClaudeGpt, cooling)
                })
                .collect();
            let depleted_gemini: Vec<_> = claude_healthy
                .iter()
                .copied()
                .filter(|(_, acc)| {
                    is_group_depleted_or_cooling(acc, AgyModelGroup::Gemini, cooling)
                })
                .collect();
            if !depleted_gemini.is_empty() {
                let preferred_account_id = pick_preferred_account_id(
                    &depleted_gemini,
                    AgyModelGroup::ClaudeGpt,
                    pinned_default_id,
                    false,
                    cooling,
                );
                let fallback_skip = (claude_healthy.len() > depleted_gemini.len())
                    .then(|| skip_ids_outside(&all_agy, &claude_healthy));
                AgySelectionPlan {
                    preferred_account_id,
                    skip_account_ids: skip_ids_outside(&all_agy, &depleted_gemini),
                    used_gemini_fallback: false,
                    fallback_skip_account_ids: fallback_skip,
                    fallback_is_gemini_exhausted: false,
                }
            } else {
                let preferred_account_id = pick_preferred_account_id(
                    &claude_healthy,
                    AgyModelGroup::ClaudeGpt,
                    pinned_default_id,
                    false,
                    cooling,
                );
                let skip_account_ids = if claude_healthy.is_empty() {
                    Vec::new()
                } else {
                    skip_ids_outside(&all_agy, &claude_healthy)
                };
                AgySelectionPlan {
                    preferred_account_id,
                    skip_account_ids,
                    used_gemini_fallback: false,
                    fallback_skip_account_ids: None,
                    fallback_is_gemini_exhausted: false,
                }
            }
        }
        None => {
            let gemini_healthy: Vec<_> = usable_base
                .iter()
                .copied()
                .filter(|(_, acc)| {
                    !is_group_depleted_or_cooling(acc, AgyModelGroup::Gemini, cooling)
                })
                .collect();
            if !gemini_healthy.is_empty() {
                let preferred_account_id = pick_preferred_account_id(
                    &gemini_healthy,
                    AgyModelGroup::Gemini,
                    pinned_default_id,
                    true,
                    cooling,
                );
                let claude_only: Vec<_> = usable_base
                    .iter()
                    .copied()
                    .filter(|(_, acc)| {
                        is_group_depleted_or_cooling(acc, AgyModelGroup::Gemini, cooling)
                            && !is_group_depleted_or_cooling(acc, AgyModelGroup::ClaudeGpt, cooling)
                    })
                    .collect();
                let fallback_skip =
                    (!claude_only.is_empty()).then(|| skip_ids_outside(&all_agy, &claude_only));
                AgySelectionPlan {
                    preferred_account_id,
                    skip_account_ids: skip_ids_outside(&all_agy, &gemini_healthy),
                    used_gemini_fallback: false,
                    fallback_skip_account_ids: fallback_skip,
                    fallback_is_gemini_exhausted: !claude_only.is_empty(),
                }
            } else {
                let claude_healthy: Vec<_> = usable_base
                    .iter()
                    .copied()
                    .filter(|(_, acc)| {
                        !is_group_depleted_or_cooling(acc, AgyModelGroup::ClaudeGpt, cooling)
                    })
                    .collect();
                let preferred_account_id = pick_preferred_account_id(
                    &claude_healthy,
                    AgyModelGroup::ClaudeGpt,
                    pinned_default_id,
                    false,
                    cooling,
                );
                let skip_account_ids = if claude_healthy.is_empty() {
                    Vec::new()
                } else {
                    skip_ids_outside(&all_agy, &claude_healthy)
                };
                AgySelectionPlan {
                    preferred_account_id,
                    skip_account_ids,
                    used_gemini_fallback: !claude_healthy.is_empty(),
                    fallback_skip_account_ids: None,
                    fallback_is_gemini_exhausted: false,
                }
            }
        }
    }
}

/// Select the next ready Antigravity candidate strictly within `target_group`
/// for a live mid-session rotation, excluding all `tried_account_ids` and any
/// seat depleted or locally cooling for `target_group`. Returns `None` when no
/// remaining seat has usable quota for `target_group`.
pub(crate) fn select_agy_rotation_candidate(
    accounts: &[Value],
    target_group: AgyModelGroup,
    tried_account_ids: &[String],
    cooling: &GroupCoolingSet,
    pinned_default_id: Option<&str>,
    prefer_also_claude: bool,
) -> Option<AgySelectionPlan> {
    let all_agy: Vec<(usize, &Value)> = accounts
        .iter()
        .enumerate()
        .filter(|(_, acc)| acc["provider"] == "agy")
        .collect();
    if all_agy.is_empty() {
        return None;
    }
    let eligible: Vec<(usize, &Value)> = all_agy
        .iter()
        .copied()
        .filter(|(_, acc)| {
            account_id(acc).is_none_or(|id| !tried_account_ids.iter().any(|t| t == id))
                && !account_unusable_for_group_with_cooling(acc, target_group, cooling)
        })
        .collect();
    if eligible.is_empty() {
        return None;
    }

    let merge_skips = |allowed: &[(usize, &Value)]| -> Vec<String> {
        let mut skips = skip_ids_outside(&all_agy, allowed);
        for id in tried_account_ids {
            if !id.is_empty() && !skips.iter().any(|s| s == id) {
                skips.push(id.clone());
            }
        }
        skips
    };

    match target_group {
        AgyModelGroup::Gemini => {
            let preferred_account_id = pick_preferred_account_id(
                &eligible,
                AgyModelGroup::Gemini,
                pinned_default_id,
                prefer_also_claude,
                cooling,
            );
            Some(AgySelectionPlan {
                preferred_account_id,
                skip_account_ids: merge_skips(&eligible),
                used_gemini_fallback: false,
                fallback_skip_account_ids: None,
                fallback_is_gemini_exhausted: false,
            })
        }
        AgyModelGroup::ClaudeGpt => {
            let depleted_gemini: Vec<_> = eligible
                .iter()
                .copied()
                .filter(|(_, acc)| {
                    is_group_depleted_or_cooling(acc, AgyModelGroup::Gemini, cooling)
                })
                .collect();
            if !depleted_gemini.is_empty() {
                let preferred_account_id = pick_preferred_account_id(
                    &depleted_gemini,
                    AgyModelGroup::ClaudeGpt,
                    pinned_default_id,
                    false,
                    cooling,
                );
                let fallback_skip =
                    (eligible.len() > depleted_gemini.len()).then(|| merge_skips(&eligible));
                Some(AgySelectionPlan {
                    preferred_account_id,
                    skip_account_ids: merge_skips(&depleted_gemini),
                    used_gemini_fallback: false,
                    fallback_skip_account_ids: fallback_skip,
                    fallback_is_gemini_exhausted: false,
                })
            } else {
                let preferred_account_id = pick_preferred_account_id(
                    &eligible,
                    AgyModelGroup::ClaudeGpt,
                    pinned_default_id,
                    false,
                    cooling,
                );
                Some(AgySelectionPlan {
                    preferred_account_id,
                    skip_account_ids: merge_skips(&eligible),
                    used_gemini_fallback: false,
                    fallback_skip_account_ids: None,
                    fallback_is_gemini_exhausted: false,
                })
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SharedLeaseDisposition {
    Reuse,
    SkipPreserveShared,
    Invalidate,
}

/// Decide whether a live shared `agy` lease bound to `bound_account_id` can be
/// reused for this launch, skipped while preserving `shared.json` for other
/// matching sessions, or invalidated because it is labelless/unusable.
#[cfg(test)]
pub(crate) fn shared_lease_decision(
    bound_account_id: &str,
    accounts: &[Value],
    requested: Option<AgyModelGroup>,
    pinned_default_id: Option<&str>,
) -> SharedLeaseDisposition {
    shared_lease_decision_with_cooling(
        bound_account_id,
        accounts,
        requested,
        pinned_default_id,
        &GroupCoolingSet::new(),
    )
}

pub(crate) fn shared_lease_decision_with_cooling(
    bound_account_id: &str,
    accounts: &[Value],
    requested: Option<AgyModelGroup>,
    pinned_default_id: Option<&str>,
    cooling: &GroupCoolingSet,
) -> SharedLeaseDisposition {
    if bound_account_id.is_empty() {
        return SharedLeaseDisposition::Invalidate;
    }
    let Some(bound) = accounts
        .iter()
        .find(|acc| acc["provider"] == "agy" && account_id(acc) == Some(bound_account_id))
    else {
        return SharedLeaseDisposition::Invalidate;
    };
    if account_base_unusable(bound) {
        return SharedLeaseDisposition::Invalidate;
    }

    let plan = select_agy_candidate_with_cooling(accounts, requested, pinned_default_id, cooling);
    // If the user has a healthy persistent default pin for this target group
    // and the shared lease is on a different seat, switch without corrupting a
    // healthy shared seat unless it is unusable.
    if let Some(pin) = pinned_default_id {
        if plan.preferred_account_id.as_deref() == Some(pin) && bound_account_id != pin {
            return SharedLeaseDisposition::SkipPreserveShared;
        }
    }

    match requested {
        Some(AgyModelGroup::Gemini) => {
            if is_group_depleted_or_cooling(bound, AgyModelGroup::Gemini, cooling) {
                SharedLeaseDisposition::Invalidate
            } else {
                SharedLeaseDisposition::Reuse
            }
        }
        Some(AgyModelGroup::ClaudeGpt) => {
            if is_group_depleted_or_cooling(bound, AgyModelGroup::ClaudeGpt, cooling) {
                // If the shared lease is still healthy for Gemini, preserve it
                // for Gemini sessions while leasing a Claude-capable seat here.
                if !is_group_depleted_or_cooling(bound, AgyModelGroup::Gemini, cooling) {
                    SharedLeaseDisposition::SkipPreserveShared
                } else {
                    SharedLeaseDisposition::Invalidate
                }
            } else if plan
                .skip_account_ids
                .iter()
                .any(|id| id == bound_account_id)
            {
                // Bound seat has healthy Gemini, while a depleted-Gemini Claude
                // seat is preferred for `--model claude-*` to save Gemini.
                SharedLeaseDisposition::SkipPreserveShared
            } else {
                SharedLeaseDisposition::Reuse
            }
        }
        None => {
            let bound_gemini_ok =
                !is_group_depleted_or_cooling(bound, AgyModelGroup::Gemini, cooling);
            let bound_claude_fallback_ok = plan.used_gemini_fallback
                && !is_group_depleted_or_cooling(bound, AgyModelGroup::ClaudeGpt, cooling);
            if bound_gemini_ok || bound_claude_fallback_ok {
                SharedLeaseDisposition::Reuse
            } else {
                SharedLeaseDisposition::Invalidate
            }
        }
    }
}

const AGY_NON_LLM_SUBCOMMANDS: &[&str] = &[
    "acp",
    "agent",
    "agents",
    "changelog",
    "conversations",
    "help",
    "install",
    "mcp",
    "mic-serve",
    "models",
    "plugin",
    "plugins",
    "remote-control",
    "update",
    "usage",
];

const AGY_VALUE_FLAGS: &[&str] = &[
    "--add-dir",
    "--agent",
    "--conversation",
    "-r",
    "--resume",
    "--effort",
    "-i",
    "--prompt-interactive",
    "--input-format",
    "--json-schema",
    "--log-file",
    "--mode",
    "--model",
    "-m",
    "--output-format",
    "-p",
    "--print",
    "--prompt",
    "--print-timeout",
    "--project",
    "--settings",
];

const AGY_PRESERVED_VALUE_FLAGS: &[&str] = &[
    "--add-dir",
    "--agent",
    "--effort",
    "--log-file",
    "--mode",
    "--model",
    "-m",
    "--project",
    "--settings",
];

const AGY_PRESERVED_BOOL_FLAGS: &[&str] = &[
    "--dangerously-skip-permissions",
    "--remote-agent",
    "--remote-control",
    "--sandbox",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AgyInvocation {
    pub(crate) is_print_mode: bool,
    pub(crate) is_passthrough: bool,
    pub(crate) has_continue: bool,
    pub(crate) explicit_conversation_id: Option<String>,
}

pub(crate) fn inspect_agy_invocation(rest_args: &[String]) -> AgyInvocation {
    let mut is_print_mode = false;
    let mut is_passthrough = false;
    let mut has_continue = false;
    let mut explicit_conversation_id: Option<String> = None;
    let mut saw_subcommand = false;

    let mut i = 0usize;
    while i < rest_args.len() {
        let token = rest_args[i].as_str();
        if token == "--" {
            break;
        }
        if matches!(token, "-h" | "--help" | "-V" | "--version") {
            is_passthrough = true;
            i += 1;
            continue;
        }
        if matches!(token, "-c" | "--continue") {
            has_continue = true;
            i += 1;
            continue;
        }
        if matches!(token, "-p" | "--print" | "--prompt") {
            is_print_mode = true;
            i += 2;
            continue;
        }
        if token.starts_with("-p=")
            || token.starts_with("--print=")
            || token.starts_with("--prompt=")
        {
            is_print_mode = true;
            i += 1;
            continue;
        }
        if matches!(token, "--conversation" | "-r" | "--resume") {
            if let Some(val) = rest_args.get(i + 1).filter(|s| !s.is_empty() && *s != "--") {
                explicit_conversation_id = Some(val.clone());
            }
            i += 2;
            continue;
        }
        if let Some(val) = token
            .strip_prefix("--conversation=")
            .or_else(|| token.strip_prefix("-r="))
            .or_else(|| token.strip_prefix("--resume="))
        {
            if !val.is_empty() {
                explicit_conversation_id = Some(val.to_string());
            }
            i += 1;
            continue;
        }
        if token == "--input-format" {
            if rest_args
                .get(i + 1)
                .is_some_and(|v| v.eq_ignore_ascii_case("stream-json"))
            {
                is_passthrough = true;
            }
            i += 2;
            continue;
        }
        if let Some(val) = token.strip_prefix("--input-format=") {
            if val.eq_ignore_ascii_case("stream-json") {
                is_passthrough = true;
            }
            i += 1;
            continue;
        }
        if AGY_VALUE_FLAGS.contains(&token) {
            i += 2;
            continue;
        }
        if let Some((flag, _)) = token.split_once('=') {
            if AGY_VALUE_FLAGS.contains(&flag) {
                i += 1;
                continue;
            }
        }
        if token.starts_with('-') {
            i += 1;
            continue;
        }
        if !saw_subcommand {
            saw_subcommand = true;
            if AGY_NON_LLM_SUBCOMMANDS.contains(&token) {
                is_passthrough = true;
            }
        }
        i += 1;
    }

    AgyInvocation {
        is_print_mode,
        is_passthrough,
        has_continue,
        explicit_conversation_id,
    }
}

/// Build the Antigravity CLI arguments for resuming an interactive session after
/// mid-session quota rotation. Preserves session configuration flags (`--model`,
/// `--effort`, `--mode`, `--agent`, `--add-dir`, `--sandbox`, etc.) and resumes
/// via `--conversation <id>` (when known) or `--continue` (when `use_continue`
/// is true). When neither a conversation ID nor `--continue` applies (e.g., quota
/// hit before any conversation was created), preserves `initial_args` verbatim.
pub(crate) fn build_agy_resume_args(
    initial_args: &[String],
    conversation_id: Option<&str>,
    use_continue: bool,
) -> Vec<String> {
    if conversation_id.is_none() && !use_continue {
        return initial_args.to_vec();
    }
    let mut preserved = Vec::new();
    let mut i = 0usize;
    while i < initial_args.len() {
        let token = initial_args[i].as_str();
        if token == "--" {
            break;
        }
        if AGY_PRESERVED_VALUE_FLAGS.contains(&token) {
            if let Some(next) = initial_args.get(i + 1) {
                preserved.push(token.to_string());
                preserved.push(next.clone());
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        if let Some((flag, _)) = token.split_once('=') {
            if AGY_PRESERVED_VALUE_FLAGS.contains(&flag) {
                preserved.push(token.to_string());
                i += 1;
                continue;
            }
            if AGY_VALUE_FLAGS.contains(&flag) {
                i += 1;
                continue;
            }
        }
        if AGY_VALUE_FLAGS.contains(&token) {
            i += 2;
            continue;
        }
        if AGY_PRESERVED_BOOL_FLAGS.contains(&token) {
            preserved.push(token.to_string());
        }
        i += 1;
    }
    if let Some(cid) = conversation_id.filter(|s| !s.is_empty()) {
        preserved.push("--conversation".to_string());
        preserved.push(cid.to_string());
    } else if use_continue {
        preserved.push("--continue".to_string());
    }
    preserved
}

fn looks_like_test_diagnostic(s: &str) -> bool {
    static RE1: OnceLock<Regex> = OnceLock::new();
    static RE2: OnceLock<Regex> = OnceLock::new();
    let r1 = RE1.get_or_init(|| {
        Regex::new(r"(?i)\b(?:test|tests|spec|specs|assert|assertion|expected|fixture|fixtures)\b")
            .expect("diag re1")
    });
    let r2 = RE2.get_or_init(|| {
        Regex::new(r"(?i)\b(?:fail|failed|expected|got|fixture|spec)\b").expect("diag re2")
    });
    r1.is_match(s) && r2.is_match(s)
}

/// Detect Antigravity quota exhaustion in terminal / stderr / proxy text.
/// Ignores ANSI escape sequences and test-assertion diagnostic lines.
pub(crate) fn is_agy_quota_exhaustion_text(raw: &str) -> bool {
    static AGY_QUOTA_RE: OnceLock<Regex> = OnceLock::new();
    let cleaned = strip_ansi_text(raw);
    let trimmed = cleaned.trim();
    if trimmed.is_empty() {
        return false;
    }
    let re = AGY_QUOTA_RE.get_or_init(|| {
        Regex::new(
            r"(?i)individual\s+quota\s+reached|your\s+ai\s+credits\s+balance\s+is\s+too\s+low\s+to\s+continue|credit\s+balance\s+is\s+too\s+low|out\s+of\s+credits|insufficient[_ ]quota|exceeded\s+your\s+current\s+quota|quota\s+(?:exceeded|has\s+been\s+exhausted|exhausted)|quota_exhausted|resource_exhausted|usage[_ ]limit(?:_reached|_exceeded|\s+reached)?|hit\s+your\s+usage\s+limit",
        )
        .expect("agy quota re")
    });
    trimmed.lines().any(|line| {
        let l = line.trim();
        !l.is_empty() && !looks_like_test_diagnostic(l) && re.is_match(l)
    })
}

/// Inspect a short text snippet (such as an error message or the start of a JSON
/// request payload) for an explicit Gemini vs Claude/GPT model hint.
pub(crate) fn extract_model_group_from_request_prefix(prefix: &str) -> Option<AgyModelGroup> {
    static MODEL_JSON_RE: OnceLock<Regex> = OnceLock::new();
    let re = MODEL_JSON_RE
        .get_or_init(|| Regex::new(r#"(?i)"model"\s*:\s*"([^"]{1,128})""#).expect("model json re"));
    if let Some(cap) = re.captures(prefix).and_then(|c| c.get(1)) {
        return classify_model_name(cap.as_str());
    }
    None
}

pub(crate) fn detect_model_group_in_text(raw: &str) -> Option<AgyModelGroup> {
    if let Some(g) = extract_model_group_from_request_prefix(raw) {
        return Some(g);
    }
    let lower = strip_ansi_text(raw).to_ascii_lowercase();
    let has_gemini = lower.contains("gemini");
    let has_claude_gpt = lower.contains("claude") || lower.contains("gpt");
    match (has_gemini, has_claude_gpt) {
        (true, false) => Some(AgyModelGroup::Gemini),
        (false, true) => Some(AgyModelGroup::ClaudeGpt),
        _ => None,
    }
}

pub(crate) fn format_gemini_fallback_notice(label: &str, claude_left_pct: Option<i64>) -> String {
    match claude_left_pct {
        Some(pct) => format!(
            "All Antigravity seats are at 0% Gemini. Using {label} (Claude/GPT {pct}% left)."
        ),
        None => {
            format!("All Antigravity seats are at 0% Gemini. Using {label} (Claude/GPT available).")
        }
    }
}

pub(crate) fn format_pinned_depleted_warning(
    label: &str,
    group: AgyModelGroup,
    left_pct: Option<i64>,
) -> String {
    let pct = left_pct.unwrap_or(0);
    format!(
        "Warning: Antigravity seat \"{label}\" is at {pct}% {} quota.",
        group.display_name()
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn agy_seat(id: &str, label: &str, gem: (f64, f64, &str), claude: (f64, f64, &str)) -> Value {
        json!({
            "account_id": id,
            "label": label,
            "provider": "agy",
            "state": "ready",
            "agy_quota_groups": [
                {
                    "name": "Gemini Models",
                    "buckets": [
                        { "window": "5h", "remaining_percent": gem.0 },
                        { "window": "weekly", "remaining_percent": gem.1, "reset_time": gem.2 }
                    ]
                },
                {
                    "name": "Claude and GPT models",
                    "buckets": [
                        { "window": "5h", "remaining_percent": claude.0 },
                        { "window": "weekly", "remaining_percent": claude.1, "reset_time": claude.2 }
                    ]
                }
            ]
        })
    }

    #[test]
    fn parses_model_flag_into_quota_group() {
        let args = |items: &[&str]| items.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert_eq!(parse_requested_model_group(&args(&[])), None);
        assert_eq!(
            parse_requested_model_group(&args(&["--model", "gemini-4-neon-high"])),
            Some(AgyModelGroup::Gemini)
        );
        assert_eq!(
            parse_requested_model_group(&args(&["--model=claude-opus-5-5-high"])),
            Some(AgyModelGroup::ClaudeGpt)
        );
        assert_eq!(
            parse_requested_model_group(&args(&["-m", "gpt-5.4"])),
            Some(AgyModelGroup::ClaudeGpt)
        );
        assert_eq!(
            parse_requested_model_group(&args(&[
                "--model",
                "gemini-2.5",
                "--model",
                "claude-sonnet"
            ])),
            Some(AgyModelGroup::ClaudeGpt)
        );
        assert_eq!(
            parse_requested_model_group(&args(&["--", "--model", "claude-opus"])),
            None
        );
    }

    #[test]
    fn scenario_1_healthy_gemini_vs_depleted_gemini_claude_only() {
        let seats = [
            agy_seat(
                "acc-g",
                "seat-a",
                (80.0, 27.0, "2026-12-15T18:00:00Z"),
                (90.0, 63.0, "2026-12-15T18:00:00Z"),
            ),
            agy_seat(
                "acc-c",
                "seat-b",
                (0.0, 0.0, "2026-12-12T18:00:00Z"),
                (100.0, 45.0, "2026-12-12T18:00:00Z"),
            ),
        ];
        // Plain pdd agy picks seat-a (Gemini-first) and skips seat-b.
        let plain = select_agy_candidate(&seats, None, None);
        assert_eq!(plain.preferred_account_id.as_deref(), Some("acc-g"));
        assert_eq!(plain.skip_account_ids, ["acc-c"]);
        assert!(!plain.used_gemini_fallback);

        // --model claude-* picks seat-b (0% Gemini / 45% Claude) to save seat-a for Gemini.
        let claude = select_agy_candidate(&seats, Some(AgyModelGroup::ClaudeGpt), None);
        assert_eq!(claude.preferred_account_id.as_deref(), Some("acc-c"));
        assert_eq!(claude.skip_account_ids, ["acc-g"]);
    }

    #[test]
    fn scenario_2_gemini_first_even_when_claude_is_zero() {
        let seats = [
            agy_seat(
                "acc-g",
                "seat-a",
                (80.0, 34.0, "2026-12-15T18:00:00Z"),
                (0.0, 0.0, "2026-12-15T18:00:00Z"),
            ),
            agy_seat(
                "acc-c",
                "seat-b",
                (0.0, 0.0, "2026-12-12T18:00:00Z"),
                (100.0, 45.0, "2026-12-12T18:00:00Z"),
            ),
        ];
        let plain = select_agy_candidate(&seats, None, None);
        assert_eq!(plain.preferred_account_id.as_deref(), Some("acc-g"));
        assert_eq!(plain.skip_account_ids, ["acc-c"]);
        assert!(!plain.used_gemini_fallback);

        let claude = select_agy_candidate(&seats, Some(AgyModelGroup::ClaudeGpt), None);
        assert_eq!(claude.preferred_account_id.as_deref(), Some("acc-c"));
        assert_eq!(claude.skip_account_ids, ["acc-g"]);
    }

    #[test]
    fn scenario_3_all_zero_gemini_falls_back_to_claude_with_notice() {
        let seats = [
            agy_seat(
                "acc-empty",
                "seat-a",
                (0.0, 0.0, "2026-12-15T18:00:00Z"),
                (0.0, 0.0, "2026-12-15T18:00:00Z"),
            ),
            agy_seat(
                "acc-c",
                "seat-b",
                (0.0, 0.0, "2026-12-12T18:00:00Z"),
                (100.0, 45.0, "2026-12-12T18:00:00Z"),
            ),
        ];
        let plain = select_agy_candidate(&seats, None, None);
        assert_eq!(plain.preferred_account_id.as_deref(), Some("acc-c"));
        assert_eq!(plain.skip_account_ids, ["acc-empty"]);
        assert!(plain.used_gemini_fallback);
        assert_eq!(
            format_gemini_fallback_notice(
                "seat-b",
                extract_group_quota(&seats[1], AgyModelGroup::ClaudeGpt).effective_left_pct()
            ),
            "All Antigravity seats are at 0% Gemini. Using seat-b (Claude/GPT 45% left)."
        );
    }

    #[test]
    fn depleted_point_eight_percent_seat_with_earlier_reset_loses_to_healthy_seat() {
        let seats = [
            agy_seat(
                "acc-depleted",
                "seat-b",
                (99.98, 0.8036, "2026-12-12T00:00:00Z"),
                (0.0, 0.0, "2026-12-12T00:00:00Z"),
            ),
            agy_seat(
                "acc-healthy",
                "seat-a",
                (88.0, 64.0, "2026-12-14T00:00:00Z"),
                (90.0, 70.0, "2026-12-14T00:00:00Z"),
            ),
        ];
        let plain = select_agy_candidate(&seats, None, None);
        assert_eq!(plain.preferred_account_id.as_deref(), Some("acc-healthy"));
        assert_eq!(plain.skip_account_ids, ["acc-depleted"]);
        assert_eq!(
            shared_lease_decision("acc-depleted", &seats, None, None),
            SharedLeaseDisposition::Invalidate
        );
        assert_eq!(
            shared_lease_decision("", &seats, None, None),
            SharedLeaseDisposition::Invalidate
        );
    }

    #[test]
    fn group_cooling_isolates_exhausted_model_group_without_wiping_other_group() {
        let now_ms = parse_iso_to_epoch_ms("2026-12-10T20:00:00Z").unwrap();
        let seats = [
            agy_seat(
                "acc-a",
                "seat-a",
                (80.0, 40.0, "2026-12-15T18:00:00Z"),
                (90.0, 65.0, "2026-12-15T18:00:00Z"),
            ),
            agy_seat(
                "acc-b",
                "seat-b",
                (70.0, 50.0, "2026-12-16T18:00:00Z"),
                (100.0, 20.0, "2026-12-16T18:00:00Z"),
            ),
        ];

        let mut store = GroupCoolingStore::default();
        let until = compute_group_cooldown_until_ms(
            "Individual quota reached",
            Some(&seats[0]),
            AgyModelGroup::Gemini,
            now_ms,
        );
        store.record(
            "acc-a",
            AgyModelGroup::Gemini,
            now_ms,
            until,
            "Individual quota reached",
        );
        let cooling = store.active_cooling_pairs(Some(&seats), now_ms + 1_000);
        assert!(cooling.contains(&("acc-a".to_string(), AgyModelGroup::Gemini)));
        assert!(!cooling.contains(&("acc-a".to_string(), AgyModelGroup::ClaudeGpt)));

        // Because acc-a still has 65% Claude/GPT, we must NOT report account-wide exhaustion.
        assert!(!should_report_account_wide_exhaustion(
            Some(&seats[0]),
            AgyModelGroup::Gemini,
            &cooling
        ));

        // Gemini launch skips cooling acc-a and picks acc-b.
        let gem_plan =
            select_agy_candidate_with_cooling(&seats, Some(AgyModelGroup::Gemini), None, &cooling);
        assert_eq!(gem_plan.preferred_account_id.as_deref(), Some("acc-b"));
        assert_eq!(gem_plan.skip_account_ids, ["acc-a"]);

        // Claude launch STILL sees acc-a as healthy for Claude/GPT — and prefers it because its Gemini is cooling!
        let claude_plan = select_agy_candidate_with_cooling(
            &seats,
            Some(AgyModelGroup::ClaudeGpt),
            None,
            &cooling,
        );
        assert_eq!(claude_plan.preferred_account_id.as_deref(), Some("acc-a"));
        assert_eq!(claude_plan.skip_account_ids, ["acc-b"]);

        // Once BOTH groups on acc-a are cooling, account-wide reporting is allowed.
        store.record(
            "acc-a",
            AgyModelGroup::ClaudeGpt,
            now_ms,
            until,
            "Individual quota reached",
        );
        let both_cooling = store.active_cooling_pairs(Some(&seats), now_ms + 1_000);
        assert!(should_report_account_wide_exhaustion(
            Some(&seats[0]),
            AgyModelGroup::ClaudeGpt,
            &both_cooling
        ));
    }

    #[test]
    fn group_cooling_clears_on_expiry_or_fresher_healthy_quota_as_of() {
        let now_ms = parse_iso_to_epoch_ms("2026-12-10T20:00:00Z").unwrap();
        let mut seat = agy_seat(
            "acc-a",
            "seat-a",
            (80.0, 40.0, "2026-12-15T18:00:00Z"),
            (90.0, 65.0, "2026-12-15T18:00:00Z"),
        );
        let mut store = GroupCoolingStore::default();
        store.record(
            "acc-a",
            AgyModelGroup::Gemini,
            now_ms,
            now_ms + 60_000,
            "Individual quota reached",
        );

        // Before expiry with older quota_as_of: still cooling.
        seat["quota_as_of"] = json!("2026-12-10T19:59:00Z");
        assert!(store
            .active_cooling_pairs(Some(std::slice::from_ref(&seat)), now_ms + 10_000)
            .contains(&("acc-a".to_string(), AgyModelGroup::Gemini)));

        // Newer quota_as_of with healthy Gemini clears local cooling.
        seat["quota_as_of"] = json!("2026-12-10T20:00:10Z");
        assert!(store
            .active_cooling_pairs(Some(std::slice::from_ref(&seat)), now_ms + 15_000)
            .is_empty());

        // Past until timestamp clears cooling even without account telemetry.
        assert!(store.active_cooling_pairs(None, now_ms + 60_001).is_empty());
    }

    #[test]
    fn rotation_candidate_stays_strictly_within_active_model_group() {
        let seats = [
            agy_seat(
                "acc-gem-1",
                "gem-1",
                (80.0, 30.0, "2026-12-14T00:00:00Z"),
                (0.0, 0.0, "2026-12-14T00:00:00Z"),
            ),
            agy_seat(
                "acc-claude-only",
                "claude-only",
                (0.0, 0.0, "2026-12-12T00:00:00Z"),
                (100.0, 50.0, "2026-12-12T00:00:00Z"),
            ),
            agy_seat(
                "acc-both",
                "both",
                (90.0, 60.0, "2026-12-15T00:00:00Z"),
                (90.0, 70.0, "2026-12-15T00:00:00Z"),
            ),
        ];
        let cooling = GroupCoolingSet::new();

        // Gemini rotation from acc-gem-1 picks acc-both and skips acc-gem-1 + acc-claude-only.
        let gem_next = select_agy_rotation_candidate(
            &seats,
            AgyModelGroup::Gemini,
            &["acc-gem-1".to_string()],
            &cooling,
            None,
            true,
        )
        .expect("should find acc-both for Gemini");
        assert_eq!(gem_next.preferred_account_id.as_deref(), Some("acc-both"));
        assert!(gem_next.skip_account_ids.contains(&"acc-gem-1".to_string()));
        assert!(gem_next
            .skip_account_ids
            .contains(&"acc-claude-only".to_string()));

        // Once both Gemini seats are tried, Gemini rotation returns None (never leases 0%-Gemini seat!).
        let gem_none = select_agy_rotation_candidate(
            &seats,
            AgyModelGroup::Gemini,
            &["acc-gem-1".to_string(), "acc-both".to_string()],
            &cooling,
            None,
            true,
        );
        assert!(gem_none.is_none());

        // Claude rotation from acc-claude-only falls back to acc-both and skips acc-gem-1 (0% Claude).
        let claude_next = select_agy_rotation_candidate(
            &seats,
            AgyModelGroup::ClaudeGpt,
            &["acc-claude-only".to_string()],
            &cooling,
            None,
            false,
        )
        .expect("should find acc-both for Claude/GPT");
        assert_eq!(
            claude_next.preferred_account_id.as_deref(),
            Some("acc-both")
        );
        assert!(claude_next
            .skip_account_ids
            .contains(&"acc-claude-only".to_string()));
        assert!(claude_next
            .skip_account_ids
            .contains(&"acc-gem-1".to_string()));

        // Once both Claude seats are tried, Claude rotation returns None (never leases 0%-Claude seat!).
        let claude_none = select_agy_rotation_candidate(
            &seats,
            AgyModelGroup::ClaudeGpt,
            &["acc-claude-only".to_string(), "acc-both".to_string()],
            &cooling,
            None,
            false,
        );
        assert!(claude_none.is_none());
    }

    #[test]
    fn inspects_agy_invocations_and_builds_resume_args() {
        let args = |items: &[&str]| items.iter().map(|s| s.to_string()).collect::<Vec<_>>();

        let print_inv = inspect_agy_invocation(&args(&["--model", "claude-sonnet", "-p", "hi"]));
        assert!(print_inv.is_print_mode);
        assert!(!print_inv.is_passthrough);

        let sub_inv = inspect_agy_invocation(&args(&["models"]));
        assert!(sub_inv.is_passthrough);

        let stream_inv = inspect_agy_invocation(&args(&["--input-format=stream-json", "-p", "hi"]));
        assert!(stream_inv.is_passthrough);

        let conv_inv = inspect_agy_invocation(&args(&["--model", "gemini-2.5", "-r", "conv-42"]));
        assert!(!conv_inv.is_print_mode);
        assert!(!conv_inv.is_passthrough);
        assert_eq!(
            conv_inv.explicit_conversation_id.as_deref(),
            Some("conv-42")
        );

        let resumed = build_agy_resume_args(
            &args(&[
                "--model",
                "gemini-2.5-pro",
                "--effort=high",
                "--dangerously-skip-permissions",
                "-i",
                "initial prompt",
            ]),
            Some("conv-99"),
            false,
        );
        assert_eq!(
            resumed,
            args(&[
                "--model",
                "gemini-2.5-pro",
                "--effort=high",
                "--dangerously-skip-permissions",
                "--conversation",
                "conv-99",
            ])
        );

        let continued = build_agy_resume_args(&args(&["--mode", "auto", "-c"]), None, true);
        assert_eq!(continued, args(&["--mode", "auto", "--continue"]));

        // No conversation recorded yet: keep initial prompt verbatim.
        let unchanged = build_agy_resume_args(&args(&["-i", "first prompt"]), None, false);
        assert_eq!(unchanged, args(&["-i", "first prompt"]));
    }

    #[test]
    fn classifies_agy_quota_text_and_model_hints() {
        assert!(is_agy_quota_exhaustion_text("Individual quota reached"));
        assert!(is_agy_quota_exhaustion_text(
            "\x1b[31mError: Individual quota reached for model\x1b[0m"
        ));
        assert!(is_agy_quota_exhaustion_text(
            "Your AI credits balance is too low to continue"
        ));
        assert!(is_agy_quota_exhaustion_text(
            "RESOURCE_EXHAUSTED: try later"
        ));
        assert!(!is_agy_quota_exhaustion_text("All systems normal."));
        assert!(!is_agy_quota_exhaustion_text(
            "test assertion failed: expected Individual quota reached"
        ));

        assert_eq!(
            extract_model_group_from_request_prefix(r#"{"model":"claude-opus-4-6","contents":[]}"#),
            Some(AgyModelGroup::ClaudeGpt)
        );
        assert_eq!(
            extract_model_group_from_request_prefix(
                r#"{"model": "gemini-2.5-pro", "contents": []}"#
            ),
            Some(AgyModelGroup::Gemini)
        );
        assert_eq!(
            detect_model_group_in_text("Individual quota reached for gemini-2.5-pro"),
            Some(AgyModelGroup::Gemini)
        );
        assert_eq!(
            detect_model_group_in_text("Individual quota reached for claude-opus"),
            Some(AgyModelGroup::ClaudeGpt)
        );
    }
}
