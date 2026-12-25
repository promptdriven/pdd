// Prompt: prompts/cli/pdd-agy.prompt.md

//! Pure model-group-aware Antigravity (`pdd agy`) seat evaluation and ranking.

use crate::core::types::parse_iso_to_epoch_ms;
use serde_json::Value;

/// Any known remaining quota at or below this percentage (e.g., `0.8%` weekly
/// remaining displayed as `0%` in `pdd accounts list`) is treated as depleted.
pub(crate) const DEPLETED_REMAINING_FLOOR_PCT: f64 = 1.0;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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

    pub(crate) fn requested_pool(self) -> &'static str {
        match self {
            Self::Gemini => "gemini",
            Self::ClaudeGpt => "claude_gpt",
        }
    }
}

/// Inspect `<personal_home>/.gemini/antigravity-cli/settings.json` for a default model
/// when `--model` / `-m` is not passed on the command line.
pub(crate) fn read_settings_default_model_group(
    personal_home: &std::path::Path,
) -> Option<AgyModelGroup> {
    let settings_path = personal_home
        .join(".gemini")
        .join("antigravity-cli")
        .join("settings.json");
    let meta = std::fs::symlink_metadata(&settings_path).ok()?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return None;
    }
    let raw = std::fs::read_to_string(&settings_path).ok()?;
    let doc: Value = serde_json::from_str(&raw).ok()?;
    let model = doc
        .get("defaultModel")
        .or_else(|| doc.get("default_model"))
        .or_else(|| doc.get("model"))
        .and_then(|v| v.as_str().or_else(|| v.get("name").and_then(Value::as_str)))?;
    classify_model_name(model)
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
        } else if super::launch_policy::AGY_VALUE_TAKING_FLAGS.contains(&token)
            || super::launch_policy::AGY_PRINT_VALUE_FLAGS.contains(&token)
        {
            if let Some(next) = rest_args.get(idx + 1).map(String::as_str) {
                if next == "--" {
                    break;
                }
                idx += 2;
                continue;
            }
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

pub(crate) fn account_unusable_for_group(account: &Value, group: AgyModelGroup) -> bool {
    account_base_unusable(account) || extract_group_quota(account, group).is_depleted()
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
) -> CandidateRankKey {
    let is_pinned = pinned_default_id.is_some_and(|pin| account_id(acc) == Some(pin));
    let also_claude =
        prefer_also_claude && !extract_group_quota(acc, AgyModelGroup::ClaudeGpt).is_depleted();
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
) -> Option<String> {
    if candidates.is_empty() {
        return None;
    }
    let mut ranked: Vec<(CandidateRankKey, usize, &Value)> = candidates
        .iter()
        .map(|(idx, acc)| {
            (
                candidate_rank_key(acc, group, pinned_default_id, prefer_also_claude),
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
pub(crate) fn select_agy_candidate(
    accounts: &[Value],
    requested: Option<AgyModelGroup>,
    pinned_default_id: Option<&str>,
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
                .filter(|(_, acc)| !account_unusable_for_group(acc, AgyModelGroup::Gemini))
                .collect();
            let preferred_account_id = pick_preferred_account_id(
                &healthy,
                AgyModelGroup::Gemini,
                pinned_default_id,
                false,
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
                    !extract_group_quota(acc, AgyModelGroup::ClaudeGpt).is_depleted()
                })
                .collect();
            let depleted_gemini: Vec<_> = claude_healthy
                .iter()
                .copied()
                .filter(|(_, acc)| extract_group_quota(acc, AgyModelGroup::Gemini).is_depleted())
                .collect();
            if !depleted_gemini.is_empty() {
                let preferred_account_id = pick_preferred_account_id(
                    &depleted_gemini,
                    AgyModelGroup::ClaudeGpt,
                    pinned_default_id,
                    false,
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
                .filter(|(_, acc)| !extract_group_quota(acc, AgyModelGroup::Gemini).is_depleted())
                .collect();
            if !gemini_healthy.is_empty() {
                let preferred_account_id = pick_preferred_account_id(
                    &gemini_healthy,
                    AgyModelGroup::Gemini,
                    pinned_default_id,
                    true,
                );
                let claude_only: Vec<_> = usable_base
                    .iter()
                    .copied()
                    .filter(|(_, acc)| {
                        extract_group_quota(acc, AgyModelGroup::Gemini).is_depleted()
                            && !extract_group_quota(acc, AgyModelGroup::ClaudeGpt).is_depleted()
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
                        !extract_group_quota(acc, AgyModelGroup::ClaudeGpt).is_depleted()
                    })
                    .collect();
                let preferred_account_id = pick_preferred_account_id(
                    &claude_healthy,
                    AgyModelGroup::ClaudeGpt,
                    pinned_default_id,
                    false,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SharedLeaseDisposition {
    Reuse,
    SkipPreserveShared,
    Invalidate,
}

/// Decide whether a live shared `agy` lease bound to `bound_account_id` can be
/// reused for this launch, skipped while preserving `shared.json` for other
/// matching sessions, or invalidated because it is labelless/unusable.
pub(crate) fn shared_lease_decision(
    bound_account_id: &str,
    accounts: &[Value],
    requested: Option<AgyModelGroup>,
    pinned_default_id: Option<&str>,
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

    let plan = select_agy_candidate(accounts, requested, pinned_default_id);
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
            if extract_group_quota(bound, AgyModelGroup::Gemini).is_depleted() {
                // If the shared lease is still healthy for Claude/GPT, preserve it
                // for Claude/GPT sessions while leasing a Gemini-capable seat here.
                if !extract_group_quota(bound, AgyModelGroup::ClaudeGpt).is_depleted() {
                    SharedLeaseDisposition::SkipPreserveShared
                } else {
                    SharedLeaseDisposition::Invalidate
                }
            } else {
                SharedLeaseDisposition::Reuse
            }
        }
        Some(AgyModelGroup::ClaudeGpt) => {
            if extract_group_quota(bound, AgyModelGroup::ClaudeGpt).is_depleted() {
                // If the shared lease is still healthy for Gemini, preserve it
                // for Gemini sessions while leasing a Claude-capable seat here.
                if !extract_group_quota(bound, AgyModelGroup::Gemini).is_depleted() {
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
            let bound_gemini_ok = !extract_group_quota(bound, AgyModelGroup::Gemini).is_depleted();
            let bound_claude_ok =
                !extract_group_quota(bound, AgyModelGroup::ClaudeGpt).is_depleted();
            let bound_claude_fallback_ok = plan.used_gemini_fallback && bound_claude_ok;
            if bound_gemini_ok || bound_claude_fallback_ok {
                SharedLeaseDisposition::Reuse
            } else if bound_claude_ok {
                // Bound seat is depleted for Gemini (while another Gemini seat exists),
                // but still healthy for Claude/GPT windows — preserve its shared lease.
                SharedLeaseDisposition::SkipPreserveShared
            } else {
                SharedLeaseDisposition::Invalidate
            }
        }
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
    fn parse_requested_model_group_ignores_model_flag_inside_print_prompt_value() {
        let to_vec = |xs: &[&str]| xs.iter().map(|s| (*s).to_string()).collect::<Vec<_>>();
        assert_eq!(
            parse_requested_model_group(&to_vec(&["--print", "--model=claude-sonnet"])),
            None
        );
        assert_eq!(
            parse_requested_model_group(&to_vec(&["-p", "--model=claude-sonnet"])),
            None
        );
        assert_eq!(
            parse_requested_model_group(&to_vec(&["--prompt", "--model=gpt-5"])),
            None
        );
        assert_eq!(
            parse_requested_model_group(&to_vec(&["-p", "summarize", "--model=claude-sonnet"])),
            Some(AgyModelGroup::ClaudeGpt)
        );
        assert_eq!(
            parse_requested_model_group(&to_vec(&["--model", "claude-sonnet", "--print", "hi"])),
            Some(AgyModelGroup::ClaudeGpt)
        );
    }

    #[test]
    fn gemini_request_preserves_shared_lease_when_bound_seat_is_still_healthy_for_claude() {
        let seats = vec![
            agy_seat(
                "acc-claude-only",
                "claude-only",
                (100.0, 0.0, "2026-12-14T00:00:00Z"),
                (15.0, 85.0, "2026-12-14T00:00:00Z"),
            ),
            agy_seat(
                "acc-gemini",
                "gemini",
                (10.0, 90.0, "2026-12-14T00:00:00Z"),
                (10.0, 90.0, "2026-12-14T00:00:00Z"),
            ),
        ];
        assert_eq!(
            shared_lease_decision("acc-claude-only", &seats, Some(AgyModelGroup::Gemini), None),
            SharedLeaseDisposition::SkipPreserveShared
        );
        assert_eq!(
            shared_lease_decision("acc-claude-only", &seats, None, None),
            SharedLeaseDisposition::SkipPreserveShared
        );
    }
}
