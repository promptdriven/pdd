//! Honest stage-by-stage funnel %, DST-safe PT standup windows, and mature 7-day
//! post-merge cohort tracker (`src/autopilot/metrics/funnel-cohort.mjs`).

use crate::core::tz::{
    local_anchor_utc_ms, local_date_parts, parse_calendar_date, parse_timestamp_ms,
    prev_calendar_date, utc_ms_to_iso, validate_timezone, DAY_MS, HOUR_MS,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const FUNNEL_SCHEMA: &str = "pdd.autopilot.funnel.v2";
pub const FUNNEL_STAGES: &[&str] = &["considered", "eligible", "claimed", "pr", "merged"];
pub const DEFAULT_STANDUP_TIMEZONE: &str = "America/Los_Angeles";
pub const DEFAULT_STANDUP_HOUR: u32 = 9;
pub const DEFAULT_COHORT_MATURITY_DAYS: f64 = 7.0;

pub fn round_pct(num: usize, den: Option<usize>) -> Option<f64> {
    let d = den?;
    if d == 0 {
        return None;
    }
    Some(((num as f64 / d as f64) * 1000.0).round() / 10.0)
}

pub fn fmt_pct(pct: Option<f64>) -> String {
    match pct {
        None => "n/a".to_string(),
        Some(v) => format!("{v:.1}%"),
    }
}

fn format_anchor_hour(hour: u32) -> String {
    let h = hour % 24;
    match h {
        0 => "12am".to_string(),
        1..=11 => format!("{h}am"),
        12 => "12pm".to_string(),
        _ => format!("{}pm", h - 12),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct StandupWindow {
    key: String,
    label: String,
    timezone: String,
    anchor_hour: u32,
    start_ms: i64,
    end_ms: i64,
    end_exclusive_ms: i64,
    start_at: String,
    end_at: String,
    duration_hours: f64,
}

impl StandupWindow {
    pub fn key(&self) -> &str {
        &self.key
    }

    pub fn label(&self) -> &str {
        &self.label
    }

    pub fn timezone(&self) -> &str {
        &self.timezone
    }

    pub fn start_ms(&self) -> i64 {
        self.start_ms
    }

    pub fn end_ms(&self) -> i64 {
        self.end_ms
    }

    pub fn end_exclusive_ms(&self) -> i64 {
        self.end_exclusive_ms
    }

    pub fn duration_hours(&self) -> f64 {
        self.duration_hours
    }
}

/// Compute DST-safe standup window boundaries (23h spring-forward, 25h fall-back, 24h standard).
pub fn resolve_standup_window(
    now_ms: i64,
    date: Option<&str>,
    timezone: Option<&str>,
    anchor_hour: u32,
) -> Result<StandupWindow, String> {
    let tz = validate_timezone(Some(timezone.unwrap_or(DEFAULT_STANDUP_TIMEZONE)))?;
    let h_str = format_anchor_hour(anchor_hour);
    let span = format!("{h_str}-{h_str}");
    let finish = |label: String, start_ms: i64, end_ms: i64, end_exclusive_ms: i64| StandupWindow {
        key: "standup".to_string(),
        label,
        timezone: tz.clone(),
        anchor_hour,
        start_ms,
        end_ms,
        end_exclusive_ms,
        start_at: utc_ms_to_iso(start_ms),
        end_at: utc_ms_to_iso(end_ms),
        duration_hours: (((end_exclusive_ms - start_ms) as f64 / HOUR_MS as f64) * 1000.0).round()
            / 1000.0,
    };

    if let Some(d_str) = date.filter(|s| !s.trim().is_empty()) {
        let (text, y, m, d) = parse_calendar_date(d_str)?;
        let (py, pm, pd) = prev_calendar_date(y, m, d);
        let start_ms = local_anchor_utc_ms(py, pm, pd, anchor_hour, &tz)?;
        let end_exclusive_ms = local_anchor_utc_ms(y, m, d, anchor_hour, &tz)?;
        return Ok(finish(
            format!("Standup {text} ({span})"),
            start_ms,
            end_exclusive_ms - 1,
            end_exclusive_ms,
        ));
    }

    let local = local_date_parts(now_ms, &tz)?;
    let (py, pm, pd) = prev_calendar_date(local.year, local.month, local.day);
    let today_anchor = local_anchor_utc_ms(local.year, local.month, local.day, anchor_hour, &tz)?;
    let start_ms = local_anchor_utc_ms(py, pm, pd, anchor_hour, &tz)?;
    let end_ms = if now_ms >= today_anchor {
        today_anchor - 1
    } else {
        now_ms
    };
    let label = if tz == DEFAULT_STANDUP_TIMEZONE {
        format!("Standup ({span} PT)")
    } else {
        format!("Standup ({span})")
    };
    Ok(finish(label, start_ms, end_ms, end_ms + 1))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct FunnelSummary {
    pub pool: Option<usize>,
    pub pool_display: String,
    pub taken: usize,
    pub taken_pct: Option<f64>,
    pub pr: usize,
    pub pr_pct: Option<f64>,
    pub merged: usize,
    pub merged_of_pr_pct: Option<f64>,
    pub merged_of_taken_pct: Option<f64>,
    pub regressions: usize,
    pub regressions_pct: Option<f64>,
    pub line: String,
}

pub fn build_funnel_summary(
    pool: Option<usize>,
    pool_display: &str,
    taken: usize,
    pr: usize,
    merged: usize,
    regressions: usize,
    regressions_complete: bool,
) -> FunnelSummary {
    let taken_pct = round_pct(taken, pool);
    let pr_pct = round_pct(pr, Some(taken));
    let merged_of_pr_pct = round_pct(merged, Some(pr));
    let merged_of_taken_pct = round_pct(merged, Some(taken));
    let raw_reg_pct = round_pct(regressions, Some(merged));
    let incomplete_zero = !regressions_complete && merged > 0 && regressions == 0;
    let incomplete_partial = !regressions_complete && merged > 0 && regressions > 0;
    let regressions_pct = if incomplete_zero { None } else { raw_reg_pct };
    let reg_part = if incomplete_zero {
        "? Regressions (scan incomplete)".to_string()
    } else if incomplete_partial {
        format!(
            "{regressions}+ Regressions ({:.1}%+)",
            raw_reg_pct.unwrap_or(0.0)
        )
    } else {
        format!("{regressions} Regressions ({})", fmt_pct(regressions_pct))
    };
    let line = format!(
        "{pool_display} Pool -> {taken} Taken ({}) -> {pr} PRs ({}) -> {merged} Merged ({} of PRs, {} of Taken) | {reg_part}",
        fmt_pct(taken_pct),
        fmt_pct(pr_pct),
        fmt_pct(merged_of_pr_pct),
        fmt_pct(merged_of_taken_pct),
    );
    FunnelSummary {
        pool,
        pool_display: pool_display.to_string(),
        taken,
        taken_pct,
        pr,
        pr_pct,
        merged,
        merged_of_pr_pct,
        merged_of_taken_pct,
        regressions,
        regressions_pct,
        line,
    }
}

fn is_real_hold_signal(s: &str) -> bool {
    matches!(
        s,
        "real-hold"
            | "real_hold"
            | "needs-person"
            | "needs-decision"
            | "human_decision"
            | "human-decision"
            | "protected-path"
            | "protected_path"
            | "codeowners-hold"
            | "unclear_or_unsound"
            | "unclear-or-unsound"
            | "cross_repo"
            | "cross-repo"
            | "unverifiable_boundary"
            | "unverifiable-boundary"
            | "held"
            | "assigned"
            | "blocked-by"
            | "not_planned"
            | "blocker-closed-not-planned"
            | "blocker-unavailable-404"
    )
}

fn is_capacity_signal(s: &str) -> bool {
    matches!(
        s,
        "missing-capacity"
            | "missing_capacity"
            | "missing-capability"
            | "missing_capability"
            | "capacity-full"
            | "slot-cap"
            | "no-worker-slot"
            | "quota-exhausted"
            | "rate-limited"
            | "rate-limit"
    )
}

fn normalize_gate_bucket(raw: Option<&str>) -> &'static str {
    let v = raw.unwrap_or("").trim().to_ascii_lowercase();
    match v.as_str() {
        "" => "not-run",
        "pass" | "passed" | "success" | "green" | "proved" | "bounded" => "pass",
        "fail" | "failed" | "failure" | "error" | "timed_out" | "timeout" | "cancelled"
        | "startup_failure" | "action_required" | "red" | "broken" | "hung" => "fail",
        "running" | "pending" | "in_progress" | "queued" => "running",
        _ => "not-run",
    }
}

fn parse_val_ms(val: Option<&Value>) -> Option<i64> {
    let v = val?;
    if let Some(n) = v.as_i64() {
        return Some(n);
    }
    if let Some(f) = v.as_f64() {
        if f.is_finite() {
            return Some(f as i64);
        }
    }
    v.as_str().and_then(parse_timestamp_ms)
}

fn pos_u64(val: Option<&Value>) -> Option<u64> {
    val.and_then(Value::as_u64).filter(|&n| n > 0)
}

#[derive(Debug, Clone)]
struct FunnelItem {
    id: String,
    repo: String,
    issue: Option<u64>,
    pr_number: Option<u64>,
    at_ms: i64,
    rank: u8,
    attempts: usize,
    eligible: bool,
    claimed: bool,
    pr: bool,
    merged: bool,
    auto_merged: bool,
    human_merged: bool,
    would_merge: bool,
    real_hold: bool,
    missing_capacity: bool,
    regressed: bool,
    disposition: String,
    gates: BTreeMap<String, String>,
}

fn canonical_record(raw: &Value, idx: usize) -> FunnelItem {
    let repo = raw
        .get("repo")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("default/repo")
        .to_string();
    let issue = pos_u64(raw.get("issue"));
    let id = match issue {
        Some(n) => format!("{}#{n}", repo.to_ascii_lowercase()),
        None => raw
            .get("id")
            .and_then(Value::as_str)
            .map(|s| s.trim().split('@').next().unwrap_or("").to_string())
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| format!("item-{}", idx + 1)),
    };
    let status = raw
        .get("status")
        .or_else(|| raw.get("outcome"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    let pr_state = raw
        .get("prState")
        .or_else(|| raw.get("pr_state"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    let hint = raw
        .get("disposition")
        .or_else(|| raw.get("holdReason"))
        .or_else(|| raw.get("reasonCode"))
        .or_else(|| raw.get("skipReason"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    let stage_idx: i32 = match raw
        .get("stage")
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase()
        .as_str()
    {
        "considered" => 0,
        "eligible" => 1,
        "claimed" => 2,
        "pr" => 3,
        "merged" => 4,
        _ => -1,
    };

    let merge_src = raw
        .get("mergeSource")
        .or_else(|| raw.get("mergedBy"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    let human_merged = raw.get("humanMerged").and_then(Value::as_bool) == Some(true)
        || merge_src == "human"
        || status == "human-merged";
    let merged = raw.get("merged").and_then(Value::as_bool) == Some(true)
        || raw.get("autoMerged").and_then(Value::as_bool) == Some(true)
        || human_merged
        || status == "merged"
        || status == "auto-merged"
        || pr_state == "merged"
        || stage_idx >= 4;
    let auto_merged = merged && !human_merged;
    let would_merge = !merged
        && (raw.get("wouldMerge").and_then(Value::as_bool) == Some(true)
            || status == "would-merge");
    let real_hold = !merged
        && !would_merge
        && (raw.get("realHold").and_then(Value::as_bool) == Some(true)
            || is_real_hold_signal(&status)
            || is_real_hold_signal(&hint));
    let missing_capacity = !merged
        && !would_merge
        && !real_hold
        && (raw.get("missingCapacity").and_then(Value::as_bool) == Some(true)
            || is_capacity_signal(&status)
            || is_capacity_signal(&hint));
    let pr_number = pos_u64(raw.get("pr"));
    let pr = merged
        || would_merge
        || raw.get("prCreated").and_then(Value::as_bool) == Some(true)
        || pr_number.is_some()
        || stage_idx >= 3;
    let is_active = matches!(
        status.as_str(),
        "running" | "open" | "draft" | "in-progress" | "in_progress" | "pending"
    );
    let is_terminal_drop = matches!(
        status.as_str(),
        "ended" | "failed" | "stopped" | "released" | "abandoned" | "closed"
    );
    let claimed = pr
        || raw.get("claimed").and_then(Value::as_bool) == Some(true)
        || stage_idx >= 2
        || is_active
        || is_terminal_drop;
    let eligible = claimed
        || missing_capacity
        || raw.get("eligible").and_then(Value::as_bool) == Some(true)
        || (!real_hold && raw.get("eligible").and_then(Value::as_bool) != Some(false));
    let regressed = merged
        && (raw.get("regressed").and_then(Value::as_bool) == Some(true)
            || raw.get("reopened").and_then(Value::as_bool) == Some(true)
            || raw.get("reverted").and_then(Value::as_bool) == Some(true)
            || raw
                .get("regressionIssues")
                .and_then(Value::as_array)
                .is_some_and(|a| !a.is_empty()));
    let is_in_progress = !merged
        && !would_merge
        && !real_hold
        && !missing_capacity
        && (is_active || pr_state == "open" || (pr && !is_terminal_drop && pr_state != "closed"));
    let disposition = if auto_merged {
        "autoMerged"
    } else if human_merged {
        "humanMerged"
    } else if would_merge {
        "wouldMerge"
    } else if real_hold {
        "realHold"
    } else if missing_capacity {
        "missingCapacity"
    } else if is_in_progress {
        "inProgress"
    } else {
        "dropped"
    }
    .to_string();

    let at_ms = parse_val_ms(raw.get("mergedAt"))
        .or_else(|| parse_val_ms(raw.get("at")))
        .or_else(|| parse_val_ms(raw.get("updatedAt")))
        .or_else(|| parse_val_ms(raw.get("startedAt")))
        .unwrap_or(0);
    let rank = if merged {
        6
    } else if would_merge {
        5
    } else if pr {
        4
    } else if claimed {
        3
    } else if eligible {
        2
    } else {
        1
    };
    let mut gates = BTreeMap::new();
    if let Some(obj) = raw.get("gates").and_then(Value::as_object) {
        for (k, v) in obj {
            if let Some(s) = v.as_str() {
                gates.insert(k.clone(), s.to_string());
            }
        }
    }
    FunnelItem {
        id,
        repo,
        issue,
        pr_number,
        at_ms,
        rank,
        attempts: 1,
        eligible,
        claimed,
        pr,
        merged,
        auto_merged,
        human_merged,
        would_merge,
        real_hold,
        missing_capacity,
        regressed,
        disposition,
        gates,
    }
}

fn merge_funnel_items(prev: FunnelItem, rec: FunnelItem, gates_list: &[&str]) -> FunnelItem {
    let newer_wins = rec.rank > prev.rank || (rec.rank == prev.rank && rec.at_ms >= prev.at_ms);
    let (primary, secondary) = if newer_wins {
        (&rec, &prev)
    } else {
        (&prev, &rec)
    };
    let merged = prev.merged || rec.merged;
    let human_merged = merged && (prev.human_merged || rec.human_merged);
    let auto_merged = merged && !human_merged;
    let would_merge = !merged && (prev.would_merge || rec.would_merge);
    let pr = merged || would_merge || prev.pr || rec.pr;
    let claimed = pr || prev.claimed || rec.claimed;
    let eligible = claimed || prev.eligible || rec.eligible;
    let real_hold = !merged
        && !would_merge
        && !claimed
        && (primary.real_hold || (!eligible && secondary.real_hold));
    let missing_capacity = !merged
        && !would_merge
        && !claimed
        && !real_hold
        && (primary.missing_capacity || secondary.missing_capacity);
    let disposition = if auto_merged {
        "autoMerged".to_string()
    } else if human_merged {
        "humanMerged".to_string()
    } else if would_merge {
        "wouldMerge".to_string()
    } else if real_hold {
        "realHold".to_string()
    } else if missing_capacity {
        "missingCapacity".to_string()
    } else {
        primary.disposition.clone()
    };

    let mut all_gate_keys: BTreeSet<String> = gates_list.iter().map(|s| (*s).to_string()).collect();
    all_gate_keys.extend(prev.gates.keys().cloned());
    all_gate_keys.extend(rec.gates.keys().cloned());
    let mut merged_gates = BTreeMap::new();
    for g in all_gate_keys {
        let p_val = prev.gates.get(&g).map(String::as_str);
        let r_val = rec.gates.get(&g).map(String::as_str);
        let p_b = normalize_gate_bucket(p_val);
        let r_b = normalize_gate_bucket(r_val);
        let (first_v, first_b, second_v, second_b) = if rec.at_ms >= prev.at_ms {
            (r_val, r_b, p_val, p_b)
        } else {
            (p_val, p_b, r_val, r_b)
        };
        let chosen = if matches!(first_b, "pass" | "fail") {
            first_v
        } else if matches!(second_b, "pass" | "fail") {
            second_v
        } else if first_b == "running" {
            first_v
        } else {
            second_v
        };
        if let Some(s) = chosen {
            merged_gates.insert(g, s.to_string());
        }
    }

    FunnelItem {
        id: primary.id.clone(),
        repo: primary.repo.clone(),
        issue: primary.issue.or(secondary.issue),
        pr_number: primary.pr_number.or(secondary.pr_number),
        at_ms: prev.at_ms.max(rec.at_ms),
        rank: prev.rank.max(rec.rank),
        attempts: prev.attempts + 1,
        eligible,
        claimed,
        pr,
        merged,
        auto_merged,
        human_merged,
        would_merge,
        real_hold,
        missing_capacity,
        regressed: merged && (prev.regressed || rec.regressed),
        disposition,
        gates: merged_gates,
    }
}

/// Compute canonical `considered -> eligible -> claimed -> pr -> merged` stage funnel.
pub fn compute_stage_funnel(records: &[Value], gates: &[&str]) -> Value {
    let mut by_id: BTreeMap<String, FunnelItem> = BTreeMap::new();
    let mut total_attempts = 0usize;
    for (idx, raw) in records.iter().enumerate() {
        if !raw.is_object() {
            continue;
        }
        total_attempts += 1;
        let rec = canonical_record(raw, idx);
        let key = rec.id.clone();
        if let Some(prev) = by_id.remove(&key) {
            by_id.insert(key, merge_funnel_items(prev, rec, gates));
        } else {
            by_id.insert(key, rec);
        }
    }

    let items: Vec<FunnelItem> = by_id.into_values().collect();
    let considered = items.len();
    let mut eligible = 0usize;
    let mut claimed = 0usize;
    let mut pr = 0usize;
    let mut merged = 0usize;
    let mut auto_merged = 0usize;
    let mut human_merged = 0usize;
    let mut would_merge = 0usize;
    let mut real_hold = 0usize;
    let mut missing_capacity = 0usize;
    let mut regressed = 0usize;
    let mut in_progress = 0usize;
    let mut dropped = 0usize;

    let mut gate_stats_map = serde_json::Map::new();
    let mut gate_counts: BTreeMap<&str, (usize, usize, usize, usize)> =
        gates.iter().map(|&g| (g, (0, 0, 0, 0))).collect();

    for item in &items {
        if item.eligible {
            eligible += 1;
        }
        if item.claimed {
            claimed += 1;
        }
        if item.pr {
            pr += 1;
        }
        if item.merged {
            merged += 1;
        }
        if item.auto_merged {
            auto_merged += 1;
        }
        if item.human_merged {
            human_merged += 1;
        }
        if item.would_merge {
            would_merge += 1;
        }
        if item.real_hold {
            real_hold += 1;
        }
        if item.missing_capacity {
            missing_capacity += 1;
        }
        if item.regressed {
            regressed += 1;
        }
        if item.disposition == "inProgress" {
            in_progress += 1;
        }
        if item.disposition == "dropped" {
            dropped += 1;
        }
        for &g in gates {
            let b = normalize_gate_bucket(item.gates.get(g).map(String::as_str));
            if let Some(cell) = gate_counts.get_mut(g) {
                match b {
                    "pass" => cell.0 += 1,
                    "fail" => cell.1 += 1,
                    "running" => cell.2 += 1,
                    _ => cell.3 += 1,
                }
            }
        }
    }
    for &g in gates {
        let (passed, failed, running, not_run) =
            gate_counts.get(g).copied().unwrap_or((0, 0, 0, 0));
        let applicable = passed + failed;
        gate_stats_map.insert(
            g.to_string(),
            json!({
                "passed": passed,
                "failed": failed,
                "running": running,
                "notRun": not_run,
                "applicable": applicable,
                "passPct": round_pct(passed, Some(applicable)),
            }),
        );
    }

    let items_json: Vec<Value> = items
        .iter()
        .map(|i| {
            let reached = if i.merged {
                "merged"
            } else if i.pr {
                "pr"
            } else if i.claimed {
                "claimed"
            } else if i.eligible {
                "eligible"
            } else {
                "considered"
            };
            json!({
                "id": i.id,
                "repo": i.repo,
                "issue": i.issue,
                "prNumber": i.pr_number,
                "atMs": i.at_ms,
                "attempts": i.attempts,
                "stages": {
                    "considered": true,
                    "eligible": i.eligible,
                    "claimed": i.claimed,
                    "pr": i.pr,
                    "merged": i.merged,
                },
                "reachedStage": reached,
                "disposition": i.disposition,
                "autoMerged": i.auto_merged,
                "humanMerged": i.human_merged,
                "wouldMerge": i.would_merge,
                "realHold": i.real_hold,
                "missingCapacity": i.missing_capacity,
                "regressed": i.regressed,
                "gates": i.gates,
            })
        })
        .collect();

    json!({
        "schema": FUNNEL_SCHEMA,
        "stages": FUNNEL_STAGES,
        "items": items_json,
        "counts": {
            "considered": considered,
            "attempts": total_attempts,
            "eligible": eligible,
            "claimed": claimed,
            "pr": pr,
            "merged": merged,
            "autoMerged": auto_merged,
            "humanMerged": human_merged,
            "wouldMerge": would_merge,
            "realHold": real_hold,
            "missingCapacity": missing_capacity,
            "regressed": regressed,
            "inProgress": in_progress,
            "dropped": dropped,
        },
        "gateStats": gate_stats_map,
        "rates": {
            "eligiblePct": round_pct(eligible, Some(considered)),
            "takenPct": round_pct(claimed, Some(eligible)),
            "takenOfConsideredPct": round_pct(claimed, Some(considered)),
            "prPct": round_pct(pr, Some(claimed)),
            "mergedPct": round_pct(merged, Some(pr)),
            "mergedOfClaimedPct": round_pct(merged, Some(claimed)),
            "autoMergedPct": round_pct(auto_merged, Some(pr)),
            "regressionPct": round_pct(regressed, Some(merged)),
        },
    })
}

/// Extract `REOPENED_EVENT` timestamps from GitHub GraphQL issue timeline nodes.
pub fn extract_graphql_reopened_events(graphql_data: &Value, repo: Option<&str>) -> Vec<Value> {
    let mut out = Vec::new();
    let mut collect = |repo_name: Option<&str>, nodes: Option<&Vec<Value>>| {
        let Some(list) = nodes else {
            return;
        };
        for issue in list {
            let Some(num) = pos_u64(issue.get("number")) else {
                continue;
            };
            let Some(ev_nodes) = issue
                .get("timelineItems")
                .and_then(|t| t.get("nodes"))
                .and_then(Value::as_array)
            else {
                continue;
            };
            for ev in ev_nodes {
                if let Some(tn) = ev.get("__typename").and_then(Value::as_str) {
                    if tn != "ReopenedEvent" {
                        continue;
                    }
                }
                let ts = parse_val_ms(ev.get("createdAt").or_else(|| ev.get("created_at")));
                if let Some(ms) = ts {
                    let actor = ev
                        .get("actor")
                        .and_then(|a| a.get("login"))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty());
                    out.push(json!({
                        "repo": repo_name.or(repo),
                        "issue": num,
                        "reopenedAt": utc_ms_to_iso(ms),
                        "actor": actor,
                    }));
                }
            }
        }
    };

    if let Some(arr) = graphql_data.as_array() {
        collect(repo, Some(arr));
        return out;
    }
    let root = graphql_data
        .get("data")
        .filter(|v| v.is_object())
        .unwrap_or(graphql_data);
    if let Some(obj) = root.as_object() {
        for val in obj.values() {
            if !val.is_object() {
                continue;
            }
            let rname = val
                .get("nameWithOwner")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .or(repo);
            collect(
                rname,
                val.get("issues")
                    .and_then(|i| i.get("nodes"))
                    .and_then(Value::as_array),
            );
            collect(
                rname,
                val.get("closedIssues")
                    .and_then(|i| i.get("nodes"))
                    .and_then(Value::as_array),
            );
        }
    }
    out
}

#[derive(Debug, Clone)]
struct MergeEntry {
    raw: Value,
    idx: usize,
    repo: String,
    repo_lower: String,
    issue: Option<u64>,
    pr: Option<u64>,
    merged_at_ms: i64,
    window_end_ms: i64,
    ext_reopens: Vec<i64>,
    ext_reverts: Vec<Option<i64>>,
    ext_follow_ups: Vec<(Option<u64>, Option<i64>)>,
    saw_ext_reopen_ts: bool,
    saw_ext_revert_ts: bool,
}

/// Mature 7-day post-merge cohort tracker separating mature (`>= 7d`) vs immature (`< 7d`) merges.
pub fn evaluate_mature_cohort(
    merges: &[Value],
    now_ms: i64,
    maturity_days: Option<f64>,
    reopened_events: &[Value],
    reverts: &[Value],
    follow_up_issues: &[Value],
) -> Value {
    let days = maturity_days
        .filter(|d| d.is_finite() && *d > 0.0)
        .unwrap_or(DEFAULT_COHORT_MATURITY_DAYS);
    let maturity_ms = (days * DAY_MS as f64).round() as i64;

    let mut entries: Vec<MergeEntry> = Vec::new();
    for (idx, m) in merges.iter().enumerate() {
        if !m.is_object() {
            continue;
        }
        let Some(merged_at_ms) = parse_val_ms(m.get("mergedAt")) else {
            continue;
        };
        if merged_at_ms > now_ms {
            continue;
        }
        let raw_repo = m
            .get("repo")
            .and_then(Value::as_str)
            .map(str::trim)
            .unwrap_or("");
        let repo_lower = raw_repo.to_ascii_lowercase();
        entries.push(MergeEntry {
            raw: m.clone(),
            idx,
            repo: if raw_repo.is_empty() {
                "default/repo".to_string()
            } else {
                raw_repo.to_string()
            },
            repo_lower,
            issue: pos_u64(m.get("issue")),
            pr: pos_u64(m.get("pr")),
            merged_at_ms,
            window_end_ms: now_ms.min(merged_at_ms + maturity_ms),
            ext_reopens: Vec::new(),
            ext_reverts: Vec::new(),
            ext_follow_ups: Vec::new(),
            saw_ext_reopen_ts: false,
            saw_ext_revert_ts: false,
        });
    }

    let mut chrono_order: Vec<usize> = (0..entries.len()).collect();
    chrono_order.sort_by_key(|&i| (entries[i].merged_at_ms, entries[i].idx));

    let matches_repo = |ev_repo_lower: &str, m: &MergeEntry| -> bool {
        if !m.repo_lower.is_empty() {
            !ev_repo_lower.is_empty() && ev_repo_lower == m.repo_lower
        } else {
            ev_repo_lower.is_empty()
        }
    };

    for ev in reopened_events {
        if !ev.is_object() {
            continue;
        }
        let ts = parse_val_ms(
            ev.get("reopenedAt")
                .or_else(|| ev.get("createdAt"))
                .or_else(|| ev.get("at")),
        );
        let ev_repo = ev
            .get("repo")
            .and_then(Value::as_str)
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        let pr_num = pos_u64(ev.get("pr"));
        let issue_num = pos_u64(ev.get("issue"));
        if pr_num.is_none() && issue_num.is_none() {
            continue;
        }
        let mut best: Option<usize> = None;
        for &i in &chrono_order {
            let m = &mut entries[i];
            let id_match = (pr_num.is_some() && m.pr == pr_num)
                || (issue_num.is_some() && m.issue == issue_num);
            if !matches_repo(&ev_repo, m) || !id_match {
                continue;
            }
            if ts.is_some() {
                m.saw_ext_reopen_ts = true;
            }
            if ts.is_some_and(|t| t > now_ms) {
                continue;
            }
            if ts.is_none() || ts.is_some_and(|t| m.merged_at_ms <= t) {
                best = Some(i);
            }
        }
        if let (Some(bi), Some(t)) = (best, ts) {
            entries[bi].ext_reopens.push(t);
        }
    }

    for ev in reverts {
        if !ev.is_object() {
            continue;
        }
        let ts = parse_val_ms(
            ev.get("revertedAt")
                .or_else(|| ev.get("createdAt"))
                .or_else(|| ev.get("at")),
        );
        let ev_repo = ev
            .get("repo")
            .and_then(Value::as_str)
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        let pr_num = pos_u64(ev.get("pr"));
        let issue_num = pos_u64(ev.get("issue"));
        if pr_num.is_none() && issue_num.is_none() {
            continue;
        }
        let mut best: Option<usize> = None;
        for &i in &chrono_order {
            let m = &mut entries[i];
            let id_match = (pr_num.is_some() && m.pr == pr_num)
                || (issue_num.is_some() && m.issue == issue_num);
            if !matches_repo(&ev_repo, m) || !id_match {
                continue;
            }
            if ts.is_some() {
                m.saw_ext_revert_ts = true;
            }
            if ts.is_some_and(|t| t > now_ms) {
                continue;
            }
            if ts.is_none() || ts.is_some_and(|t| m.merged_at_ms <= t) {
                best = Some(i);
            }
        }
        if let Some(bi) = best {
            entries[bi].ext_reverts.push(ts);
        }
    }

    for ev in follow_up_issues {
        if !ev.is_object() {
            continue;
        }
        let ts = parse_val_ms(ev.get("createdAt").or_else(|| ev.get("at")));
        let f_num = pos_u64(ev.get("issue").or_else(|| ev.get("number")));
        let target_pr = pos_u64(ev.get("pr").or_else(|| ev.get("targetPr")));
        let target_issue = pos_u64(ev.get("targetIssue").or_else(|| ev.get("linkedIssue")));
        let ev_repo = ev
            .get("repo")
            .and_then(Value::as_str)
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        if target_pr.is_none() && target_issue.is_none() {
            continue;
        }
        let mut best: Option<usize> = None;
        for &i in &chrono_order {
            let m = &entries[i];
            let id_match = (target_pr.is_some() && m.pr == target_pr)
                || (target_issue.is_some() && m.issue == target_issue);
            if !matches_repo(&ev_repo, m) || !id_match {
                continue;
            }
            if ts.is_some_and(|t| t > now_ms) {
                continue;
            }
            if ts.is_none() || ts.is_some_and(|t| m.merged_at_ms <= t) {
                best = Some(i);
            }
        }
        if let Some(bi) = best {
            entries[bi].ext_follow_ups.push((f_num, ts));
        }
    }

    #[derive(Default)]
    struct Bucket {
        total: usize,
        clean: usize,
        regressed: usize,
        reopened: usize,
        reverted: usize,
        follow_up_defects: usize,
        items: Vec<Value>,
    }
    let mut mature = Bucket::default();
    let mut immature = Bucket::default();

    for entry in &entries {
        let m = &entry.raw;
        let age_ms = now_ms - entry.merged_at_ms;
        let is_mature = age_ms >= maturity_ms;
        let in_window = |ts: i64| ts >= entry.merged_at_ms && ts <= entry.window_end_ms;

        let mut raw_reopen_ts = Vec::new();
        if let Some(t) = parse_val_ms(m.get("reopenedAt")) {
            raw_reopen_ts.push(t);
        }
        if let Some(arr) = m.get("reopenedEvents").and_then(Value::as_array) {
            for e in arr {
                let t = if e.is_object() {
                    parse_val_ms(
                        e.get("createdAt")
                            .or_else(|| e.get("reopenedAt"))
                            .or_else(|| e.get("at")),
                    )
                } else {
                    parse_val_ms(Some(e))
                };
                if let Some(ms) = t {
                    raw_reopen_ts.push(ms);
                }
            }
        }
        raw_reopen_ts.extend(&entry.ext_reopens);
        let mut valid_reopen: Vec<i64> = raw_reopen_ts
            .iter()
            .copied()
            .filter(|&t| in_window(t))
            .collect();
        valid_reopen.sort_unstable();
        let has_explicit_reopen = !raw_reopen_ts.is_empty() || entry.saw_ext_reopen_ts;
        let reopened = !valid_reopen.is_empty()
            || (!has_explicit_reopen && m.get("reopened").and_then(Value::as_bool) == Some(true));
        let reopened_at = valid_reopen.first().map(|&t| utc_ms_to_iso(t));

        let mut raw_revert_ts = Vec::new();
        if let Some(t) = parse_val_ms(m.get("revertedAt")) {
            raw_revert_ts.push(t);
        }
        raw_revert_ts.extend(entry.ext_reverts.iter().flatten().copied());
        let mut valid_revert: Vec<i64> = raw_revert_ts
            .iter()
            .copied()
            .filter(|&t| in_window(t))
            .collect();
        valid_revert.sort_unstable();
        let has_explicit_revert = !raw_revert_ts.is_empty() || entry.saw_ext_revert_ts;
        let untimed_ext_revert = entry.ext_reverts.iter().any(Option::is_none);
        let reverted = !valid_revert.is_empty()
            || untimed_ext_revert
            || (!has_explicit_revert && m.get("reverted").and_then(Value::as_bool) == Some(true));
        let reverted_at = valid_revert.first().map(|&t| utc_ms_to_iso(t));

        let mut follow_set = BTreeSet::new();
        if let Some(arr) = m
            .get("followUpIssues")
            .or_else(|| m.get("regressionIssues"))
            .and_then(Value::as_array)
        {
            for v in arr {
                if let Some(n) = pos_u64(Some(v)) {
                    follow_set.insert(n);
                }
            }
        }
        let mut valid_follow_ts = Vec::new();
        for &(fnum, fts) in &entry.ext_follow_ups {
            if let Some(t) = fts {
                if !in_window(t) {
                    continue;
                }
                valid_follow_ts.push(t);
            }
            if let Some(n) = fnum {
                follow_set.insert(n);
            }
        }
        let linked_follow_ups: Vec<u64> = follow_set.into_iter().collect();
        let regressed = reopened || reverted || !linked_follow_ups.is_empty();
        let mut all_ts = Vec::new();
        all_ts.extend(&valid_reopen);
        all_ts.extend(&valid_revert);
        all_ts.extend(&valid_follow_ts);
        all_ts.sort_unstable();
        let earliest = all_ts.first().map(|&t| utc_ms_to_iso(t));

        let item_id = m
            .get("id")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .unwrap_or_else(|| {
                let tail = match (entry.pr, entry.issue) {
                    (Some(p), _) => format!("pr:{p}"),
                    (None, Some(i)) => format!("issue:{i}"),
                    (None, None) => "issue:unknown".to_string(),
                };
                format!("{}#{tail}", entry.repo.to_ascii_lowercase())
            });
        let cohort_status = match (is_mature, regressed) {
            (true, true) => "mature-regressed",
            (true, false) => "mature-clean",
            (false, true) => "immature-regressed",
            (false, false) => "immature-clean",
        };
        let age_days = ((age_ms as f64 / DAY_MS as f64) * 100.0).round() / 100.0;
        let item = json!({
            "id": item_id,
            "repo": entry.repo,
            "issue": entry.issue,
            "pr": entry.pr,
            "mergedAt": utc_ms_to_iso(entry.merged_at_ms),
            "ageDays": age_days,
            "mature": is_mature,
            "cohortStatus": cohort_status,
            "regressed": regressed,
            "reopened": reopened,
            "reopenedAt": reopened_at,
            "reverted": reverted,
            "revertedAt": reverted_at,
            "followUpIssues": linked_follow_ups,
            "earliestRegressionAt": earliest,
        });
        let b = if is_mature {
            &mut mature
        } else {
            &mut immature
        };
        b.total += 1;
        if regressed {
            b.regressed += 1;
        } else {
            b.clean += 1;
        }
        if reopened {
            b.reopened += 1;
        }
        if reverted {
            b.reverted += 1;
        }
        if !linked_follow_ups.is_empty() {
            b.follow_up_defects += 1;
        }
        b.items.push(item);
    }

    let all_total = mature.total + immature.total;
    let all_regressed = mature.regressed + immature.regressed;
    json!({
        "maturityDays": days,
        "asOf": utc_ms_to_iso(now_ms),
        "mature": {
            "total": mature.total,
            "clean": mature.clean,
            "regressed": mature.regressed,
            "reopened": mature.reopened,
            "reverted": mature.reverted,
            "followUpDefects": mature.follow_up_defects,
            "items": mature.items,
            "regressionPct": round_pct(mature.regressed, Some(mature.total)),
        },
        "immature": {
            "total": immature.total,
            "clean": immature.clean,
            "regressed": immature.regressed,
            "reopened": immature.reopened,
            "reverted": immature.reverted,
            "followUpDefects": immature.follow_up_defects,
            "items": immature.items,
            "earlyRegressionPct": round_pct(immature.regressed, Some(immature.total)),
        },
        "all": {
            "total": all_total,
            "matureCount": mature.total,
            "immatureCount": immature.total,
            "regressed": all_regressed,
            "regressionPct": round_pct(all_regressed, Some(all_total)),
        },
    })
}
