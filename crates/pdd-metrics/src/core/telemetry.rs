//! Autopilot phase telemetry, wall-clock interval merge, multi-harness token extraction
//! (Codex/Claude/Gemini/Agy), worker/reviewer model tiering, and daily capacity estimation
//! (`src/autopilot-telemetry.mjs`).

use pdd_infra::redact::strip_ansi;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const AUTOPILOT_PHASES: &[&str] = &[
    "intake",
    "improve",
    "story/pr1",
    "code/pr2",
    "repair",
    "check",
    "ci-wait",
    "merge",
];
pub const DAILY_CAPACITY_TARGETS: &[u32] = &[25, 40, 70, 80];
pub const CACHED_TOKEN_WEIGHT: f64 = 0.1;

fn round2(v: f64) -> f64 {
    (v * 100.0).round() / 100.0
}

fn round4(v: f64) -> f64 {
    (v * 10_000.0).round() / 10_000.0
}

pub fn normalize_autopilot_phase(phase: &str) -> Option<&'static str> {
    match phase.trim().to_ascii_lowercase().as_str() {
        "intake" | "triage" | "sort" | "dependencies" => Some("intake"),
        "improve" | "groom" | "clarify" => Some("improve"),
        "story/pr1" | "story" | "pr1" | "prompt" | "prompts" | "small-change" => Some("story/pr1"),
        "code/pr2" | "code" | "pr2" | "implement" | "build" | "worker" => Some("code/pr2"),
        "repair" | "fix" | "rebase" | "base-refresh" | "conflict" => Some("repair"),
        "check" | "review" | "audit" | "suite" | "independent-review" | "vectors" | "runtime"
        | "merge-check" => Some("check"),
        "ci-wait" | "ci" | "checks-wait" => Some("ci-wait"),
        "merge" | "publish" => Some("merge"),
        _ => None,
    }
}

pub fn classify_step_tier(step: &str) -> Option<&'static str> {
    match step.trim().to_ascii_lowercase().as_str() {
        "intake" | "triage" | "sort" | "dependencies" | "improve" | "groom" | "clarify"
        | "small-change" | "worker" | "story" | "story/pr1" | "pr1" | "prompt" | "prompts"
        | "code" | "code/pr2" | "pr2" | "implement" | "build" | "repair" | "fix" | "rebase"
        | "base-refresh" | "conflict" => Some("worker"),
        "review" | "check" | "independent-review" | "audit" | "merge" | "publish" => {
            Some("reviewer")
        }
        _ => None,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PhaseSpan {
    pub phase: String,
    pub started_at: Option<i64>,
    pub ended_at: Option<i64>,
    pub duration_ms: u64,
    pub machine: Option<String>,
    pub agent: Option<String>,
    pub step: Option<String>,
}

fn normalize_span(span: &PhaseSpan) -> PhaseSpan {
    let phase = normalize_autopilot_phase(&span.phase)
        .or_else(|| span.step.as_deref().and_then(normalize_autopilot_phase))
        .unwrap_or("code/pr2")
        .to_string();
    let duration_ms = if span.duration_ms > 0 {
        span.duration_ms
    } else if let (Some(s), Some(e)) = (span.started_at, span.ended_at) {
        e.saturating_sub(s).max(0) as u64
    } else {
        0
    };
    PhaseSpan {
        phase,
        started_at: span.started_at,
        ended_at: span.ended_at,
        duration_ms,
        machine: span
            .machine
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from),
        agent: span
            .agent
            .as_deref()
            .map(|s| s.trim().to_ascii_lowercase())
            .filter(|s| !s.is_empty()),
        step: span.step.clone(),
    }
}

fn merge_wall_clock_ms(spans: &[PhaseSpan]) -> u64 {
    let mut intervals: Vec<(i64, i64)> = Vec::new();
    let mut unanchored = 0u64;
    for sp in spans {
        if let (Some(s), Some(e)) = (sp.started_at, sp.ended_at) {
            if e >= s {
                let upper = e.min(s.saturating_add(sp.duration_ms as i64));
                if upper > s {
                    intervals.push((s, upper));
                    continue;
                }
            }
        }
        unanchored = unanchored.saturating_add(sp.duration_ms);
    }
    if intervals.is_empty() {
        return unanchored;
    }
    intervals.sort_unstable();
    let (mut cur_s, mut cur_e) = intervals[0];
    let mut merged = 0u64;
    for &(ns, ne) in intervals.iter().skip(1) {
        if ns <= cur_e {
            cur_e = cur_e.max(ne);
        } else {
            merged = merged.saturating_add((cur_e - cur_s) as u64);
            cur_s = ns;
            cur_e = ne;
        }
    }
    merged = merged.saturating_add((cur_e - cur_s) as u64);
    merged.saturating_add(unanchored)
}

/// Summarize per-phase durations, shares, slowest phase, and merged wall-clock time.
pub fn summarize_issue_phases(spans: &[PhaseSpan]) -> Value {
    let normalized: Vec<PhaseSpan> = spans.iter().map(normalize_span).collect();
    let mut buckets: BTreeMap<&str, (u64, usize, BTreeSet<String>)> = AUTOPILOT_PHASES
        .iter()
        .map(|&p| (p, (0, 0, BTreeSet::new())))
        .collect();
    let mut all_machines = BTreeSet::new();
    for sp in &normalized {
        if let Some(b) = buckets.get_mut(sp.phase.as_str()) {
            b.0 = b.0.saturating_add(sp.duration_ms);
            b.1 += 1;
            if let Some(ref m) = sp.machine {
                b.2.insert(m.clone());
                all_machines.insert(m.clone());
            }
        }
    }
    let total_duration_ms: u64 = buckets.values().map(|b| b.0).sum();
    let wall_clock_ms = merge_wall_clock_ms(&normalized);
    let mut phases_vec = Vec::new();
    let mut by_phase = serde_json::Map::new();
    let mut slowest: Option<Value> = None;
    let mut slowest_ms = 0u64;

    for &phase in AUTOPILOT_PHASES {
        let (dur, count, machines) = buckets.get(phase).expect("phase bucket");
        let share = if total_duration_ms > 0 {
            round4(*dur as f64 / total_duration_ms as f64)
        } else {
            0.0
        };
        let row = json!({
            "phase": phase,
            "durationMs": dur,
            "durationMinutes": round2(*dur as f64 / 60_000.0),
            "count": count,
            "share": share,
            "machines": machines.iter().cloned().collect::<Vec<_>>(),
        });
        if *dur > slowest_ms {
            slowest_ms = *dur;
            slowest = Some(row.clone());
        }
        by_phase.insert(phase.to_string(), row.clone());
        phases_vec.push(row);
    }

    json!({
        "phases": phases_vec,
        "byPhase": by_phase,
        "totalDurationMs": total_duration_ms,
        "totalDurationMinutes": round2(total_duration_ms as f64 / 60_000.0),
        "wallClockMs": wall_clock_ms,
        "wallClockMinutes": round2(wall_clock_ms as f64 / 60_000.0),
        "slowestPhase": slowest,
        "machines": all_machines.into_iter().collect::<Vec<_>>(),
    })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct HarnessTokenSummary {
    pub agent: Option<String>,
    pub observed: bool,
    pub turns: usize,
    pub input_tokens: f64,
    pub cached_input_tokens: f64,
    pub uncached_input_tokens: f64,
    pub output_tokens: f64,
    pub reasoning_tokens: f64,
    pub total_tokens: f64,
    pub effective_tokens: f64,
    pub cache_hit_share: Option<f64>,
}

fn finalize_tokens(
    agent: Option<&str>,
    observed: bool,
    turns: usize,
    counts: [f64; 5],
) -> HarnessTokenSummary {
    let input = counts[0].max(0.0);
    let cached = counts[1].max(0.0).min(input);
    let uncached = (input - cached).max(0.0);
    let output = counts[2].max(0.0);
    let reasoning = counts[3].max(0.0);
    let computed_total = if matches!(agent, Some("gemini" | "agy")) {
        input + output + reasoning
    } else {
        input + output
    };
    let total = if counts[4] > 0.0 {
        counts[4].max(input + output)
    } else {
        computed_total
    };
    let cache_hit_share = if observed && input > 0.0 {
        Some(round4(cached / input))
    } else {
        None
    };
    let effective = if observed {
        round2(uncached + CACHED_TOKEN_WEIGHT * cached + output)
    } else {
        0.0
    };
    HarnessTokenSummary {
        agent: agent.map(String::from),
        observed,
        turns,
        input_tokens: input,
        cached_input_tokens: cached,
        uncached_input_tokens: uncached,
        output_tokens: output,
        reasoning_tokens: reasoning,
        total_tokens: total,
        effective_tokens: effective,
        cache_hit_share,
    }
}

fn parse_event_records(raw: &str) -> Vec<Value> {
    let clean = strip_ansi(raw);
    let trimmed = clean.trim();
    if trimmed.is_empty() {
        return Vec::new();
    }
    if let Ok(v) = serde_json::from_str::<Value>(trimmed) {
        if let Some(arr) = v.as_array() {
            return arr.iter().filter(|x| x.is_object()).cloned().collect();
        }
        if v.is_object() {
            return vec![v];
        }
    }
    trimmed
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line.trim()).ok())
        .filter(|v| v.is_object())
        .collect()
}

fn detect_agent(records: &[Value], explicit: Option<&str>) -> Option<String> {
    if let Some(a) = explicit {
        let low = a.trim().to_ascii_lowercase();
        if matches!(low.as_str(), "codex" | "claude" | "gemini" | "agy") {
            return Some(low);
        }
    }
    for r in records {
        if let Some(a) = r.get("agent").and_then(Value::as_str) {
            let low = a.trim().to_ascii_lowercase();
            if matches!(low.as_str(), "codex" | "claude" | "gemini" | "agy") {
                return Some(low);
            }
        }
        let rtype = r.get("type").and_then(Value::as_str).unwrap_or("");
        if matches!(rtype, "turn.completed" | "thread.started" | "token_count")
            || r.get("payload")
                .and_then(|p| p.get("type"))
                .and_then(Value::as_str)
                == Some("token_count")
        {
            return Some("codex".to_string());
        }
        let usage = r
            .get("usage")
            .or_else(|| r.get("message").and_then(|m| m.get("usage")));
        if let Some(u) = usage.and_then(Value::as_object) {
            if u.contains_key("cache_read_input_tokens")
                || u.contains_key("cache_creation_input_tokens")
            {
                return Some("claude".to_string());
            }
            if u.contains_key("cached_input_tokens") || u.contains_key("reasoning_output_tokens") {
                return Some("codex".to_string());
            }
        }
        if matches!(rtype, "assistant" | "message_start" | "message_delta")
            || r.get("modelUsage").is_some_and(Value::is_object)
        {
            return Some("claude".to_string());
        }
        if r.get("event").and_then(Value::as_str) == Some("step_update")
            && r.get("step_update").is_some_and(Value::is_object)
        {
            return Some("agy".to_string());
        }
        if r.get("usageMetadata").is_some_and(Value::is_object)
            || r.get("stats")
                .and_then(|s| s.get("models"))
                .is_some_and(Value::is_object)
        {
            return Some("gemini".to_string());
        }
    }
    None
}

fn nonneg(v: Option<&Value>) -> f64 {
    v.and_then(Value::as_f64)
        .filter(|n| n.is_finite() && *n >= 0.0)
        .unwrap_or(0.0)
}

fn has_num(v: Option<&Value>) -> bool {
    v.and_then(Value::as_f64)
        .is_some_and(|n| n.is_finite() && n >= 0.0)
}

fn extract_codex(records: &[Value]) -> HarnessTokenSummary {
    let mut turn_sum = [0.0f64; 5];
    let mut banked = [0.0f64; 5];
    let mut peak = [0.0f64; 5];
    let mut last_sum = [0.0f64; 5];
    let (mut turn_cnt, mut cum_turns, mut last_turns) = (0usize, 0usize, 0usize);
    let (mut saw_turn, mut saw_cum, mut saw_last, mut in_cum) = (false, false, false, false);

    let bank = |in_c: &mut bool, pk: &mut [f64; 5], bk: &mut [f64; 5]| {
        if !*in_c {
            return;
        }
        for i in 0..5 {
            bk[i] += pk[i];
            pk[i] = 0.0;
        }
        *in_c = false;
    };

    for row in records {
        let rt = row.get("type").and_then(Value::as_str).unwrap_or("");
        if matches!(rt, "session_meta" | "thread.started") {
            bank(&mut in_cum, &mut peak, &mut banked);
            continue;
        }
        if rt == "turn.completed" {
            if let Some(u) = row.get("usage").filter(|v| v.is_object()) {
                if has_num(u.get("input_tokens")) || has_num(u.get("output_tokens")) {
                    saw_turn = true;
                    turn_cnt += 1;
                    let i = nonneg(u.get("input_tokens"));
                    let o = nonneg(u.get("output_tokens"));
                    turn_sum[0] += i;
                    turn_sum[1] += nonneg(u.get("cached_input_tokens"));
                    turn_sum[2] += o;
                    turn_sum[3] += nonneg(u.get("reasoning_output_tokens"));
                    turn_sum[4] += if has_num(u.get("total_tokens")) {
                        nonneg(u.get("total_tokens"))
                    } else {
                        i + o
                    };
                }
            }
            continue;
        }
        let tp = if rt == "event_msg"
            && row
                .get("payload")
                .and_then(|p| p.get("type"))
                .and_then(Value::as_str)
                == Some("token_count")
        {
            row.get("payload")
        } else if rt == "token_count" {
            Some(row)
        } else {
            None
        };
        if let Some(p) = tp {
            let tot = p
                .get("info")
                .and_then(|i| i.get("total_token_usage"))
                .or_else(|| p.get("total_token_usage"));
            let last = p
                .get("info")
                .and_then(|i| i.get("last_token_usage"))
                .or_else(|| p.get("last_token_usage"));
            if let Some(t) = tot.filter(|v| v.is_object()) {
                if has_num(t.get("input_tokens"))
                    || has_num(t.get("output_tokens"))
                    || has_num(t.get("total_tokens"))
                {
                    saw_cum = true;
                    let ci = nonneg(t.get("input_tokens"));
                    let cc = nonneg(t.get("cached_input_tokens"));
                    let co = nonneg(t.get("output_tokens"));
                    let cr = nonneg(t.get("reasoning_output_tokens"));
                    let ct = if has_num(t.get("total_tokens")) {
                        nonneg(t.get("total_tokens"))
                    } else {
                        ci + co
                    };
                    if in_cum && (ct < peak[4] || ci < peak[0]) {
                        bank(&mut in_cum, &mut peak, &mut banked);
                    }
                    let adv = if !in_cum {
                        ci > 0.0 || co > 0.0 || ct > 0.0
                    } else {
                        ct > peak[4] || ci > peak[0] || co > peak[2]
                    };
                    if adv {
                        cum_turns += 1;
                    }
                    in_cum = true;
                    peak[0] = peak[0].max(ci);
                    peak[1] = peak[1].max(cc);
                    peak[2] = peak[2].max(co);
                    peak[3] = peak[3].max(cr);
                    peak[4] = peak[4].max(ct);
                }
            } else if let Some(l) = last.filter(|v| v.is_object()) {
                if has_num(l.get("input_tokens")) || has_num(l.get("output_tokens")) {
                    saw_last = true;
                    last_turns += 1;
                    let i = nonneg(l.get("input_tokens"));
                    let o = nonneg(l.get("output_tokens"));
                    last_sum[0] += i;
                    last_sum[1] += nonneg(l.get("cached_input_tokens"));
                    last_sum[2] += o;
                    last_sum[3] += nonneg(l.get("reasoning_output_tokens"));
                    last_sum[4] += if has_num(l.get("total_tokens")) {
                        nonneg(l.get("total_tokens"))
                    } else {
                        i + o
                    };
                }
            }
        }
    }
    bank(&mut in_cum, &mut peak, &mut banked);
    let observed = saw_turn || saw_cum || saw_last;
    let base = if saw_cum {
        [
            banked[0].max(turn_sum[0]),
            banked[1].max(turn_sum[1]),
            banked[2].max(turn_sum[2]),
            banked[3].max(turn_sum[3]),
            banked[4].max(turn_sum[4]),
        ]
    } else if saw_turn {
        turn_sum
    } else {
        last_sum
    };
    let turns = if saw_cum && saw_turn {
        turn_cnt.max(cum_turns.max(1))
    } else if saw_cum {
        cum_turns.max(1)
    } else if saw_turn {
        turn_cnt
    } else {
        last_turns
    };
    finalize_tokens(Some("codex"), observed, turns, base)
}

fn claude_tuple(u: &Value) -> Option<[f64; 5]> {
    if !u.is_object() {
        return None;
    }
    let raw_in = u.get("input_tokens").or_else(|| u.get("inputTokens"));
    let cc = u
        .get("cache_creation_input_tokens")
        .or_else(|| u.get("cacheCreationInputTokens"));
    let cr = u
        .get("cache_read_input_tokens")
        .or_else(|| u.get("cacheReadInputTokens"));
    let out = u.get("output_tokens").or_else(|| u.get("outputTokens"));
    if !has_num(raw_in) && !has_num(cc) && !has_num(cr) && !has_num(out) {
        return None;
    }
    let inp = nonneg(raw_in) + nonneg(cc) + nonneg(cr);
    let cached = nonneg(cr);
    let o = nonneg(out);
    Some([inp, cached, o, 0.0, inp + o])
}

fn extract_claude(records: &[Value]) -> HarnessTokenSummary {
    let mut messages: BTreeMap<String, [f64; 5]> = BTreeMap::new();
    let mut last_key: Option<String> = None;
    let mut seq = 0usize;
    let mut res_sum = [0.0f64; 5];
    let mut res_cnt = 0usize;

    for row in records {
        if row.get("isMeta").and_then(Value::as_bool) == Some(true)
            || row.get("isApiErrorMessage").and_then(Value::as_bool) == Some(true)
        {
            continue;
        }
        let rt = row.get("type").and_then(Value::as_str).unwrap_or("");
        if matches!(
            rt,
            "assistant" | "message_start" | "stream_event" | "message_delta"
        ) {
            let inner = if rt == "stream_event" {
                row.get("event").filter(|v| v.is_object()).unwrap_or(row)
            } else {
                row
            };
            let msg = inner.get("message").or_else(|| row.get("message"));
            let usage_val = msg
                .and_then(|m| m.get("usage"))
                .or_else(|| inner.get("usage"));
            if let Some(t) = usage_val.and_then(claude_tuple) {
                let key = msg
                    .and_then(|m| m.get("id"))
                    .or_else(|| row.get("uuid"))
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .or_else(|| {
                        if inner.get("type").and_then(Value::as_str) == Some("message_delta") {
                            last_key.clone()
                        } else {
                            None
                        }
                    })
                    .unwrap_or_else(|| {
                        seq += 1;
                        format!("anon-{seq}")
                    });
                last_key = Some(key.clone());
                let prev = messages.entry(key).or_insert([0.0; 5]);
                prev[0] = prev[0].max(t[0]);
                prev[1] = prev[1].max(t[1]);
                prev[2] = prev[2].max(t[2]);
                prev[4] = prev[0] + prev[2];
            }
            continue;
        }
        if rt == "result" || rt.is_empty() {
            if let Some(mu) = row.get("modelUsage").and_then(Value::as_object) {
                let mut sub = [0.0f64; 5];
                let mut any = false;
                for mv in mu.values() {
                    if let Some(t) = claude_tuple(mv) {
                        any = true;
                        for i in 0..5 {
                            sub[i] += t[i];
                        }
                    }
                }
                if any {
                    res_cnt += 1;
                    for i in 0..5 {
                        res_sum[i] += sub[i];
                    }
                }
            } else if let Some(t) = row.get("usage").and_then(claude_tuple) {
                res_cnt += 1;
                for i in 0..5 {
                    res_sum[i] += t[i];
                }
            }
        }
    }

    let mut msg_sum = [0.0f64; 5];
    for v in messages.values() {
        for i in 0..5 {
            msg_sum[i] += v[i];
        }
    }
    let observed = !messages.is_empty() || res_cnt > 0;
    let counts = if !messages.is_empty() {
        msg_sum
    } else {
        res_sum
    };
    let turns = if !messages.is_empty() {
        messages.len()
    } else {
        res_cnt
    };
    finalize_tokens(Some("claude"), observed, turns, counts)
}

fn extract_gemini(records: &[Value], agent_label: &str) -> HarnessTokenSummary {
    let mut meta_sum = [0.0f64; 5];
    let mut env_sum = [0.0f64; 5];
    let (mut meta_turns, mut stats_cnt) = (0usize, 0usize);

    for row in records {
        let raw_stats = row.get("stats").filter(|v| v.is_object()).or_else(|| {
            row.get("result")
                .and_then(|r| r.get("stats"))
                .filter(|v| v.is_object())
        });
        if let Some(models) = raw_stats
            .and_then(|s| s.get("models"))
            .and_then(Value::as_object)
        {
            let mut snap = [0.0f64; 5];
            let mut any = false;
            for entry in models.values() {
                let Some(t) = entry.get("tokens").filter(|v| v.is_object()) else {
                    continue;
                };
                let p = t
                    .get("prompt")
                    .or_else(|| t.get("input"))
                    .or_else(|| t.get("input_tokens"));
                let o = t
                    .get("candidates")
                    .or_else(|| t.get("output"))
                    .or_else(|| t.get("output_tokens"));
                if has_num(p) || has_num(o) || has_num(t.get("total")) {
                    any = true;
                    let pv = nonneg(p);
                    let ov = nonneg(o);
                    let tv = nonneg(t.get("thoughts").or_else(|| t.get("reasoning")));
                    snap[0] += pv;
                    snap[1] += nonneg(t.get("cached").or_else(|| t.get("cached_input_tokens")));
                    snap[2] += ov;
                    snap[3] += tv;
                    snap[4] += if has_num(t.get("total")) {
                        nonneg(t.get("total"))
                    } else {
                        pv + ov + tv
                    };
                }
            }
            if any {
                stats_cnt += 1;
                for i in 0..5 {
                    env_sum[i] += snap[i];
                }
            }
            continue;
        }
        if let Some(meta) = row
            .get("usageMetadata")
            .filter(|v| v.is_object())
            .or_else(|| {
                row.get("step_update")
                    .and_then(|s| s.get("usageMetadata"))
                    .filter(|v| v.is_object())
            })
        {
            let p = meta.get("promptTokenCount");
            let o = meta.get("candidatesTokenCount");
            let tot = meta.get("totalTokenCount");
            if has_num(p) || has_num(o) || has_num(tot) {
                meta_turns += 1;
                let pv = nonneg(p);
                let ov = nonneg(o);
                let tv = nonneg(meta.get("thoughtsTokenCount"));
                meta_sum[0] += pv;
                meta_sum[1] += nonneg(meta.get("cachedContentTokenCount"));
                meta_sum[2] += ov;
                meta_sum[3] += tv;
                meta_sum[4] += if has_num(tot) {
                    nonneg(tot)
                } else {
                    pv + ov + tv
                };
            }
        }
    }
    let observed = meta_turns > 0 || stats_cnt > 0;
    let counts = if meta_turns > 0 { meta_sum } else { env_sum };
    let turns = if meta_turns > 0 {
        meta_turns
    } else {
        stats_cnt
    };
    finalize_tokens(Some(agent_label), observed, turns, counts)
}

/// Extract normalized token usage from Codex, Claude, Gemini, or Agy JSON/JSONL logs.
pub fn extract_harness_tokens(
    raw_source: &str,
    explicit_agent: Option<&str>,
) -> HarnessTokenSummary {
    let records = parse_event_records(raw_source);
    let Some(agent) = detect_agent(&records, explicit_agent) else {
        return finalize_tokens(None, false, 0, [0.0; 5]);
    };
    match agent.as_str() {
        "codex" => extract_codex(&records),
        "claude" => extract_claude(&records),
        other => extract_gemini(&records, other),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TierResolution {
    pub enabled: bool,
    pub tier: Option<String>,
    pub agent: String,
    pub model: Option<String>,
    pub reasoning_effort: Option<String>,
}

fn default_tier_profile(agent: &str, tier: &str) -> (&'static str, &'static str) {
    match (agent, tier) {
        ("claude", "worker") => ("claude-sonnet-4-6", "medium"),
        ("claude", _) => ("claude-opus-4-6", "high"),
        ("gemini" | "agy", "worker") => ("gemini-2.5-flash", "medium"),
        ("gemini" | "agy", _) => ("gemini-2.5-pro", "high"),
        (_, "worker") => ("gpt-5.4-mini", "medium"),
        _ => ("gpt-5.4", "high"),
    }
}

pub fn is_model_tiering_enabled(explicit: Option<bool>, env: &BTreeMap<String, String>) -> bool {
    if let Some(flag) = explicit {
        return flag;
    }
    let raw = env
        .get("PDD_MODEL_TIERING")
        .map(|s| s.trim().to_ascii_lowercase())
        .unwrap_or_default();
    raw == "1" || raw == "true"
}

pub fn resolve_step_model_tier(
    agent: &str,
    step: Option<&str>,
    explicit_model: Option<&str>,
    explicit_effort: Option<&str>,
    tiering_enabled: Option<bool>,
    env: &BTreeMap<String, String>,
) -> Result<TierResolution, String> {
    let norm_agent = match agent.trim().to_ascii_lowercase().as_str() {
        "claude" => "claude",
        "gemini" => "gemini",
        "agy" => "agy",
        _ => "codex",
    };
    let clean_model = match explicit_model {
        Some(m) if !m.is_empty() => {
            if m != m.trim() || m.starts_with('-') || m.bytes().any(|b| b < 0x20 || b == 0x7f) {
                return Err(
                    "Invalid model name: must be nonblank without control characters or a leading dash."
                        .to_string(),
                );
            }
            Some(m.to_string())
        }
        _ => None,
    };
    let clean_effort = match explicit_effort {
        Some(e) if !e.trim().is_empty() => {
            let low = e.trim().to_ascii_lowercase();
            if !matches!(low.as_str(), "low" | "medium" | "high" | "xhigh") {
                return Err(
                    "Invalid reasoning effort: choose low, medium, high, or xhigh.".to_string(),
                );
            }
            Some(low)
        }
        _ => None,
    };
    let tier = step.and_then(classify_step_tier);
    let enabled = is_model_tiering_enabled(tiering_enabled, env);
    if !enabled || tier.is_none() {
        return Ok(TierResolution {
            enabled: false,
            tier: tier.map(String::from),
            agent: norm_agent.to_string(),
            model: clean_model,
            reasoning_effort: clean_effort,
        });
    }
    let t = tier.expect("checked");
    let (def_model, def_effort) = default_tier_profile(norm_agent, t);
    let env_model = env
        .get(if t == "worker" {
            "PDD_WORKER_MODEL"
        } else {
            "PDD_REVIEWER_MODEL"
        })
        .map(String::as_str);
    let env_effort = env
        .get(if t == "worker" {
            "PDD_WORKER_EFFORT"
        } else {
            "PDD_REVIEWER_EFFORT"
        })
        .map(String::as_str);
    let model = clean_model
        .or_else(|| env_model.filter(|s| !s.is_empty()).map(String::from))
        .unwrap_or_else(|| def_model.to_string());
    let effort = clean_effort
        .or_else(|| {
            env_effort
                .map(|s| s.trim().to_ascii_lowercase())
                .filter(|s| matches!(s.as_str(), "low" | "medium" | "high" | "xhigh"))
        })
        .unwrap_or_else(|| def_effort.to_string());
    Ok(TierResolution {
        enabled: true,
        tier: Some(t.to_string()),
        agent: norm_agent.to_string(),
        model: Some(model),
        reasoning_effort: Some(effort),
    })
}

pub fn build_tiered_agent_args(res: &TierResolution) -> Vec<String> {
    if !res.enabled {
        return match &res.model {
            Some(m) => vec!["--model".to_string(), m.clone()],
            None => Vec::new(),
        };
    }
    let mut args = Vec::new();
    if let Some(ref m) = res.model {
        args.push("--model".to_string());
        args.push(m.clone());
    }
    if let Some(ref e) = res.reasoning_effort {
        if res.agent == "codex" {
            args.push("-c".to_string());
            args.push(format!("model_reasoning_effort=\"{e}\""));
        } else if res.agent == "claude" {
            args.push("--effort".to_string());
            args.push(e.clone());
        }
    }
    args
}

#[derive(Debug, Clone)]
pub struct CapacityEstimateInput {
    pub targets: Vec<u32>,
    pub active_minutes_per_issue: f64,
    pub effective_tokens_per_issue: f64,
    pub prs_per_issue: f64,
    pub interpreter_calls_per_issue: f64,
    pub ci_minutes_per_pr: f64,
    pub suite_minutes_per_pr: f64,
    pub active_hours_per_day: f64,
    pub slots_per_machine: f64,
    pub check_slots_per_machine: f64,
    pub effective_tokens_per_account_day: f64,
    pub worker_share: f64,
    pub worker_tier_discount: f64,
}

impl Default for CapacityEstimateInput {
    fn default() -> Self {
        Self {
            targets: DAILY_CAPACITY_TARGETS.to_vec(),
            active_minutes_per_issue: 28.0,
            effective_tokens_per_issue: 180_000.0,
            prs_per_issue: 2.0,
            interpreter_calls_per_issue: 4.0,
            ci_minutes_per_pr: 8.0,
            suite_minutes_per_pr: 6.0,
            active_hours_per_day: 20.0,
            slots_per_machine: 4.0,
            check_slots_per_machine: 2.0,
            effective_tokens_per_account_day: 5_000_000.0,
            worker_share: 0.75,
            worker_tier_discount: 0.35,
        }
    }
}

/// Estimate daily machine, slot, account, CI, and token capacity for target issue throughput.
pub fn estimate_daily_capacity(input: &CapacityEstimateInput) -> Value {
    let targets = if input.targets.is_empty() {
        DAILY_CAPACITY_TARGETS.to_vec()
    } else {
        input.targets.clone()
    };
    let worker_share = input.worker_share.clamp(0.0, 1.0);
    let discount = input.worker_tier_discount.clamp(0.05, 1.0);
    let tiered_mult = worker_share * discount + (1.0 - worker_share);
    let slot_mins_per_day = (input.active_hours_per_day * 60.0).max(60.0);

    let mut rows = Vec::new();
    let mut by_target = serde_json::Map::new();
    for target in targets {
        let tf = target as f64;
        let suite_mins = round2(tf * input.prs_per_issue * input.suite_minutes_per_pr);
        let ci_mins = round2(tf * input.prs_per_issue * input.ci_minutes_per_pr);
        let active_mins = round2(tf * input.active_minutes_per_issue);
        let interp_calls = (tf * input.interpreter_calls_per_issue).ceil() as u64;
        let run_slots = (active_mins / slot_mins_per_day).ceil().max(1.0) as u64;
        let suite_slots = (suite_mins / slot_mins_per_day).ceil().max(1.0) as u64;
        let mach_runs = (run_slots as f64 / input.slots_per_machine.max(1.0)).ceil() as u64;
        let mach_suites =
            (suite_slots as f64 / input.check_slots_per_machine.max(1.0)).ceil() as u64;
        let machines_needed = mach_runs.max(mach_suites).max(1);
        let base_tok = round2(tf * input.effective_tokens_per_issue);
        let tiered_tok = round2(base_tok * tiered_mult);
        let savings_pct = if base_tok > 0.0 {
            round2(((base_tok - tiered_tok) / base_tok) * 100.0)
        } else {
            0.0
        };
        let acct_base = (base_tok / input.effective_tokens_per_account_day.max(1.0))
            .ceil()
            .max(1.0) as u64;
        let acct_tiered = (tiered_tok / input.effective_tokens_per_account_day.max(1.0))
            .ceil()
            .max(1.0) as u64;

        let mut pressures = [
            ("accounts", acct_tiered as f64 / 2.0),
            ("suite-slots", mach_suites as f64 / 2.0),
            ("run-slots", mach_runs as f64 / 2.0),
        ];
        pressures.sort_by(|a, b| b.1.total_cmp(&a.1));

        let row = json!({
            "targetIssuesPerDay": target,
            "runSlotsNeeded": run_slots,
            "suiteSlotsNeeded": suite_slots,
            "machinesNeeded": machines_needed,
            "accountsNeededBaseline": acct_base,
            "accountsNeededTiered": acct_tiered,
            "interpreterCallsPerDay": interp_calls,
            "ciMinutesPerDay": ci_mins,
            "suiteMinutesPerDay": suite_mins,
            "baselineEffectiveTokensPerDay": base_tok,
            "tieredEffectiveTokensPerDay": tiered_tok,
            "tokenSavingsPercent": savings_pct,
            "firstBottleneck": pressures[0].0,
        });
        by_target.insert(target.to_string(), row.clone());
        rows.push(row);
    }
    json!({
        "rows": rows,
        "byTarget": by_target,
    })
}
