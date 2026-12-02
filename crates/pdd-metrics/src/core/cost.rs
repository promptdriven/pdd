//! Local cost ledger capture, session JSONL positional token accounting,
//! person-wait/CI/suite tracking, and P50/P90 cost reporting (`src/cost-ledger.mjs`).

use pdd_infra::fs_safe::assert_safe_private_dir;
use pdd_infra::fs_safe::open_options_mode;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::OnceLock;

pub const CACHED_INPUT_WEIGHT: f64 = 0.1;
const DAY_MS: i64 = 86_400_000;
const CHUNK_BYTES: usize = 256 * 1024;
const OUTCOMES: &[&str] = &["merged", "reverted", "stuck", "closed", "parked"];

pub fn is_uuid(value: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r"(?i)^[0-9a-f]{8}-(?:[0-9a-f]{4}-){3}[0-9a-f]{12}$").expect("re")
    });
    re.is_match(value)
}

pub fn short_hash(value: &str) -> String {
    let mut h = Sha256::new();
    h.update(value.as_bytes());
    let digest = hex::encode(h.finalize());
    digest[..20].to_string()
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TokenBucket {
    pub account: String,
    pub agent: String,
    pub input: f64,
    pub cached_input: f64,
    pub output: f64,
    pub reasoning_output: f64,
    pub total: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TokenSummary {
    pub total_tokens: Option<f64>,
    pub uncached_input: Option<f64>,
    pub cache_hit_share: Option<f64>,
    pub effective_tokens: Option<f64>,
}

pub fn summarize_tokens(tokens: &[TokenBucket]) -> TokenSummary {
    if tokens.is_empty() {
        return TokenSummary {
            total_tokens: None,
            uncached_input: None,
            cache_hit_share: None,
            effective_tokens: None,
        };
    }
    let input: f64 = tokens.iter().map(|r| r.input).sum();
    let cached: f64 = tokens.iter().map(|r| r.cached_input).sum();
    let output: f64 = tokens.iter().map(|r| r.output).sum();
    let total_tokens: f64 = tokens.iter().map(|r| r.total).sum();
    let uncached_input = (input - cached).max(0.0);
    let cache_hit_share = if input > 0.0 {
        Some((cached / input).min(1.0))
    } else {
        None
    };
    let effective_tokens =
        ((uncached_input + CACHED_INPUT_WEIGHT * input.min(cached) + output) * 100.0).round()
            / 100.0;
    TokenSummary {
        total_tokens: Some(total_tokens),
        uncached_input: Some(uncached_input),
        cache_hit_share,
        effective_tokens: Some(effective_tokens),
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PersonCost {
    pub questions: u64,
    pub answers: u64,
    pub approvals: u64,
    pub waiting_minutes: f64,
    pub active_minutes: Option<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CostEvent {
    pub at: i64,
    pub metric: String,
    pub value: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub account: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub agent: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SessionCursor {
    pub account: String,
    pub agent: String,
    pub offset: u64,
    pub observed: bool,
    pub incomplete: bool,
    pub input: f64,
    pub cached_input: f64,
    pub output: f64,
    pub reasoning_output: f64,
    pub total: f64,
    #[serde(default)]
    pub messages: BTreeMap<String, [f64; 5]>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RunCostRecord {
    pub schema: String,
    pub captured_at: i64,
    pub outcome: String,
    pub outcome_at: i64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub explicit_outcome: Option<String>,
    pub tokens: Vec<TokenBucket>,
    pub sessions: BTreeMap<String, SessionCursor>,
    pub person: PersonCost,
    pub suite_minutes: Option<f64>,
    pub ci_minutes: Option<f64>,
    pub github_calls: u64,
    pub events: Vec<CostEvent>,
    pub measurements: BTreeMap<String, Value>,
    pub coverage: Vec<String>,
}

impl RunCostRecord {
    pub fn initial(outcome: &str, at: i64) -> Self {
        Self {
            schema: "pdd.cost.v1".to_string(),
            captured_at: at,
            outcome: outcome.to_string(),
            outcome_at: at,
            explicit_outcome: None,
            tokens: Vec::new(),
            sessions: BTreeMap::new(),
            person: PersonCost::default(),
            suite_minutes: None,
            ci_minutes: None,
            github_calls: 0,
            events: Vec::new(),
            measurements: BTreeMap::new(),
            coverage: vec!["not-captured".to_string()],
        }
    }
}

struct ReadBatch {
    values: Vec<Value>,
    offset: u64,
    backlog: bool,
    truncated: bool,
    oversized: bool,
}

fn read_jsonl_chunk(path: &Path, offset: u64, tail: bool) -> Option<ReadBatch> {
    let mut f = File::open(path).ok()?;
    let size = f.metadata().ok()?.len();
    let truncated = size < offset;
    let start = if tail {
        size.saturating_sub(CHUNK_BYTES as u64)
    } else if truncated {
        0
    } else {
        offset
    };
    f.seek(SeekFrom::Start(start)).ok()?;
    let to_read = (size.saturating_sub(start) as usize).min(CHUNK_BYTES);
    let mut buf = vec![0u8; to_read];
    let n = f.read(&mut buf).ok()?;
    buf.truncate(n);

    let last_nl = buf.iter().rposition(|&b| b == b'\n');
    let mut text = match last_nl {
        Some(pos) => String::from_utf8_lossy(&buf[..pos]).into_owned(),
        None => String::new(),
    };
    if tail && start > 0 {
        if let Some(first_nl) = text.find('\n') {
            text = text[first_nl + 1..].to_string();
        }
    }
    let oversized = last_nl.is_none() && n == CHUNK_BYTES;
    let next = start
        + match last_nl {
            Some(pos) => (pos + 1) as u64,
            None if oversized => n as u64,
            None => 0,
        };
    let mut values = Vec::new();
    for line in text.lines() {
        if let Ok(v) = serde_json::from_str::<Value>(line) {
            values.push(v);
        }
    }
    Some(ReadBatch {
        values,
        offset: next,
        backlog: next < size,
        truncated,
        oversized,
    })
}

fn token_values_from_usage(usage: &Value, agent: &str) -> Option<[f64; 5]> {
    let num = |k: &str| {
        usage
            .get(k)
            .and_then(Value::as_f64)
            .filter(|v| v.is_finite() && *v >= 0.0)
    };
    if agent == "codex" {
        let inp = num("input_tokens")?;
        let cached = num("cached_input_tokens").unwrap_or(0.0);
        let out = num("output_tokens")?;
        let reas = num("reasoning_output_tokens").unwrap_or(0.0);
        let tot = num("total_tokens")?;
        Some([inp, cached, out, reas, tot])
    } else {
        let raw_in = num("input_tokens").unwrap_or(0.0);
        let cc = num("cache_creation_input_tokens").unwrap_or(0.0);
        let cr = num("cache_read_input_tokens").unwrap_or(0.0);
        let out = num("output_tokens")?;
        let inp = raw_in + cc + cr;
        Some([inp, cr, out, 0.0, inp + out])
    }
}

/// Capture token usage from a Claude/Codex session JSONL file into `cost`.
pub fn capture_session_file(
    cost: &mut RunCostRecord,
    agent: &str,
    session_id: &str,
    config_dir: &Path,
    session_file: &Path,
    at: i64,
) {
    if !matches!(agent, "codex" | "claude") || !is_uuid(session_id) {
        cost.coverage.push("session-unavailable".to_string());
        return;
    }
    let account = format!("{agent}:{}", short_hash(&config_dir.to_string_lossy()));
    let identity = short_hash(&format!("{account}:{session_id}"));
    let mut saved = cost
        .sessions
        .remove(&identity)
        .unwrap_or_else(|| SessionCursor {
            account: account.clone(),
            agent: agent.to_string(),
            ..SessionCursor::default()
        });
    let Some(batch) = read_jsonl_chunk(session_file, saved.offset, agent == "codex") else {
        cost.coverage.push("session-unavailable".to_string());
        cost.sessions.insert(identity, saved);
        return;
    };
    if batch.backlog {
        cost.coverage.push("session-backlog".to_string());
    }
    if batch.truncated || batch.oversized {
        saved.incomplete = true;
    }
    if saved.incomplete {
        cost.coverage.push("session-truncated".to_string());
    }
    for row in &batch.values {
        if let Some(sid) = row.get("sessionId").and_then(Value::as_str) {
            if sid != session_id {
                continue;
            }
        }
        if agent == "codex" {
            if row.get("type").and_then(Value::as_str) != Some("event_msg") {
                continue;
            }
            let Some(payload) = row.get("payload") else {
                continue;
            };
            if payload.get("type").and_then(Value::as_str) != Some("token_count") {
                continue;
            }
            if let Some(tot) = payload.get("info").and_then(|i| i.get("total_token_usage")) {
                if let Some(vals) = token_values_from_usage(tot, "codex") {
                    saved.observed = true;
                    saved.input = saved.input.max(vals[0]);
                    saved.cached_input = saved.cached_input.max(vals[1]);
                    saved.output = saved.output.max(vals[2]);
                    saved.reasoning_output = saved.reasoning_output.max(vals[3]);
                    saved.total = saved.total.max(vals[4]);
                }
            }
        } else {
            if row.get("type").and_then(Value::as_str) != Some("assistant")
                || row.get("isMeta").and_then(Value::as_bool) == Some(true)
                || row.get("isApiErrorMessage").and_then(Value::as_bool) == Some(true)
            {
                continue;
            }
            let Some(usage) = row.get("message").and_then(|m| m.get("usage")) else {
                continue;
            };
            let msg_id = row
                .get("message")
                .and_then(|m| m.get("id"))
                .or_else(|| row.get("uuid"))
                .and_then(Value::as_str);
            let Some(mid) = msg_id else {
                cost.coverage.push("usage-identity-missing".to_string());
                continue;
            };
            if let Some(vals) = token_values_from_usage(usage, "claude") {
                saved.observed = true;
                let key = short_hash(mid);
                let prev = saved.messages.entry(key).or_insert([0.0; 5]);
                let deltas = [
                    (vals[0] - prev[0]).max(0.0),
                    (vals[1] - prev[1]).max(0.0),
                    (vals[2] - prev[2]).max(0.0),
                    (vals[3] - prev[3]).max(0.0),
                    (vals[4] - prev[4]).max(0.0),
                ];
                saved.input += deltas[0];
                saved.cached_input += deltas[1];
                saved.output += deltas[2];
                saved.reasoning_output += deltas[3];
                saved.total += deltas[4];
                for i in 0..5 {
                    prev[i] += deltas[i];
                }
            }
        }
    }
    saved.offset = batch.offset;
    if !saved.observed {
        cost.coverage.push("usage-unavailable".to_string());
    }
    cost.sessions.insert(identity, saved);

    let mut accounts: BTreeMap<String, TokenBucket> = BTreeMap::new();
    for s in cost.sessions.values() {
        if !s.observed {
            continue;
        }
        let e = accounts
            .entry(s.account.clone())
            .or_insert_with(|| TokenBucket {
                account: s.account.clone(),
                agent: s.agent.clone(),
                ..TokenBucket::default()
            });
        e.input += s.input;
        e.cached_input += s.cached_input;
        e.output += s.output;
        e.reasoning_output += s.reasoning_output;
        e.total += s.total;
    }
    let next_tokens: Vec<TokenBucket> = accounts.into_values().collect();
    for row in &next_tokens {
        let old = cost.tokens.iter().find(|o| o.account == row.account);
        let pairs = [
            ("input", row.input - old.map_or(0.0, |o| o.input)),
            (
                "cachedInput",
                row.cached_input - old.map_or(0.0, |o| o.cached_input),
            ),
            ("output", row.output - old.map_or(0.0, |o| o.output)),
            (
                "reasoningOutput",
                row.reasoning_output - old.map_or(0.0, |o| o.reasoning_output),
            ),
            ("total", row.total - old.map_or(0.0, |o| o.total)),
        ];
        for (metric, delta) in pairs {
            if delta > 0.0 || (metric == "total" && old.is_none()) {
                cost.events.push(CostEvent {
                    at,
                    metric: metric.to_string(),
                    value: delta,
                    account: Some(row.account.clone()),
                    agent: Some(row.agent.clone()),
                });
            }
        }
    }
    cost.tokens = next_tokens;
    cost.coverage.retain(|c| c != "not-captured");
    let deduped_cov: Vec<String> = cost
        .coverage
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    cost.coverage = deduped_cov;
    cost.captured_at = at;
}

/// Apply an idempotent cost measurement (`suiteMinutes`, `personMinutes`, `outcome`).
pub fn apply_cost_measurement(
    cost: &mut RunCostRecord,
    id: &str,
    suite_minutes: Option<f64>,
    person_minutes: Option<f64>,
    outcome: Option<&str>,
    at: i64,
) -> Result<(), String> {
    static ID_RE: OnceLock<Regex> = OnceLock::new();
    let id_re = ID_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_.-]{1,100}$").expect("re"));
    if !id_re.is_match(id) {
        return Err("Invalid cost measurement".to_string());
    }
    if suite_minutes.is_none() && person_minutes.is_none() && outcome.is_none() {
        return Err("Invalid cost measurement".to_string());
    }
    if suite_minutes.is_some_and(|v| !v.is_finite() || v < 0.0)
        || person_minutes.is_some_and(|v| !v.is_finite() || v < 0.0)
    {
        return Err("Invalid cost measurement".to_string());
    }
    if let Some(o) = outcome {
        if !OUTCOMES.contains(&o) {
            return Err("Invalid cost measurement".to_string());
        }
    }
    let mut obj = serde_json::Map::new();
    obj.insert("id".to_string(), json!(id));
    if let Some(o) = outcome {
        obj.insert("outcome".to_string(), json!(o));
    }
    if let Some(pm) = person_minutes {
        obj.insert("personMinutes".to_string(), json!(pm));
    }
    if let Some(sm) = suite_minutes {
        obj.insert("suiteMinutes".to_string(), json!(sm));
    }
    let val = Value::Object(obj);
    if let Some(prev) = cost.measurements.get(id) {
        if prev != &val {
            return Err("Cost measurement id conflict".to_string());
        }
        return Ok(());
    }
    cost.measurements.insert(id.to_string(), val);
    if let Some(sm) = suite_minutes {
        cost.suite_minutes = Some(cost.suite_minutes.unwrap_or(0.0) + sm);
        cost.events.push(CostEvent {
            at,
            metric: "suiteMinutes".to_string(),
            value: sm,
            account: None,
            agent: None,
        });
    }
    if let Some(pm) = person_minutes {
        cost.person.active_minutes = Some(cost.person.active_minutes.unwrap_or(0.0) + pm);
        cost.events.push(CostEvent {
            at,
            metric: "activeMinutes".to_string(),
            value: pm,
            account: None,
            agent: None,
        });
    }
    if let Some(o) = outcome {
        cost.explicit_outcome = Some(o.to_string());
        cost.outcome = o.to_string();
        cost.outcome_at = at;
    }
    Ok(())
}

pub fn record_cost_github(run_dir: &Path, at: i64) {
    if assert_safe_private_dir(run_dir, false, None, "cost ledger dir").is_err() {
        return;
    }
    let path = run_dir.join("github-cost.jsonl");
    let mut opts = OpenOptions::new();
    opts.create(true).append(true);
    open_options_mode(&mut opts, 0o600);
    if let Ok(mut f) = opts.open(&path) {
        let _ = writeln!(f, "{}", json!({ "at": at }));
    }
}

pub fn read_github_call_count(run_dir: &Path) -> u64 {
    let Ok(raw) = fs::read_to_string(run_dir.join("github-cost.jsonl")) else {
        return 0;
    };
    raw.lines()
        .filter(|line| {
            serde_json::from_str::<Value>(line)
                .ok()
                .and_then(|v| v.get("at").and_then(Value::as_f64))
                .is_some_and(|n| n.is_finite() && n >= 0.0)
        })
        .count() as u64
}

#[derive(Debug, Clone)]
pub struct CostRunSummaryInput {
    pub repo: String,
    pub issue: u64,
    pub run_id: String,
    pub started_at: i64,
    pub cost: RunCostRecord,
}

fn aggregate_costs(costs: &[&RunCostRecord]) -> Value {
    let mut tok_map: BTreeMap<String, TokenBucket> = BTreeMap::new();
    let mut questions = 0u64;
    let mut answers = 0u64;
    let mut approvals = 0u64;
    let mut waiting = 0.0f64;
    let mut active: Option<f64> = None;
    let mut suite: Option<f64> = None;
    let mut ci: Option<f64> = None;
    let mut gh = 0u64;
    for c in costs {
        for r in &c.tokens {
            let e = tok_map
                .entry(r.account.clone())
                .or_insert_with(|| TokenBucket {
                    account: r.account.clone(),
                    agent: r.agent.clone(),
                    ..TokenBucket::default()
                });
            e.input += r.input;
            e.cached_input += r.cached_input;
            e.output += r.output;
            e.reasoning_output += r.reasoning_output;
            e.total += r.total;
        }
        questions += c.person.questions;
        answers += c.person.answers;
        approvals += c.person.approvals;
        waiting += c.person.waiting_minutes;
        if let Some(a) = c.person.active_minutes {
            active = Some(active.unwrap_or(0.0) + a);
        }
        if let Some(s) = c.suite_minutes {
            suite = Some(suite.unwrap_or(0.0) + s);
        }
        if let Some(m) = c.ci_minutes {
            ci = Some(ci.unwrap_or(0.0) + m);
        }
        gh += c.github_calls;
    }
    let sorted: Vec<TokenBucket> = tok_map.into_values().collect();
    let ts = summarize_tokens(&sorted);
    json!({
        "totalTokens": ts.total_tokens,
        "uncachedInput": ts.uncached_input,
        "cacheHitShare": ts.cache_hit_share,
        "effectiveTokens": ts.effective_tokens,
        "tokens": sorted,
        "person": {
            "questions": questions,
            "answers": answers,
            "approvals": approvals,
            "waitingMinutes": waiting,
            "activeMinutes": active,
        },
        "suiteMinutes": suite,
        "ciMinutes": ci,
        "githubCalls": gh,
    })
}

fn aggregate_events(events: &[&CostEvent]) -> Value {
    let mut tok_map: BTreeMap<String, TokenBucket> = BTreeMap::new();
    let mut questions = 0u64;
    let mut answers = 0u64;
    let mut approvals = 0u64;
    let mut waiting = 0.0f64;
    let mut active: Option<f64> = None;
    let mut suite: Option<f64> = None;
    let mut ci: Option<f64> = None;
    let mut gh = 0u64;
    for e in events {
        if let Some(ref acct) = e.account {
            let b = tok_map.entry(acct.clone()).or_insert_with(|| TokenBucket {
                account: acct.clone(),
                agent: e.agent.clone().unwrap_or_default(),
                ..TokenBucket::default()
            });
            match e.metric.as_str() {
                "input" => b.input += e.value,
                "cachedInput" => b.cached_input += e.value,
                "output" => b.output += e.value,
                "reasoningOutput" => b.reasoning_output += e.value,
                "total" => b.total += e.value,
                _ => {}
            }
        } else {
            match e.metric.as_str() {
                "questions" => questions += e.value as u64,
                "answers" => answers += e.value as u64,
                "approvals" => approvals += e.value as u64,
                "waitingMinutes" => waiting += e.value,
                "activeMinutes" => active = Some(active.unwrap_or(0.0) + e.value),
                "suiteMinutes" => suite = Some(suite.unwrap_or(0.0) + e.value),
                "ciMinutes" => ci = Some(ci.unwrap_or(0.0) + e.value),
                "githubCalls" => gh += e.value as u64,
                _ => {}
            }
        }
    }
    let sorted: Vec<TokenBucket> = tok_map.into_values().collect();
    let ts = summarize_tokens(&sorted);
    json!({
        "totalTokens": ts.total_tokens,
        "uncachedInput": ts.uncached_input,
        "cacheHitShare": ts.cache_hit_share,
        "effectiveTokens": ts.effective_tokens,
        "tokens": sorted,
        "person": {
            "questions": questions,
            "answers": answers,
            "approvals": approvals,
            "waitingMinutes": waiting,
            "activeMinutes": active,
        },
        "suiteMinutes": suite,
        "ciMinutes": ci,
        "githubCalls": gh,
    })
}

fn percentile_rows(rows: &[Value], q: f64) -> Value {
    if rows.is_empty() {
        return Value::Null;
    }
    let rank_f = |vals: Vec<f64>| -> Value {
        let mut clean: Vec<f64> = vals
            .into_iter()
            .filter(|v| v.is_finite() && *v >= 0.0)
            .collect();
        if clean.is_empty() {
            return Value::Null;
        }
        clean.sort_by(|a, b| a.total_cmp(b));
        let idx = ((clean.len() as f64 * q).ceil() as usize)
            .saturating_sub(1)
            .min(clean.len() - 1);
        json!(clean[idx])
    };
    let pick_top = |k: &str| {
        rank_f(
            rows.iter()
                .filter_map(|r| r.get(k).and_then(Value::as_f64))
                .collect(),
        )
    };
    let pick_person = |k: &str| {
        rank_f(
            rows.iter()
                .filter_map(|r| {
                    r.get("person")
                        .and_then(|p| p.get(k))
                        .and_then(Value::as_f64)
                })
                .collect(),
        )
    };
    let mut acct_agents: BTreeMap<String, String> = BTreeMap::new();
    for r in rows {
        if let Some(arr) = r.get("tokens").and_then(Value::as_array) {
            for t in arr {
                if let Some(acct) = t.get("account").and_then(Value::as_str) {
                    let ag = t
                        .get("agent")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string();
                    acct_agents.entry(acct.to_string()).or_insert(ag);
                }
            }
        }
    }
    let token_pcts: Vec<Value> = acct_agents
        .into_iter()
        .map(|(account, agent)| {
            let pick_tok = |field: &str| {
                rank_f(
                    rows.iter()
                        .map(|r| {
                            r.get("tokens")
                                .and_then(Value::as_array)
                                .and_then(|arr| {
                                    arr.iter().find(|t| {
                                        t.get("account").and_then(Value::as_str)
                                            == Some(account.as_str())
                                    })
                                })
                                .and_then(|t| t.get(field))
                                .and_then(Value::as_f64)
                                .unwrap_or(0.0)
                        })
                        .collect(),
                )
            };
            json!({
                "account": account,
                "agent": agent,
                "input": pick_tok("input"),
                "cachedInput": pick_tok("cachedInput"),
                "output": pick_tok("output"),
                "reasoningOutput": pick_tok("reasoningOutput"),
                "total": pick_tok("total"),
            })
        })
        .collect();
    json!({
        "totalTokens": pick_top("totalTokens"),
        "uncachedInput": pick_top("uncachedInput"),
        "cacheHitShare": pick_top("cacheHitShare"),
        "effectiveTokens": pick_top("effectiveTokens"),
        "suiteMinutes": pick_top("suiteMinutes"),
        "ciMinutes": pick_top("ciMinutes"),
        "githubCalls": pick_top("githubCalls"),
        "person": {
            "questions": pick_person("questions"),
            "answers": pick_person("answers"),
            "approvals": pick_person("approvals"),
            "waitingMinutes": pick_person("waitingMinutes"),
            "activeMinutes": pick_person("activeMinutes"),
        },
        "tokens": token_pcts,
    })
}

/// Generate a `pdd.cost-report.v1` cost summary with last-day and last-week windows + P50/P90.
pub fn cost_report(runs: &[CostRunSummaryInput], now: i64) -> Value {
    let public_rows: Vec<Value> = runs
        .iter()
        .map(|r| {
            let ts = summarize_tokens(&r.cost.tokens);
            json!({
                "repo": r.repo,
                "issue": r.issue,
                "runId": r.run_id,
                "outcome": r.cost.outcome,
                "outcomeAt": r.cost.outcome_at,
                "totalTokens": ts.total_tokens,
                "uncachedInput": ts.uncached_input,
                "cacheHitShare": ts.cache_hit_share,
                "effectiveTokens": ts.effective_tokens,
                "tokens": r.cost.tokens,
                "person": r.cost.person,
                "suiteMinutes": r.cost.suite_minutes,
                "ciMinutes": r.cost.ci_minutes,
                "githubCalls": r.cost.github_calls,
                "coverage": r.cost.coverage,
            })
        })
        .collect();

    let window = |days: i64| {
        let since = now - days * DAY_MS;
        let mut groups: BTreeMap<String, Vec<&CostRunSummaryInput>> = BTreeMap::new();
        for r in runs {
            let key = format!("{}#{}", r.repo.to_ascii_lowercase(), r.issue);
            groups.entry(key).or_default().push(r);
        }
        let mut merged_aggs = Vec::new();
        for mut grp in groups.into_values() {
            grp.sort_by_key(|r| std::cmp::Reverse(r.started_at));
            if let Some(latest) = grp.first() {
                if latest.cost.outcome == "merged"
                    && latest.cost.outcome_at > since
                    && latest.cost.outcome_at <= now
                {
                    let refs: Vec<&RunCostRecord> = grp.iter().map(|g| &g.cost).collect();
                    merged_aggs.push(aggregate_costs(&refs));
                }
            }
        }
        let win_events: Vec<&CostEvent> = runs
            .iter()
            .flat_map(|r| r.cost.events.iter())
            .filter(|e| e.at > since && e.at <= now)
            .collect();
        let coverage: Vec<String> = runs
            .iter()
            .flat_map(|r| r.cost.coverage.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        json!({
            "since": since,
            "totals": aggregate_events(&win_events),
            "coverage": coverage,
            "mergedIssues": merged_aggs.len(),
            "p50": percentile_rows(&merged_aggs, 0.5),
            "p90": percentile_rows(&merged_aggs, 0.9),
        })
    };

    json!({
        "schema": "pdd.cost-report.v1",
        "generatedAt": now,
        "runs": public_rows,
        "day": window(1),
        "week": window(7),
    })
}

fn fmt_opt_num(v: Option<&Value>) -> String {
    match v.and_then(Value::as_f64) {
        Some(n) if n.is_finite() => {
            let r = (n * 100.0).round() / 100.0;
            if (r - r.round()).abs() < 1e-9 {
                format!("{}", r as i64)
            } else {
                format!("{r}")
            }
        }
        _ => "unknown".to_string(),
    }
}

fn fmt_opt_pct(v: Option<&Value>) -> String {
    match v.and_then(Value::as_f64) {
        Some(n) if n.is_finite() => format!("{:.1}%", n * 100.0),
        _ => "n/a".to_string(),
    }
}

fn describe_row(row: &Value) -> String {
    if row.is_null() {
        return "no merged issues".to_string();
    }
    let tok = if row.get("totalTokens").is_none_or(Value::is_null) {
        "unknown tokens".to_string()
    } else {
        format!(
            "{} tokens ({} analytical effective @ 0.1x cached, uncached input {}, cache hit {})",
            fmt_opt_num(row.get("totalTokens")),
            fmt_opt_num(row.get("effectiveTokens")),
            fmt_opt_num(row.get("uncachedInput")),
            fmt_opt_pct(row.get("cacheHitShare")),
        )
    };
    let p = row.get("person");
    format!(
        "{tok}; CI {} min; suite {} min; GitHub {}; person Q/A/approvals {}/{}/{}, active {} min, wait {} min",
        fmt_opt_num(row.get("ciMinutes")),
        fmt_opt_num(row.get("suiteMinutes")),
        fmt_opt_num(row.get("githubCalls")),
        fmt_opt_num(p.and_then(|x| x.get("questions"))),
        fmt_opt_num(p.and_then(|x| x.get("answers"))),
        fmt_opt_num(p.and_then(|x| x.get("approvals"))),
        fmt_opt_num(p.and_then(|x| x.get("activeMinutes"))),
        fmt_opt_num(p.and_then(|x| x.get("waitingMinutes"))),
    )
}

/// Format human-readable cost ledger status lines.
pub fn cost_status_lines(report: &Value) -> String {
    let mut lines = vec![
        "Issue costs (local measured usage; analytical effective tokens weight cached input at 0.1x, not dollar billing):".to_string(),
    ];
    for key in ["day", "week"] {
        let Some(row) = report.get(key) else {
            continue;
        };
        let merged_n = row.get("mergedIssues").and_then(Value::as_u64).unwrap_or(0);
        lines.push(format!(
            "Last {key}: {}",
            describe_row(row.get("totals").unwrap_or(&Value::Null))
        ));
        lines.push(format!(
            "  Per merged issue ({merged_n}): P50 {}; P90 {}",
            describe_row(row.get("p50").unwrap_or(&Value::Null)),
            describe_row(row.get("p90").unwrap_or(&Value::Null)),
        ));
        if let Some(toks) = row
            .get("totals")
            .and_then(|t| t.get("tokens"))
            .and_then(Value::as_array)
        {
            for tok in toks {
                if let Ok(bucket) = serde_json::from_value::<TokenBucket>(tok.clone()) {
                    let summary = summarize_tokens(std::slice::from_ref(&bucket));
                    lines.push(format!(
                        "  {}: {} tokens, {} analytical effective @ 0.1x cached (input {}, uncached {}, cached {} [{}], output {}, reasoning {})",
                        bucket.account,
                        fmt_opt_num(Some(&json!(bucket.total))),
                        fmt_opt_num(summary.effective_tokens.map(|v| json!(v)).as_ref()),
                        fmt_opt_num(Some(&json!(bucket.input))),
                        fmt_opt_num(summary.uncached_input.map(|v| json!(v)).as_ref()),
                        fmt_opt_num(Some(&json!(bucket.cached_input))),
                        fmt_opt_pct(summary.cache_hit_share.map(|v| json!(v)).as_ref()),
                        fmt_opt_num(Some(&json!(bucket.output))),
                        fmt_opt_num(Some(&json!(bucket.reasoning_output))),
                    ));
                }
            }
        }
        if let Some(cov) = row.get("coverage").and_then(Value::as_array) {
            let items: Vec<&str> = cov.iter().filter_map(Value::as_str).collect();
            if !items.is_empty() {
                lines.push(format!("  Coverage: {}", items.join(", ")));
            }
        }
    }
    let runs = report
        .get("runs")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let mut out_parts = Vec::new();
    for o in ["running", "merged", "reverted", "stuck", "closed", "parked"] {
        let count = runs
            .iter()
            .filter(|r| r.get("outcome").and_then(Value::as_str) == Some(o))
            .count();
        out_parts.push(format!("{o} {count}"));
    }
    lines.push(format!("Outcomes: {}", out_parts.join(", ")));
    lines.join("\n")
}
