//! Local zero-AI-call RunJudge for `pdd mcp` (`try_check` & `try_open`/`try_state` progress).
//! Exact pure-Rust port of `@promptdriven/runtime-client@1.1.4/src/runtime/agent-judge.mjs`.

use pdd_infra::path::posix_basename;
use serde_json::{Map, Value};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct RecordedRun {
    pub id: String,
    pub action_id: Option<Value>,
    pub replayed: Option<bool>,
    pub entry: String,
    pub input: Value,
    pub world_before: Option<Value>,
    pub result: Option<Value>,
    pub error: Option<Value>,
    pub world_after: Option<Value>,
    pub calls: Option<Value>,
    pub recording_available: Option<bool>,
    pub lossless: bool,
    pub saved: Option<String>,
}

impl RecordedRun {
    pub fn to_public_json(&self) -> Value {
        let mut obj = Map::new();
        obj.insert("id".to_string(), Value::String(self.id.clone()));
        if let Some(ref aid) = self.action_id {
            obj.insert("action_id".to_string(), aid.clone());
        }
        if let Some(rep) = self.replayed {
            obj.insert("replayed".to_string(), Value::Bool(rep));
        }
        obj.insert("entry".to_string(), Value::String(self.entry.clone()));
        obj.insert("input".to_string(), self.input.clone());
        if let Some(ref wb) = self.world_before {
            obj.insert("world_before".to_string(), wb.clone());
        }
        if let Some(ref err) = self.error {
            obj.insert("error".to_string(), err.clone());
        } else {
            obj.insert(
                "result".to_string(),
                self.result.clone().unwrap_or(Value::Null),
            );
            obj.insert("error".to_string(), Value::Null);
        }
        if let Some(ref wa) = self.world_after {
            obj.insert("world_after".to_string(), wa.clone());
        }
        if let Some(ref calls) = self.calls {
            obj.insert("calls".to_string(), calls.clone());
        }
        if let Some(ra) = self.recording_available {
            obj.insert("recording_available".to_string(), Value::Bool(ra));
        }
        obj.insert("lossless".to_string(), Value::Bool(self.lossless));
        Value::Object(obj)
    }
}

fn contains_step_result_ref(val: &Value) -> bool {
    match val {
        Value::Array(arr) => arr.iter().any(contains_step_result_ref),
        Value::Object(map) => {
            map.contains_key("$step_result") || map.values().any(contains_step_result_ref)
        }
        _ => false,
    }
}

fn valid_pointer(path: &str) -> bool {
    if path.is_empty() {
        return true;
    }
    if !path.starts_with('/') {
        return false;
    }
    let bytes = path.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] == b'~' {
            match bytes.get(i + 1) {
                Some(b'0') | Some(b'1') => {}
                _ => return false,
            }
        }
    }
    true
}

#[derive(Debug, Clone)]
enum LookupResult {
    Found(Value),
    Missing,
    Unavailable,
    Invalid,
}

fn at_pointer(value: &Value, path: &str) -> LookupResult {
    if !valid_pointer(path) {
        return LookupResult::Invalid;
    }
    if path.is_empty() {
        return LookupResult::Found(value.clone());
    }
    let mut cur = value;
    for raw_seg in path[1..].split('/') {
        let seg = raw_seg.replace("~1", "/").replace("~0", "~");
        match cur {
            Value::Object(map) => match map.get(&seg) {
                Some(next) => cur = next,
                None => return LookupResult::Missing,
            },
            Value::Array(arr) => {
                let Ok(idx) = seg.parse::<usize>() else {
                    return LookupResult::Missing;
                };
                match arr.get(idx) {
                    Some(next) => cur = next,
                    None => return LookupResult::Missing,
                }
            }
            _ => return LookupResult::Missing,
        }
    }
    LookupResult::Found(cur.clone())
}

fn is_count_map(val: &Value) -> bool {
    val.as_object()
        .is_some_and(|m| m.values().all(|v| v.as_u64().is_some()))
}

fn has_recorded_calls(run: &RecordedRun) -> bool {
    if run.recording_available == Some(false) {
        return false;
    }
    let Some(calls_obj) = run.calls.as_ref().and_then(Value::as_object) else {
        return false;
    };
    let has_internal = calls_obj.contains_key("internal");
    let has_resources = calls_obj.contains_key("resources");
    if !has_internal && !has_resources {
        return false;
    }
    if has_internal && !calls_obj.get("internal").is_some_and(is_count_map) {
        return false;
    }
    if has_resources && !calls_obj.get("resources").is_some_and(is_count_map) {
        return false;
    }
    true
}

fn decode_hex_utf8(hex_str: &str) -> Option<String> {
    if hex_str.is_empty() || !hex_str.len().is_multiple_of(2) {
        return None;
    }
    let bytes = hex::decode(hex_str).ok()?;
    String::from_utf8(bytes).ok()
}

fn prompt_stem(decoded: &str) -> &str {
    let base = posix_basename(decoded);
    base.strip_suffix(".prompt.md").unwrap_or(base)
}

fn resolve_calls_pointer(calls: &Value, path: &str) -> LookupResult {
    let direct = at_pointer(calls, path);
    if matches!(direct, LookupResult::Found(_) | LookupResult::Invalid) {
        return direct;
    }
    let Some(calls_obj) = calls.as_object() else {
        return direct;
    };
    let (bucket_name, rest) = if let Some(r) = path.strip_prefix("/resources/") {
        ("resources", r)
    } else if let Some(r) = path.strip_prefix("/internal/") {
        ("internal", r)
    } else {
        return direct;
    };
    if rest.contains('/') {
        return direct;
    }
    let req_key = rest.replace("~1", "/").replace("~0", "~");
    let Some(bucket) = calls_obj.get(bucket_name).and_then(Value::as_object) else {
        return direct;
    };
    let mut matches = Vec::new();
    for (k, count_val) in bucket {
        if bucket_name == "internal" {
            if let Some(hex_part) = k.strip_prefix("path-") {
                if let Some(decoded) = decode_hex_utf8(hex_part) {
                    if prompt_stem(&decoded) == req_key {
                        matches.push(count_val.clone());
                    }
                }
            }
            continue;
        }
        if let Some(rest_k) = k.strip_prefix("path-") {
            if let Some((hex_part, suffix)) = rest_k.split_once('-') {
                if let Some(decoded) = decode_hex_utf8(hex_part) {
                    if format!("{}-{suffix}", prompt_stem(&decoded)) == req_key {
                        matches.push(count_val.clone());
                    }
                }
            }
        }
    }
    if matches.len() == 1 {
        LookupResult::Found(matches.remove(0))
    } else {
        direct
    }
}

fn observed_target(run: &RecordedRun, target: &str, path: &str) -> LookupResult {
    if target == "world" {
        return match &run.world_after {
            None => LookupResult::Unavailable,
            Some(wa) => at_pointer(wa, path),
        };
    }
    let has_error = run.error.as_ref().is_some_and(|v| !v.is_null());
    let has_result = !has_error && run.result.is_some();
    if target == "result" {
        return if has_result {
            at_pointer(run.result.as_ref().unwrap_or(&Value::Null), path)
        } else if has_error {
            LookupResult::Missing
        } else {
            LookupResult::Unavailable
        };
    }
    if target == "error" {
        return if has_error {
            at_pointer(run.error.as_ref().unwrap_or(&Value::Null), path)
        } else if has_result {
            LookupResult::Missing
        } else {
            LookupResult::Unavailable
        };
    }
    LookupResult::Unavailable
}

fn ranked_state(states: &[&str]) -> &'static str {
    for cand in ["fail", "differs", "tried", "todo", "pass"] {
        if states.contains(&cand) {
            return cand;
        }
    }
    "todo"
}

fn step_entry_label(step: &Value) -> String {
    let ep = step.get("entry_path").and_then(Value::as_str).unwrap_or("");
    let op = step.get("operation").and_then(Value::as_str).unwrap_or("");
    format!("{ep}#{op}")
}

fn expected_start(scenario: &Value, index: usize) -> Option<Value> {
    if index == 0 {
        let iw = scenario.get("initial_world")?;
        return (!contains_step_result_ref(iw)).then(|| iw.clone());
    }
    let prev = scenario.get("steps")?.as_array()?.get(index - 1)?;
    let vals: Vec<&Value> = prev
        .get("checks")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter(|c| {
            c.get("target").and_then(Value::as_str) == Some("world")
                && c.get("op").and_then(Value::as_str) == Some("equals")
                && c.get("path").and_then(Value::as_str) == Some("")
        })
        .filter_map(|c| c.get("value"))
        .collect();
    if vals.is_empty() {
        return None;
    }
    let first = vals[0];
    if vals
        .iter()
        .all(|v| v.is_object() && !contains_step_result_ref(v) && *v == first)
    {
        Some(first.clone())
    } else {
        None
    }
}

pub struct RunJudge {
    scenario: Value,
    official: HashSet<String>,
    history: HashMap<String, Value>,
    evidence: HashMap<String, String>,
    tried: HashSet<String>,
}

impl RunJudge {
    pub fn new(scenario: Value) -> Self {
        Self {
            scenario,
            official: HashSet::new(),
            history: HashMap::new(),
            evidence: HashMap::new(),
            tried: HashSet::new(),
        }
    }

    pub fn bindings(&self) -> Vec<Value> {
        let criteria = self
            .scenario
            .get("criteria")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let steps = self
            .scenario
            .get("steps")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let mut out = Vec::new();
        for c in criteria {
            let Some(cid) = c.get("id").and_then(Value::as_str) else {
                continue;
            };
            let found_step = steps.iter().find(|s| {
                let has_check = s
                    .get("checks")
                    .and_then(Value::as_array)
                    .is_some_and(|chks| {
                        chks.iter()
                            .any(|ch| ch.get("criterion_id").and_then(Value::as_str) == Some(cid))
                    });
                has_check && !s.get("input").is_some_and(contains_step_result_ref)
            });
            if let Some(st) = found_step {
                out.push(serde_json::json!({
                    "id": cid,
                    "entry": step_entry_label(st),
                    "input": st.get("input").cloned().unwrap_or(Value::Null),
                }));
            }
        }
        out
    }

    pub fn snapshot(&self) -> Value {
        let criteria = self
            .scenario
            .get("criteria")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let steps = self
            .scenario
            .get("steps")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        let mut items = Vec::with_capacity(criteria.len());
        let mut pass_count = 0usize;
        let mut parts = Vec::with_capacity(criteria.len());

        for c in criteria {
            let cid = c.get("id").and_then(Value::as_str).unwrap_or("");
            let required: Vec<usize> = steps
                .iter()
                .enumerate()
                .filter_map(|(i, s)| {
                    s.get("checks")
                        .and_then(Value::as_array)
                        .is_some_and(|chks| {
                            chks.iter().any(|ch| {
                                ch.get("criterion_id").and_then(Value::as_str) == Some(cid)
                            })
                        })
                        .then_some(i)
                })
                .collect();
            let states: Vec<&str> = required
                .iter()
                .map(|i| {
                    self.evidence
                        .get(&format!("{cid}:{i}"))
                        .map(String::as_str)
                        .unwrap_or("todo")
                })
                .collect();
            let mut state = ranked_state(&states);
            if state == "todo" && (self.tried.contains(cid) || states.iter().any(|&s| s != "todo"))
            {
                state = "tried";
            }
            if state == "pass" {
                pass_count += 1;
            }
            let mark = match state {
                "pass" => "✓",
                "fail" => "✗",
                "differs" | "tried" => "~",
                _ => "·",
            };
            let is_official = self.official.contains(cid);
            parts.push(format!(
                "{cid}{mark}{}",
                if is_official { " (check ✓)" } else { "" }
            ));
            let mut item = Map::new();
            item.insert("id".to_string(), Value::String(cid.to_string()));
            item.insert("state".to_string(), Value::String(state.to_string()));
            if is_official {
                item.insert("check_passed".to_string(), Value::Bool(true));
            }
            items.push(Value::Object(item));
        }

        let line = format!(
            "Story progress: {pass_count} of {} pass · {}",
            items.len(),
            parts.join(" ")
        );
        serde_json::json!({
            "line": line,
            "items": items,
        })
    }

    pub fn record(&mut self, run: &RecordedRun) -> Value {
        if !run.id.is_empty() {
            if let Some(prev) = self.history.get(&run.id) {
                return prev.clone();
            }
        }
        let criteria = self
            .scenario
            .get("criteria")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let steps = self
            .scenario
            .get("steps")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();

        let exact: Vec<(usize, &Value)> = steps
            .iter()
            .enumerate()
            .filter(|(_, s)| {
                step_entry_label(s) == run.entry
                    && !s.get("input").is_some_and(contains_step_result_ref)
                    && s.get("input") == Some(&run.input)
            })
            .collect();
        let matched = !exact.is_empty();

        struct EvalItem {
            id: String,
            state: &'static str,
            compared: usize,
            unchecked: Vec<String>,
            first_difference: Option<Value>,
        }

        let mut items: Vec<EvalItem> = Vec::new();
        let mut all_starts: Vec<bool> = Vec::new();
        let mut first_difference: Option<Value> = None;

        if !matched {
            for c in &criteria {
                let cid = c.get("id").and_then(Value::as_str).unwrap_or("");
                let relevant = steps.iter().any(|s| {
                    step_entry_label(s) == run.entry
                        && s.get("checks")
                            .and_then(Value::as_array)
                            .is_some_and(|chks| {
                                chks.iter().any(|ch| {
                                    ch.get("criterion_id").and_then(Value::as_str) == Some(cid)
                                })
                            })
                });
                if relevant {
                    self.tried.insert(cid.to_string());
                    items.push(EvalItem {
                        id: cid.to_string(),
                        state: "tried",
                        compared: 0,
                        unchecked: Vec::new(),
                        first_difference: None,
                    });
                }
            }
        }

        for &(index, step) in &exact {
            let exp_start = expected_start(&self.scenario, index);
            let same = exp_start
                .as_ref()
                .zip(run.world_before.as_ref())
                .is_some_and(|(e, wb)| e == wb);
            all_starts.push(same);

            let step_checks = step
                .get("checks")
                .and_then(Value::as_array)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            for c in &criteria {
                let cid = c.get("id").and_then(Value::as_str).unwrap_or("");
                let checks: Vec<&Value> = step_checks
                    .iter()
                    .filter(|ch| ch.get("criterion_id").and_then(Value::as_str) == Some(cid))
                    .collect();
                if checks.is_empty() {
                    continue;
                }
                let mut item = EvalItem {
                    id: cid.to_string(),
                    state: "tried",
                    compared: 0,
                    unchecked: Vec::new(),
                    first_difference: None,
                };
                let push_skip = |list: &mut Vec<String>, reason: &str| {
                    if !list.iter().any(|r| r == reason) {
                        list.push(reason.to_string());
                    }
                };

                for ch in checks {
                    let target = ch.get("target").and_then(Value::as_str).unwrap_or("");
                    let op = ch.get("op").and_then(Value::as_str).unwrap_or("");
                    let path = ch.get("path").and_then(Value::as_str).unwrap_or("");
                    let expected_val = ch.get("value");

                    if target == "calls" {
                        let valid_op = matches!(op, "equals" | "not_equals" | "one_of" | "count");
                        let Some(exp) = expected_val else {
                            push_skip(&mut item.unchecked, "unsupported check not checked here");
                            continue;
                        };
                        let op_shape_ok = valid_op
                            && valid_pointer(path)
                            && (op != "one_of" || exp.as_array().is_some_and(|a| !a.is_empty()))
                            && (op != "count" || exp.as_u64().is_some());
                        if !op_shape_ok {
                            push_skip(&mut item.unchecked, "unsupported check not checked here");
                            continue;
                        }
                        if contains_step_result_ref(exp) {
                            push_skip(
                                &mut item.unchecked,
                                "step-result reference not checked here",
                            );
                            continue;
                        }
                        if run.recording_available == Some(false) {
                            push_skip(
                                &mut item.unchecked,
                                "calls not checked: dispatch recording unavailable",
                            );
                            continue;
                        }
                        if !has_recorded_calls(run) {
                            push_skip(
                                &mut item.unchecked,
                                "calls not checked: dispatch recording data unavailable",
                            );
                            continue;
                        }
                        let actual =
                            resolve_calls_pointer(run.calls.as_ref().unwrap_or(&Value::Null), path);
                        item.compared += 1;
                        let (actual_missing, actual_val) = match actual {
                            LookupResult::Found(v) => (false, v),
                            _ => (true, Value::Null),
                        };
                        let mut got = actual_val.clone();
                        let passed = match op {
                            "equals" => !actual_missing && actual_val == *exp,
                            "not_equals" => !actual_missing && actual_val != *exp,
                            "one_of" => {
                                !actual_missing
                                    && exp.as_array().is_some_and(|arr| arr.contains(&actual_val))
                            }
                            "count" => {
                                let counted: Option<u64> = if actual_missing {
                                    None
                                } else if let Some(obj) = actual_val.as_object() {
                                    if obj.values().all(|v| v.as_i64().is_some()) {
                                        Some(
                                            obj.values()
                                                .filter(|v| v.as_i64().is_some_and(|n| n > 0))
                                                .count()
                                                as u64,
                                        )
                                    } else {
                                        Some(obj.len() as u64)
                                    }
                                } else if let Some(arr) = actual_val.as_array() {
                                    Some(arr.len() as u64)
                                } else {
                                    actual_val.as_str().map(|s| s.chars().count() as u64)
                                };
                                got = counted
                                    .map(|c| Value::Number(c.into()))
                                    .unwrap_or(Value::Null);
                                counted.is_some_and(|c| Some(c) == exp.as_u64())
                            }
                            _ => false,
                        };
                        if !passed {
                            let mut diff = Map::new();
                            diff.insert("target".to_string(), Value::String(target.to_string()));
                            diff.insert("path".to_string(), Value::String(path.to_string()));
                            if op != "equals" {
                                diff.insert("op".to_string(), Value::String(op.to_string()));
                            }
                            diff.insert("expected".to_string(), exp.clone());
                            diff.insert("got".to_string(), got);
                            if actual_missing {
                                diff.insert("missing".to_string(), Value::Bool(true));
                            }
                            let diff_val = Value::Object(diff);
                            if item.first_difference.is_none() {
                                item.first_difference = Some(diff_val.clone());
                            }
                            if first_difference.is_none() {
                                first_difference = Some(diff_val);
                            }
                        }
                        continue;
                    }

                    let Some(exp) = expected_val else {
                        push_skip(&mut item.unchecked, "unsupported check not checked here");
                        continue;
                    };
                    if op != "equals"
                        || !matches!(target, "result" | "error" | "world")
                        || !valid_pointer(path)
                    {
                        push_skip(&mut item.unchecked, "unsupported check not checked here");
                        continue;
                    }
                    if contains_step_result_ref(exp) {
                        push_skip(
                            &mut item.unchecked,
                            "step-result reference not checked here",
                        );
                        continue;
                    }
                    if target == "world" && !same {
                        push_skip(
                            &mut item.unchecked,
                            "world not checked: different or unknown starting data",
                        );
                        continue;
                    }
                    if target == "result"
                        && !run.lossless
                        && (path == "/stdout"
                            || path.starts_with("/stdout/")
                            || (path.is_empty()
                                && exp.as_object().is_some_and(|o| o.contains_key("stdout"))))
                    {
                        push_skip(
                            &mut item.unchecked,
                            "ledger stdout not checked: lossless result required",
                        );
                        continue;
                    }
                    let actual = observed_target(run, target, path);
                    if matches!(actual, LookupResult::Unavailable) {
                        push_skip(
                            &mut item.unchecked,
                            &format!("{target} not checked: observation unavailable"),
                        );
                        continue;
                    }
                    item.compared += 1;
                    let (missing, actual_val) = match actual {
                        LookupResult::Found(v) => (false, v),
                        _ => (true, Value::Null),
                    };
                    if missing || actual_val != *exp {
                        let mut diff = Map::new();
                        diff.insert("target".to_string(), Value::String(target.to_string()));
                        diff.insert("path".to_string(), Value::String(path.to_string()));
                        diff.insert("expected".to_string(), exp.clone());
                        diff.insert("got".to_string(), actual_val);
                        if missing {
                            diff.insert("missing".to_string(), Value::Bool(true));
                        }
                        let diff_val = Value::Object(diff);
                        if item.first_difference.is_none() {
                            item.first_difference = Some(diff_val.clone());
                        }
                        if first_difference.is_none() {
                            first_difference = Some(diff_val);
                        }
                    }
                }

                item.state = if item.first_difference.is_some() {
                    if same {
                        "fail"
                    } else {
                        "differs"
                    }
                } else if item.compared > 0 {
                    "pass"
                } else {
                    "tried"
                };
                self.evidence
                    .insert(format!("{cid}:{index}"), item.state.to_string());
                items.push(item);
            }
        }

        let mut merged_vals: Vec<Value> = Vec::new();
        let mut merged_states: Vec<&str> = Vec::new();
        for c in &criteria {
            let cid = c.get("id").and_then(Value::as_str).unwrap_or("");
            let rows: Vec<&EvalItem> = items.iter().filter(|i| i.id == cid).collect();
            if rows.is_empty() {
                continue;
            }
            let r_states: Vec<&str> = rows.iter().map(|i| i.state).collect();
            let st = ranked_state(&r_states);
            merged_states.push(st);
            let compared: usize = rows.iter().map(|i| i.compared).sum();
            let mut unchecked = Vec::new();
            for r in &rows {
                for u in &r.unchecked {
                    if !unchecked.contains(u) {
                        unchecked.push(u.clone());
                    }
                }
            }
            let diff = rows.iter().find_map(|i| i.first_difference.clone());
            let mut obj = Map::new();
            obj.insert("id".to_string(), Value::String(cid.to_string()));
            obj.insert("state".to_string(), Value::String(st.to_string()));
            obj.insert(
                "compared".to_string(),
                Value::Number((compared as u64).into()),
            );
            obj.insert(
                "unchecked".to_string(),
                Value::Array(unchecked.into_iter().map(Value::String).collect()),
            );
            if let Some(d) = diff {
                obj.insert("first_difference".to_string(), d);
            }
            merged_vals.push(Value::Object(obj));
        }

        let overall = ranked_state(&merged_states);
        let start_matches = matched && all_starts.iter().all(|&b| b);
        let mut verdict = Map::new();
        verdict.insert("state".to_string(), Value::String(overall.to_string()));
        verdict.insert("matched".to_string(), Value::Bool(matched));
        verdict.insert("start_matches".to_string(), Value::Bool(start_matches));
        verdict.insert("items".to_string(), Value::Array(merged_vals));
        if let Some(fd) = first_difference {
            verdict.insert("first_difference".to_string(), fd);
        }
        if let Some((_, first_step)) = exact.first() {
            if let Some(sid) = first_step.get("step_id").and_then(Value::as_str) {
                verdict.insert("step_id".to_string(), Value::String(sid.to_string()));
            }
        }
        let verdict_val = Value::Object(verdict);
        if !run.id.is_empty() {
            self.history.insert(run.id.clone(), verdict_val.clone());
        }
        verdict_val
    }
}
