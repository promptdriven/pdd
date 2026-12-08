// Prompt: prompts/cli/vector-export.prompt.md

use pdd_core::scenario::compile_scenario;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_root;
use pdd_infra::path::{is_canonical_repo_path, rel_posix};
use serde::Serialize;
use serde_json::{json, Map, Number, Value};
use std::collections::HashSet;
use std::fs;
use std::io::{self, IsTerminal, Read, Write};
use std::path::{Path, PathBuf};

pub const FORMAL_VECTORS_SCHEMA: &str = "pdd.formal-vectors.v1";
pub const FORMAL_EXPORT_RESULT_SCHEMA: &str = "pdd.formal-vectors-export.v1";
pub const DEFAULT_EXPORT_MAX_STEPS: usize = 15;

const EXACT_BIGINT_SENTINEL: &str = "\u{0000}__PDD_EXACT_BIGINT__:";

const ALLOWED_SPEC_KEYS: &[&str] = &[
    "schema_version",
    "story_path",
    "entry_path",
    "default_op",
    "default_criterion",
    "kind",
    "stateful",
    "initial_world",
    "simulation",
    "seeds",
    "cases",
];

const ALLOWED_CASE_KEYS: &[&str] = &[
    "id",
    "op",
    "entry_path",
    "criterion",
    "input",
    "from",
    "patch",
    "set",
    "error",
    "expect",
    "expect_world",
    "checks",
];

const ITF_META_STATE_KEYS: &[&str] = &["#meta", "action", "op", "input", "result", "error"];

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VectorExportRefusal {
    code: String,
    section: String,
    message: String,
    hint: String,
}

impl VectorExportRefusal {
    pub fn new(
        code: impl Into<String>,
        section: impl Into<String>,
        message: impl Into<String>,
        hint: Option<String>,
    ) -> Self {
        Self {
            code: code.into(),
            section: section.into(),
            message: message.into(),
            hint: hint.unwrap_or_else(|| {
                "Fix the formal vector input and rerun `pdd vector export`.".to_string()
            }),
        }
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn section(&self) -> &str {
        &self.section
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn hint(&self) -> &str {
        &self.hint
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ExportedScenarioFile {
    path: String,
    doc: Value,
    #[serde(skip_serializing)]
    text: String,
    step_count: usize,
    check_count: usize,
}

impl ExportedScenarioFile {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn doc(&self) -> &Value {
        &self.doc
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn step_count(&self) -> usize {
        self.step_count
    }

    pub fn check_count(&self) -> usize {
        self.check_count
    }
}

#[derive(Debug, Clone)]
pub struct VectorExportResult {
    schema_version: &'static str,
    files: Vec<ExportedScenarioFile>,
    warnings: Vec<String>,
}

impl VectorExportResult {
    pub fn schema_version(&self) -> &'static str {
        self.schema_version
    }

    pub fn files(&self) -> &[ExportedScenarioFile] {
        &self.files
    }

    pub fn warnings(&self) -> &[String] {
        &self.warnings
    }
}

#[derive(Debug, Clone, Default)]
pub struct ItfConvertOptions<'a> {
    pub story_path: Option<&'a str>,
    pub entry_path: Option<&'a str>,
    pub default_op: Option<&'a str>,
    pub default_criterion: Option<&'a str>,
    pub initial_world: Option<&'a Value>,
    pub simulation: Option<&'a Value>,
}

#[derive(Debug, Clone)]
pub struct VectorExportOptions<'a> {
    pub story_path: Option<&'a str>,
    pub entry_path: Option<&'a str>,
    pub default_op: Option<&'a str>,
    pub default_criterion: Option<&'a str>,
    pub max_steps: usize,
    pub split: bool,
    pub output_base_path: &'a str,
    pub story_source: Option<&'a str>,
}

impl Default for VectorExportOptions<'_> {
    fn default() -> Self {
        Self {
            story_path: None,
            entry_path: None,
            default_op: None,
            default_criterion: None,
            max_steps: DEFAULT_EXPORT_MAX_STEPS,
            split: false,
            output_base_path: "tests/formal-export.json",
            story_source: None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct VectorExportRequest<'a> {
    pub cwd: &'a Path,
    pub input_path: Option<&'a str>,
    pub out_path: Option<&'a str>,
    pub story_path: Option<&'a str>,
    pub entry_path: Option<&'a str>,
    pub op: Option<&'a str>,
    pub criterion: Option<&'a str>,
    pub max_steps: usize,
    pub split: bool,
    pub write: bool,
    pub json: bool,
}

fn is_exact_integer_text(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    let digits = if bytes[0] == b'-' { &bytes[1..] } else { bytes };
    if digits.is_empty() {
        return false;
    }
    if digits.len() == 1 {
        return digits[0].is_ascii_digit();
    }
    matches!(digits[0], b'1'..=b'9') && digits[1..].iter().all(u8::is_ascii_digit)
}

fn parse_exact_bigint_value(raw: &str) -> Option<Value> {
    let s = raw.trim();
    if !is_exact_integer_text(s) {
        return None;
    }
    if let Ok(n) = s.parse::<i64>() {
        return Some(Value::Number(Number::from(n)));
    }
    if let Ok(n) = s.parse::<u64>() {
        return Some(Value::Number(Number::from(n)));
    }
    Some(Value::String(format!("{EXACT_BIGINT_SENTINEL}{s}")))
}

/// JS key order: array-index keys ("2", "10") first in numeric order, then
/// the other keys in insertion order. Matches `JSON.parse`/`JSON.stringify`.
fn js_key_order(value: &Value) -> Value {
    match value {
        Value::Array(items) => Value::Array(items.iter().map(js_key_order).collect()),
        Value::Object(map) => {
            let mut index_keys: Vec<(u32, &String)> = map
                .keys()
                .filter_map(|k| js_array_index(k).map(|i| (i, k)))
                .collect();
            index_keys.sort_unstable();
            let other_keys = map.keys().filter(|k| js_array_index(k).is_none());
            index_keys
                .into_iter()
                .map(|(_, k)| k)
                .chain(other_keys)
                .map(|k| (k.clone(), js_key_order(&map[k])))
                .collect::<Map<_, _>>()
                .into()
        }
        other => other.clone(),
    }
}

fn js_array_index(key: &str) -> Option<u32> {
    let n: u32 = key.parse().ok()?;
    (n != u32::MAX && n.to_string() == key).then_some(n)
}

fn stringify_exact_json_pretty(value: &Value) -> String {
    let raw = serde_json::to_string_pretty(&js_key_order(value)).unwrap_or_default();
    if !raw.contains("__PDD_EXACT_BIGINT__:") {
        return raw;
    }
    let needle = "\"\\u0000__PDD_EXACT_BIGINT__:";
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw.as_str();
    while let Some(pos) = rest.find(needle) {
        out.push_str(&rest[..pos]);
        let after = &rest[pos + needle.len()..];
        if let Some(end_q) = after.find('"') {
            let digits = &after[..end_q];
            if is_exact_integer_text(digits) {
                out.push_str(digits);
                rest = &after[end_q + 1..];
                continue;
            }
        }
        out.push_str(needle);
        rest = after;
    }
    out.push_str(rest);
    out
}

fn is_valid_pointer(ptr: &str) -> bool {
    if !ptr.starts_with('/') {
        return false;
    }
    let bytes = ptr.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'~' {
            if i + 1 >= bytes.len() || !matches!(bytes[i + 1], b'0' | b'1') {
                return false;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    true
}

fn encode_pointer_token(key: &str) -> String {
    key.replace('~', "~0").replace('/', "~1")
}

pub fn normalize_itf_value(value: &Value) -> Value {
    match value {
        Value::Array(arr) => Value::Array(arr.iter().map(normalize_itf_value).collect()),
        Value::Object(map) => {
            if map.len() == 1 {
                if let Some(Value::String(raw_big)) = map.get("#bigint") {
                    return parse_exact_bigint_value(raw_big)
                        .unwrap_or_else(|| Value::String(raw_big.clone()));
                }
                if let Some(Value::Array(tup)) = map.get("#tup") {
                    return Value::Array(tup.iter().map(normalize_itf_value).collect());
                }
                if let Some(Value::Array(set)) = map.get("#set") {
                    return Value::Array(set.iter().map(normalize_itf_value).collect());
                }
                if let Some(Value::Array(pairs)) = map.get("#map") {
                    let all_string_pairs = pairs.iter().all(|pair| {
                        pair.as_array()
                            .is_some_and(|p| p.len() == 2 && p[0].is_string())
                    });
                    if all_string_pairs {
                        let mut mapped = Map::new();
                        for pair in pairs {
                            let arr = pair.as_array().expect("checked");
                            let k = arr[0].as_str().expect("checked").to_string();
                            mapped.insert(k, normalize_itf_value(&arr[1]));
                        }
                        return Value::Object(mapped);
                    }
                    return Value::Array(pairs.iter().map(normalize_itf_value).collect());
                }
            }
            let mut out = Map::new();
            for (k, v) in map {
                if k == "#meta" {
                    continue;
                }
                out.insert(k.clone(), normalize_itf_value(v));
            }
            Value::Object(out)
        }
        other => other.clone(),
    }
}

fn is_itf_trace_doc(doc: &Value) -> bool {
    let Some(obj) = doc.as_object() else {
        return false;
    };
    let Some(states) = obj.get("states").and_then(Value::as_array) else {
        return false;
    };
    if obj.contains_key("#meta") {
        return true;
    }
    states
        .iter()
        .any(|s| s.as_object().is_some_and(|m| m.contains_key("#meta")))
}

pub fn convert_itf_trace(
    itf_doc: &Value,
    opts: &ItfConvertOptions<'_>,
) -> Result<Value, VectorExportRefusal> {
    if !is_itf_trace_doc(itf_doc) {
        return Err(VectorExportRefusal::new(
            "invalid-itf",
            "states",
            "Input is not a Quint/Apalache ITF trace object with \"#meta\" and \"states\".",
            None,
        ));
    }
    let raw_states = itf_doc
        .get("states")
        .and_then(Value::as_array)
        .expect("checked by is_itf_trace_doc");
    if raw_states.len() < 2 {
        return Err(VectorExportRefusal::new(
            "invalid-itf",
            "states",
            "ITF trace requires at least 2 states (initial state 0 plus >= 1 transition state).",
            None,
        ));
    }
    let mut states: Vec<Map<String, Value>> = Vec::with_capacity(raw_states.len());
    for s in raw_states {
        if !s.is_object() {
            return Err(VectorExportRefusal::new(
                "invalid-itf",
                "states",
                "Every ITF trace state must be a JSON object.",
                None,
            ));
        }
        match normalize_itf_value(s) {
            Value::Object(m) => states.push(m),
            _ => {
                return Err(VectorExportRefusal::new(
                    "invalid-itf",
                    "states",
                    "Every ITF trace state must be a JSON object.",
                    None,
                ));
            }
        }
    }

    let state0 = &states[0];
    let mut derived_world = Map::new();
    for (k, v) in state0 {
        if !ITF_META_STATE_KEYS.contains(&k.as_str()) {
            derived_world.insert(k.clone(), v.clone());
        }
    }
    let world = match opts.initial_world.and_then(Value::as_object) {
        Some(w) => w.clone(),
        None => derived_world,
    };

    let default_criterion = opts.default_criterion.unwrap_or("1");
    let mut cases = Vec::with_capacity(states.len().saturating_sub(1));

    for i in 1..states.len() {
        let prev = &states[i - 1];
        let cur = &states[i];

        if let Some(act) = cur.get("action") {
            if !act.as_str().is_some_and(|s| !s.trim().is_empty()) {
                return Err(VectorExportRefusal::new(
                    "invalid-itf",
                    format!("states[{i}].action"),
                    format!(
                        "ITF transition state {i} \"action\" must be a nonblank string when provided."
                    ),
                    None,
                ));
            }
        }
        if let Some(op_val) = cur.get("op") {
            if !op_val.as_str().is_some_and(|s| !s.trim().is_empty()) {
                return Err(VectorExportRefusal::new(
                    "invalid-itf",
                    format!("states[{i}].op"),
                    format!(
                        "ITF transition state {i} \"op\" must be a nonblank string when provided."
                    ),
                    None,
                ));
            }
        }
        if let Some(inp) = cur.get("input") {
            if !inp.is_object() {
                return Err(VectorExportRefusal::new(
                    "invalid-itf",
                    format!("states[{i}].input"),
                    format!(
                        "ITF transition state {i} \"input\" must be a JSON object when provided."
                    ),
                    None,
                ));
            }
        }

        let op = cur
            .get("action")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .or_else(|| {
                cur.get("op")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
            })
            .or_else(|| opts.default_op.map(str::trim).filter(|s| !s.is_empty()));

        let Some(op_str) = op else {
            return Err(VectorExportRefusal::new(
                "missing-operation",
                format!("states[{i}]"),
                format!(
                    "ITF transition state {i} has no \"action\" or \"op\" field and no --op fallback was provided."
                ),
                Some(
                    "Pass --op <operation> or include an \"action\" field on each transition state."
                        .to_string(),
                ),
            ));
        };

        let input = cur
            .get("input")
            .cloned()
            .unwrap_or_else(|| Value::Object(Map::new()));
        let mut step_case = Map::new();
        step_case.insert("id".into(), Value::String(format!("case-{i}")));
        step_case.insert("op".into(), Value::String(op_str.to_string()));
        step_case.insert(
            "criterion".into(),
            Value::String(default_criterion.to_string()),
        );
        step_case.insert("input".into(), input);

        if let Some(err_str) = cur
            .get("error")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            step_case.insert("error".into(), Value::String(err_str.to_string()));
        } else if let Some(res_obj) = cur
            .get("result")
            .and_then(Value::as_object)
            .filter(|m| !m.is_empty())
        {
            let mut expect = Map::new();
            for (k, v) in res_obj {
                expect.insert(format!("/{}", encode_pointer_token(k)), v.clone());
            }
            step_case.insert("expect".into(), Value::Object(expect));
        } else {
            let mut expect = Map::new();
            for (k, v) in cur {
                if ITF_META_STATE_KEYS.contains(&k.as_str()) {
                    continue;
                }
                if prev.get(k) != Some(v) {
                    expect.insert(format!("/{}", encode_pointer_token(k)), v.clone());
                }
            }
            if expect.is_empty() {
                for (k, v) in cur {
                    if !ITF_META_STATE_KEYS.contains(&k.as_str()) {
                        expect.insert(format!("/{}", encode_pointer_token(k)), v.clone());
                    }
                }
            }
            if !expect.is_empty() {
                step_case.insert("expect".into(), Value::Object(expect));
            }
        }
        cases.push(Value::Object(step_case));
    }

    let mut spec = Map::new();
    spec.insert(
        "schema_version".into(),
        Value::String(FORMAL_VECTORS_SCHEMA.to_string()),
    );
    if let Some(sp) = opts.story_path.map(str::trim).filter(|s| !s.is_empty()) {
        spec.insert("story_path".into(), Value::String(sp.to_string()));
    }
    if let Some(ep) = opts.entry_path.map(str::trim).filter(|s| !s.is_empty()) {
        spec.insert("entry_path".into(), Value::String(ep.to_string()));
    }
    if let Some(dop) = opts.default_op.map(str::trim).filter(|s| !s.is_empty()) {
        spec.insert("default_op".into(), Value::String(dop.to_string()));
    }
    spec.insert(
        "default_criterion".into(),
        Value::String(default_criterion.to_string()),
    );
    if !world.is_empty() {
        spec.insert("initial_world".into(), Value::Object(world));
    }
    if let Some(sim) = opts
        .simulation
        .and_then(Value::as_object)
        .filter(|m| !m.is_empty())
    {
        spec.insert("simulation".into(), Value::Object(sim.clone()));
    }
    spec.insert("cases".into(), Value::Array(cases));
    Ok(Value::Object(spec))
}

pub fn format_companion_output_paths(base_path: &str, chunk_count: usize) -> Vec<String> {
    let raw = if base_path.is_empty() {
        "tests/formal-export.json"
    } else {
        base_path
    };
    let clean = raw.strip_prefix("./").unwrap_or(raw);
    let count = chunk_count.max(1);
    if count <= 1 {
        return vec![clean.to_string()];
    }
    let width = count.to_string().len().max(2);
    let has_json = clean
        .get(clean.len().saturating_sub(5)..)
        .is_some_and(|suffix| suffix.eq_ignore_ascii_case(".json"));
    let (prefix, suffix) = if has_json {
        (&clean[..clean.len() - 5], &clean[clean.len() - 5..])
    } else {
        (clean, ".json")
    };
    let mut out = Vec::with_capacity(count);
    for i in 1..=count {
        out.push(format!("{prefix}-{i:0width$}{suffix}"));
    }
    out
}

fn normalize_criterion_value(raw: Option<&Value>, fallback: Option<&str>) -> Option<String> {
    match raw {
        Some(Value::Null) | None => fallback
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from),
        Some(Value::Number(n)) => n.as_u64().filter(|&v| v >= 1).map(|v| v.to_string()),
        Some(Value::String(s)) => {
            let trimmed = s.trim();
            if trimmed.is_empty() {
                None
            } else {
                Some(trimmed.to_string())
            }
        }
        Some(_) => None,
    }
}

struct BuiltStep {
    step: Value,
    check_count: usize,
}

fn build_step_from_case(
    raw_case: &Value,
    index: usize,
    default_op: Option<&str>,
    default_entry_path: Option<&str>,
    default_criterion: &str,
    seen_ids: &mut HashSet<String>,
) -> Result<BuiltStep, VectorExportRefusal> {
    let section = format!("cases[{index}]");
    let Some(obj) = raw_case.as_object() else {
        return Err(VectorExportRefusal::new(
            "invalid-case",
            section,
            format!("cases[{index}] must be a JSON object."),
            None,
        ));
    };
    for key in obj.keys() {
        if !ALLOWED_CASE_KEYS.contains(&key.as_str()) {
            return Err(VectorExportRefusal::new(
                "invalid-case",
                format!("{section}.{key}"),
                format!("Unknown key \"{key}\" on {section}."),
                None,
            ));
        }
    }

    let trimmed_id = match obj.get("id") {
        None => format!("case-{}", index + 1),
        Some(v) => {
            let Some(s) = v.as_str().map(str::trim).filter(|s| !s.is_empty()) else {
                return Err(VectorExportRefusal::new(
                    "invalid-case",
                    format!("{section}.id"),
                    format!("{section}.id must be a nonblank string."),
                    None,
                ));
            };
            s.to_string()
        }
    };
    if !seen_ids.insert(trimmed_id.clone()) {
        return Err(VectorExportRefusal::new(
            "duplicate-step-id",
            format!("{section}.id"),
            format!("Duplicate case id \"{trimmed_id}\"."),
            None,
        ));
    }

    if let Some(op_v) = obj.get("op") {
        if !op_v.as_str().is_some_and(|s| !s.trim().is_empty()) {
            return Err(VectorExportRefusal::new(
                "invalid-case",
                format!("{section}.op"),
                format!("{section}.op must be a nonblank string when provided."),
                None,
            ));
        }
    }
    if let Some(ep_v) = obj.get("entry_path") {
        if !ep_v.as_str().is_some_and(|s| !s.trim().is_empty()) {
            return Err(VectorExportRefusal::new(
                "invalid-case",
                format!("{section}.entry_path"),
                format!("{section}.entry_path must be a nonblank string when provided."),
                None,
            ));
        }
    }

    let op = obj
        .get("op")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .or_else(|| default_op.map(str::trim).filter(|s| !s.is_empty()));
    let Some(op_str) = op else {
        return Err(VectorExportRefusal::new(
            "missing-operation",
            format!("{section}.op"),
            format!("{section} requires \"op\" (or top-level \"default_op\" / --op)."),
            None,
        ));
    };

    if obj.contains_key("from") && obj.contains_key("input") {
        return Err(VectorExportRefusal::new(
            "invalid-case",
            section,
            format!("cases[{index}] cannot specify both \"from\" and \"input\"."),
            None,
        ));
    }

    let Some(criterion) = normalize_criterion_value(obj.get("criterion"), Some(default_criterion))
    else {
        return Err(VectorExportRefusal::new(
            "invalid-criterion",
            format!("{section}.criterion"),
            format!("{section}.criterion must be a nonblank criterion ID or positive integer."),
            None,
        ));
    };

    let mut check_list: Vec<Value> = Vec::new();
    let mut expected_error: Option<String> = None;
    if let Some(err_val) = obj.get("error").filter(|v| !v.is_null()) {
        let Some(err_s) = err_val.as_str().map(str::trim).filter(|s| !s.is_empty()) else {
            return Err(VectorExportRefusal::new(
                "invalid-case",
                format!("{section}.error"),
                format!("{section}.error must be a nonblank error code string."),
                None,
            ));
        };
        expected_error = Some(err_s.to_string());
        check_list.push(json!(["error", "=", err_s]));
    }

    if let Some(exp) = obj.get("expect") {
        let Some(exp_obj) = exp.as_object() else {
            return Err(VectorExportRefusal::new(
                "invalid-case",
                format!("{section}.expect"),
                format!(
                    "{section}.expect must be a plain object mapping JSON Pointers to expected values."
                ),
                None,
            ));
        };
        for (ptr, val) in exp_obj {
            if !is_valid_pointer(ptr) {
                return Err(VectorExportRefusal::new(
                    "invalid-pointer",
                    format!("{section}.expect"),
                    format!(
                        "Invalid JSON Pointer \"{ptr}\" in {section}.expect; pointers must start with \"/\"."
                    ),
                    None,
                ));
            }
            check_list.push(json!(["result", ptr, "=", val.clone()]));
        }
    }

    if let Some(exp_w) = obj.get("expect_world") {
        let Some(exp_obj) = exp_w.as_object() else {
            return Err(VectorExportRefusal::new(
                "invalid-case",
                format!("{section}.expect_world"),
                format!(
                    "{section}.expect_world must be a plain object mapping JSON Pointers to expected values."
                ),
                None,
            ));
        };
        for (ptr, val) in exp_obj {
            if !is_valid_pointer(ptr) {
                return Err(VectorExportRefusal::new(
                    "invalid-pointer",
                    format!("{section}.expect_world"),
                    format!(
                        "Invalid JSON Pointer \"{ptr}\" in {section}.expect_world; pointers must start with \"/\"."
                    ),
                    None,
                ));
            }
            check_list.push(json!(["world", ptr, "=", val.clone()]));
        }
    }

    if let Some(raw_checks) = obj.get("checks") {
        let Some(arr) = raw_checks.as_array() else {
            return Err(VectorExportRefusal::new(
                "invalid-check",
                format!("{section}.checks"),
                format!("{section}.checks must be an array of Short JSON check tuples."),
                None,
            ));
        };
        for (ci, tuple) in arr.iter().enumerate() {
            let valid = tuple
                .as_array()
                .is_some_and(|t| t.len() >= 2 && t[0].is_string());
            if !valid {
                return Err(VectorExportRefusal::new(
                    "invalid-check",
                    format!("{section}.checks[{ci}]"),
                    format!(
                        "{section}.checks[{ci}] must be a non-empty Short JSON check tuple array."
                    ),
                    None,
                ));
            }
            check_list.push(tuple.clone());
        }
    }

    if check_list.is_empty() {
        return Err(VectorExportRefusal::new(
            "missing-checks",
            section,
            format!(
                "cases[{index}] (\"{trimmed_id}\") has zero checks; supply \"expect\", \"expect_world\", \"error\", or \"checks\"."
            ),
            None,
        ));
    }

    let check_count = check_list.len();
    let mut step = Map::new();
    step.insert("id".into(), Value::String(trimmed_id));
    step.insert("op".into(), Value::String(op_str.to_string()));
    if let Some(ep) = obj.get("entry_path").and_then(Value::as_str).map(str::trim) {
        if Some(ep) != default_entry_path {
            step.insert("entry_path".into(), Value::String(ep.to_string()));
        }
    }
    if let Some(from) = obj.get("from") {
        step.insert("from".into(), from.clone());
    } else {
        step.insert(
            "input".into(),
            obj.get("input")
                .cloned()
                .unwrap_or_else(|| Value::Object(Map::new())),
        );
    }
    if let Some(patch) = obj.get("patch") {
        step.insert("patch".into(), patch.clone());
    }
    if let Some(set_val) = obj.get("set") {
        step.insert("set".into(), set_val.clone());
    }
    if let Some(err_s) = expected_error {
        step.insert("error".into(), Value::String(err_s));
    }
    let mut checks_map = Map::new();
    checks_map.insert(criterion, Value::Array(check_list));
    step.insert("checks".into(), Value::Object(checks_map));

    Ok(BuiltStep {
        step: Value::Object(step),
        check_count,
    })
}

fn collect_step_ref_ids(value: &Value, out: &mut HashSet<String>) {
    match value {
        Value::Array(items) => {
            for item in items {
                collect_step_ref_ids(item, out);
            }
        }
        Value::Object(map) => {
            if map.len() == 1 {
                if let Some(spec) = map.get("$step") {
                    match spec {
                        Value::String(s) => {
                            let id = s.split('#').next().unwrap_or(s);
                            if !id.is_empty() {
                                out.insert(id.to_string());
                            }
                        }
                        Value::Array(arr) => {
                            if let Some(id) = arr.first().and_then(Value::as_str) {
                                if !id.is_empty() {
                                    out.insert(id.to_string());
                                }
                            }
                        }
                        _ => {}
                    }
                    return;
                }
                if let Some(Value::Object(sr)) = map.get("$step_result") {
                    if let Some(id) = sr.get("step_id").and_then(Value::as_str) {
                        if !id.is_empty() {
                            out.insert(id.to_string());
                        }
                    }
                    return;
                }
            }
            for v in map.values() {
                collect_step_ref_ids(v, out);
            }
        }
        _ => {}
    }
}

fn step_referenced_ids(step: &Value) -> HashSet<String> {
    let mut refs = HashSet::new();
    if let Some(obj) = step.as_object() {
        for key in ["input", "patch", "set"] {
            if let Some(v) = obj.get(key) {
                collect_step_ref_ids(v, &mut refs);
            }
        }
    }
    refs
}

fn partition_into_chain_aware_chunks(
    built_steps: Vec<BuiltStep>,
    max_steps: usize,
) -> Result<Vec<Vec<BuiltStep>>, VectorExportRefusal> {
    let mut id_to_index = std::collections::HashMap::with_capacity(built_steps.len());
    for (i, item) in built_steps.iter().enumerate() {
        if let Some(id) = item.step.get("id").and_then(Value::as_str) {
            id_to_index.insert(id.to_string(), i);
        }
    }
    let mut merged: Vec<(usize, usize)> = Vec::new();
    for (i, item) in built_steps.iter().enumerate() {
        let mut start = i;
        for ref_id in step_referenced_ids(&item.step) {
            if let Some(&dep_idx) = id_to_index.get(&ref_id) {
                if dep_idx < start {
                    start = dep_idx;
                }
            }
        }
        let mut cur_start = start;
        let mut cur_end = i;
        while let Some(&(prev_s, prev_e)) = merged.last() {
            if cur_start <= prev_e {
                merged.pop();
                cur_start = cur_start.min(prev_s);
                cur_end = cur_end.max(prev_e);
            } else {
                break;
            }
        }
        merged.push((cur_start, cur_end));
    }

    let mut step_slots: Vec<Option<BuiltStep>> = built_steps.into_iter().map(Some).collect();
    let mut chunks: Vec<Vec<BuiltStep>> = Vec::new();
    let mut current: Vec<BuiltStep> = Vec::new();
    for (start, end) in merged {
        let group_len = end - start + 1;
        if group_len > max_steps {
            let first_id = step_slots[start]
                .as_ref()
                .and_then(|s| s.step.get("id"))
                .and_then(Value::as_str)
                .unwrap_or("case");
            let last_id = step_slots[end]
                .as_ref()
                .and_then(|s| s.step.get("id"))
                .and_then(Value::as_str)
                .unwrap_or("case");
            return Err(VectorExportRefusal::new(
                "step-chain-exceeds-max-steps",
                "cases",
                format!(
                    "Connected $step chain \"{first_id}\"..=\"{last_id}\" has {group_len} steps, exceeding --max-steps {max_steps}."
                ),
                Some(format!(
                    "Increase --max-steps to at least {group_len} or break the $step chain into smaller independent chains."
                )),
            ));
        }
        if !current.is_empty() && current.len() + group_len > max_steps {
            chunks.push(current);
            current = Vec::new();
        }
        for slot in &mut step_slots[start..=end] {
            if let Some(item) = slot.take() {
                current.push(item);
            }
        }
    }
    if !current.is_empty() {
        chunks.push(current);
    }
    Ok(chunks)
}

pub fn export_formal_vectors(
    input_doc: &Value,
    opts: &VectorExportOptions<'_>,
) -> Result<VectorExportResult, VectorExportRefusal> {
    if !input_doc.is_object() {
        return Err(VectorExportRefusal::new(
            "invalid-document",
            "root",
            "Formal vector input must be a JSON object.",
            None,
        ));
    }

    let converted_owned;
    let spec_val: &Value = if is_itf_trace_doc(input_doc) {
        let itf_criterion = match opts.default_criterion {
            Some(c) => {
                let trimmed = c.trim();
                if trimmed.is_empty() {
                    return Err(VectorExportRefusal::new(
                        "invalid-criterion",
                        "default_criterion",
                        "defaultCriterion (--criterion) must be a nonblank criterion ID or positive integer.",
                        None,
                    ));
                }
                trimmed
            }
            None => "1",
        };
        converted_owned = convert_itf_trace(
            input_doc,
            &ItfConvertOptions {
                story_path: opts.story_path,
                entry_path: opts.entry_path,
                default_op: opts.default_op,
                default_criterion: Some(itf_criterion),
                initial_world: None,
                simulation: None,
            },
        )?;
        &converted_owned
    } else {
        input_doc
    };

    let spec = spec_val.as_object().expect("checked object");
    for key in spec.keys() {
        if !ALLOWED_SPEC_KEYS.contains(&key.as_str()) {
            return Err(VectorExportRefusal::new(
                "invalid-document",
                key.clone(),
                format!("Unknown top-level key \"{key}\" in formal vector spec."),
                None,
            ));
        }
    }
    if let Some(sv) = spec.get("schema_version") {
        if sv.as_str() != Some(FORMAL_VECTORS_SCHEMA) {
            let display = match sv {
                Value::String(s) => s.clone(),
                other => other.to_string(),
            };
            return Err(VectorExportRefusal::new(
                "invalid-schema",
                "schema_version",
                format!(
                    "Unsupported schema_version \"{display}\"; expected \"{FORMAL_VECTORS_SCHEMA}\"."
                ),
                None,
            ));
        }
    }

    if let Some(ep) = opts.entry_path {
        if ep.trim().is_empty() {
            return Err(VectorExportRefusal::new(
                "invalid-document",
                "entry_path",
                "entryPath (--entry) must be a nonblank string when provided.",
                None,
            ));
        }
    }
    if let Some(sp) = opts.story_path {
        if sp.trim().is_empty() {
            return Err(VectorExportRefusal::new(
                "invalid-document",
                "story_path",
                "storyPath (--story) must be a nonblank string when provided.",
                None,
            ));
        }
    }
    if let Some(op) = opts.default_op {
        if op.trim().is_empty() {
            return Err(VectorExportRefusal::new(
                "invalid-document",
                "default_op",
                "defaultOp (--op) must be a nonblank string when provided.",
                None,
            ));
        }
    }
    if let Some(v) = spec.get("entry_path") {
        if !v.as_str().is_some_and(|s| !s.trim().is_empty()) {
            return Err(VectorExportRefusal::new(
                "invalid-document",
                "entry_path",
                "\"entry_path\" must be a nonblank string when provided.",
                None,
            ));
        }
    }
    if let Some(v) = spec.get("story_path") {
        if !v.as_str().is_some_and(|s| !s.trim().is_empty()) {
            return Err(VectorExportRefusal::new(
                "invalid-document",
                "story_path",
                "\"story_path\" must be a nonblank string when provided.",
                None,
            ));
        }
    }
    if let Some(v) = spec.get("default_op") {
        if !v.as_str().is_some_and(|s| !s.trim().is_empty()) {
            return Err(VectorExportRefusal::new(
                "invalid-document",
                "default_op",
                "\"default_op\" must be a nonblank string when provided.",
                None,
            ));
        }
    }

    let entry_option = opts.entry_path.map(str::trim);
    let spec_entry = spec
        .get("entry_path")
        .and_then(Value::as_str)
        .map(str::trim);
    let output_entry = entry_option.or(spec_entry);
    let eff_story_path = opts
        .story_path
        .map(str::trim)
        .or_else(|| {
            spec.get("story_path")
                .and_then(Value::as_str)
                .map(str::trim)
        })
        .filter(|s| !s.is_empty());
    let eff_default_op = opts
        .default_op
        .map(str::trim)
        .or_else(|| {
            spec.get("default_op")
                .and_then(Value::as_str)
                .map(str::trim)
        })
        .filter(|s| !s.is_empty());

    let override_criterion = match opts.default_criterion {
        Some(c) => {
            let trimmed = c.trim();
            if trimmed.is_empty() {
                return Err(VectorExportRefusal::new(
                    "invalid-criterion",
                    "default_criterion",
                    "defaultCriterion (--criterion) must be a nonblank criterion ID or positive integer.",
                    None,
                ));
            }
            Some(trimmed.to_string())
        }
        None => None,
    };
    let spec_criterion = match spec.get("default_criterion") {
        Some(Value::Null) | None => None,
        Some(raw) => {
            let Some(norm) = normalize_criterion_value(Some(raw), None) else {
                return Err(VectorExportRefusal::new(
                    "invalid-criterion",
                    "default_criterion",
                    "spec.default_criterion must be a nonblank criterion ID or positive integer.",
                    None,
                ));
            };
            Some(norm)
        }
    };
    let eff_default_criterion = override_criterion
        .or(spec_criterion)
        .unwrap_or_else(|| "1".to_string());

    if !(1..=1000).contains(&opts.max_steps) {
        return Err(VectorExportRefusal::new(
            "invalid-max-steps",
            "maxSteps",
            format!(
                "maxSteps ({}) must be an integer between 1 and 1000.",
                opts.max_steps
            ),
            None,
        ));
    }

    let Some(cases) = spec
        .get("cases")
        .and_then(Value::as_array)
        .filter(|arr| !arr.is_empty())
    else {
        return Err(VectorExportRefusal::new(
            "missing-cases",
            "cases",
            "Formal vector spec requires a non-empty \"cases\" array.",
            None,
        ));
    };

    if spec.get("initial_world").is_some_and(|v| !v.is_object()) {
        return Err(VectorExportRefusal::new(
            "invalid-document",
            "initial_world",
            "\"initial_world\" must be a JSON object when provided.",
            None,
        ));
    }
    if spec.get("simulation").is_some_and(|v| !v.is_object()) {
        return Err(VectorExportRefusal::new(
            "invalid-document",
            "simulation",
            "\"simulation\" must be a JSON object when provided.",
            None,
        ));
    }
    if spec.get("seeds").is_some_and(|v| !v.is_object()) {
        return Err(VectorExportRefusal::new(
            "invalid-document",
            "seeds",
            "\"seeds\" must be a JSON object when provided.",
            None,
        ));
    }

    let selection =
        entry_option.filter(|_| cases.iter().any(|case| case.get("entry_path").is_some()));
    let inherited_entry = if selection.is_some() {
        spec_entry.or(entry_option)
    } else {
        output_entry
    };
    let mut seen_ids = HashSet::new();
    let mut built_steps = Vec::new();
    for (i, raw_case) in cases.iter().enumerate() {
        let step = build_step_from_case(
            raw_case,
            i,
            eff_default_op,
            output_entry,
            &eff_default_criterion,
            &mut seen_ids,
        )?;
        let effective_entry = raw_case
            .get("entry_path")
            .and_then(Value::as_str)
            .map(str::trim)
            .or(inherited_entry)
            .ok_or_else(|| {
                VectorExportRefusal::new(
                    "missing-entry-path",
                    format!("cases[{i}].entry_path"),
                    "Formal vector export requires a case or top-level \"entry_path\" (or --entry PATH).",
                    None,
                )
            })?;
        if selection.is_none_or(|entry| entry == effective_entry) {
            built_steps.push(step);
        }
    }
    if built_steps.is_empty() {
        return Err(VectorExportRefusal::new(
            "missing-cases",
            "cases",
            "No formal vector cases match --entry.",
            None,
        ));
    }
    if built_steps.len() > opts.max_steps && !opts.split {
        return Err(VectorExportRefusal::new(
            "max-steps-exceeded",
            "cases",
            format!(
                "Selected {} cases, exceeding --max-steps {}.",
                built_steps.len(),
                opts.max_steps
            ),
            Some(format!(
                "Pass --split to emit focused companion scenarios of <= {} steps each, or increase --max-steps.",
                opts.max_steps
            )),
        ));
    }

    let chunks = partition_into_chain_aware_chunks(built_steps, opts.max_steps)?;
    let chunk_count = chunks.len();
    let output_paths = format_companion_output_paths(opts.output_base_path, chunk_count);
    let mut files = Vec::with_capacity(chunk_count);
    let mut all_warnings = Vec::new();

    for (ci, chunk) in chunks.into_iter().enumerate() {
        let chunk_path = &output_paths[ci];
        let mut doc_map = Map::new();
        if let Some(sp) = eff_story_path {
            doc_map.insert("story_path".into(), Value::String(sp.to_string()));
        }
        if let Some(entry) = output_entry {
            doc_map.insert("entry_path".into(), Value::String(entry.to_string()));
        }
        if let Some(seeds) = spec
            .get("seeds")
            .and_then(Value::as_object)
            .filter(|m| !m.is_empty())
        {
            doc_map.insert("seeds".into(), Value::Object(seeds.clone()));
        }
        if let Some(iw) = spec
            .get("initial_world")
            .and_then(Value::as_object)
            .filter(|m| !m.is_empty())
        {
            doc_map.insert("initial_world".into(), Value::Object(iw.clone()));
        }
        if let Some(sim) = spec
            .get("simulation")
            .and_then(Value::as_object)
            .filter(|m| !m.is_empty())
        {
            doc_map.insert("simulation".into(), Value::Object(sim.clone()));
        }
        let step_values: Vec<Value> = chunk.iter().map(|b| b.step.clone()).collect();
        // Only an explicit chain declaration asks for $step edges. A shared
        // initial_world or world checks alone do not: independent cases are valid.
        let is_stateful = spec.get("kind").and_then(Value::as_str) == Some("stateful")
            || spec.get("stateful").and_then(Value::as_bool) == Some(true);
        let has_step_edges = step_values
            .iter()
            .any(|s| !step_referenced_ids(s).is_empty());
        if is_stateful && step_values.len() > 1 && !has_step_edges {
            all_warnings.push(format!(
                "{chunk_path}: Stateful multi-step vector export has 0 $step dependency edges; add {{\"$step\": \"<prev-id>#/<field>\"}} in step inputs where later steps depend on earlier step outputs or world mutations."
            ));
        }
        doc_map.insert("steps".into(), Value::Array(step_values));
        let doc = Value::Object(doc_map);

        let compiled = compile_scenario(&doc, chunk_path, eff_story_path, opts.story_source);
        if let Some(refusal) = compiled.refusal() {
            return Err(VectorExportRefusal::new(
                refusal.code(),
                refusal.section(),
                refusal.message(),
                Some(refusal.hint().to_string()),
            ));
        }
        let compiled_steps = compiled.doc()["steps"].as_array().expect("compiled steps");
        let step_ids: HashSet<_> = compiled_steps
            .iter()
            .filter_map(|step| step["step_id"].as_str())
            .collect();
        for (i, step) in compiled_steps.iter().enumerate() {
            if let Some(id) = step_referenced_ids(step)
                .into_iter()
                .filter(|id| !step_ids.contains(id.as_str()))
                .min()
            {
                return Err(VectorExportRefusal::new(
                    "invalid-step-ref",
                    format!("steps[{i}].input"),
                    format!("Referenced step \"{id}\" is missing from the exported companion."),
                    None,
                ));
            }
        }
        if let Some(patch_warn) = compiled
            .warnings()
            .iter()
            .find(|w| w.code() == "patch-null-deletes-key")
        {
            return Err(VectorExportRefusal::new(
                "patch-null-deletes-key",
                patch_warn.section(),
                patch_warn.message(),
                Some(
                    "Use \"set\": { \"<pointer>\": null } instead of setting null in \"patch\"."
                        .to_string(),
                ),
            ));
        }

        let text = format!("{}\n", stringify_exact_json_pretty(&doc));
        let check_count = chunk.iter().map(|b| b.check_count).sum();
        files.push(ExportedScenarioFile {
            path: chunk_path.clone(),
            doc,
            text,
            step_count: chunk.len(),
            check_count,
        });
    }

    Ok(VectorExportResult {
        schema_version: FORMAL_EXPORT_RESULT_SCHEMA,
        files,
        warnings: all_warnings,
    })
}

fn absolute_output_suffix<'a>(path: &'a str, root: &Path) -> Option<&'a str> {
    let root = root.to_str()?;
    #[cfg(windows)]
    let root = {
        // Canonical Windows paths can have a verbatim drive or UNC prefix.
        let root = root.replace('\\', "/");
        if let Some(unc) = root.strip_prefix("//?/UNC/") {
            format!("//{unc}")
        } else {
            root.strip_prefix("//?/").unwrap_or(&root).to_string()
        }
    };
    path.strip_prefix(root.trim_end_matches('/'))?
        .strip_prefix('/')
}

fn validate_safe_output_path(
    real_root: &Path,
    raw_out_path: &str,
) -> Result<(String, PathBuf), String> {
    let path = raw_out_path.trim();
    if path.contains('\0') || path.contains('\\') || path.split('/').any(|part| part == "..") {
        return Err(format!("Unsafe --out path \"{raw_out_path}\"."));
    }

    let absolute = Path::new(path).is_absolute();
    let temp_root;
    let repo_relative;
    let (root, rel, label) = if !absolute {
        (real_root, path, path)
    } else if let Some(rel) = absolute_output_suffix(path, real_root) {
        (real_root, rel, rel)
    } else {
        let temp_dir = std::env::temp_dir();
        temp_root = fs::canonicalize(&temp_dir)
            .map_err(|err| format!("Cannot resolve the temporary directory: {err}."))?;
        let rel = absolute_output_suffix(path, &temp_root)
            .or_else(|| absolute_output_suffix(path, &temp_dir))
            .ok_or_else(|| {
                format!(
                    "--out path \"{raw_out_path}\" must stay inside the repository root ({}) or temporary directory ({}).",
                    real_root.display(),
                    temp_root.display()
                )
            })?;
        if temp_root != real_root && temp_root.starts_with(real_root) {
            let prefix = rel_posix(real_root, &temp_root)
                .ok_or_else(|| format!("Unsafe --out path \"{raw_out_path}\"."))?;
            repo_relative = format!("{prefix}/{rel}");
            (real_root, repo_relative.as_str(), path)
        } else {
            (temp_root.as_path(), rel, path)
        }
    };

    if !is_canonical_repo_path(rel) || (cfg!(windows) && rel.contains(':')) {
        return Err(format!("Unsafe --out path \"{raw_out_path}\"."));
    }

    let parts: Vec<&str> = rel.split('/').collect();
    let mut cur = root.to_path_buf();
    for (i, part) in parts.iter().enumerate() {
        cur.push(part);
        let is_last = i + 1 == parts.len();
        match fs::symlink_metadata(&cur) {
            Ok(st) => {
                if st.file_type().is_symlink() {
                    return Err(format!("Refusing to write through symlink path \"{rel}\"."));
                }
                if !is_last && !st.file_type().is_dir() {
                    return Err(format!(
                        "Cannot create output path \"{rel}\": ancestor \"{}\" is not a directory.",
                        parts[..=i].join("/")
                    ));
                }
                if is_last && !st.file_type().is_file() {
                    return Err(format!("Refusing to overwrite non-regular file \"{rel}\"."));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => break,
            Err(e) => return Err(format!("Cannot inspect output path \"{rel}\": {e}.")),
        }
    }

    Ok((label.to_string(), root.join(rel)))
}

fn resolve_repo_root(cwd: &Path) -> Result<PathBuf, String> {
    if let Some(root) = git_root(cwd) {
        return fs::canonicalize(&root).map_err(|e| e.to_string());
    }
    fs::canonicalize(cwd).map_err(|e| e.to_string())
}

pub fn run_vector_export(req: &VectorExportRequest<'_>) -> i32 {
    let stdin_is_tty = io::stdin().is_terminal();
    let mut stdin_buf = String::new();
    let stdin_opt = if req.input_path == Some("-") || (req.input_path.is_none() && !stdin_is_tty) {
        let _ = io::stdin().read_to_string(&mut stdin_buf);
        Some(stdin_buf.as_str())
    } else {
        None
    };
    let mut out_buf = Vec::new();
    let mut err_buf = Vec::new();
    let code = run_vector_export_with_io(req, stdin_opt, &mut out_buf, &mut err_buf);
    if !out_buf.is_empty() {
        let _ = pdd_infra::subprocess::write_stdout_epipe_safe(&String::from_utf8_lossy(&out_buf));
    }
    if !err_buf.is_empty() {
        pdd_infra::subprocess::write_stderr_safe(&String::from_utf8_lossy(&err_buf));
    }
    code
}

pub fn run_vector_export_with_io(
    req: &VectorExportRequest<'_>,
    stdin_text: Option<&str>,
    stdout: &mut dyn Write,
    stderr: &mut dyn Write,
) -> i32 {
    if req.write && !req.out_path.is_some_and(|p| !p.trim().is_empty()) {
        let _ = writeln!(
            stderr,
            "pdd vector export --write requires --out PATH (for example --out tests/<story>.formal.json)."
        );
        return 2;
    }

    let real_root = match resolve_repo_root(req.cwd) {
        Ok(r) => r,
        Err(err) => {
            let _ = writeln!(
                stderr,
                "pdd vector export could not resolve working directory: {err}"
            );
            return 2;
        }
    };

    let raw_text = if req.input_path == Some("-")
        || (req.input_path.is_none() && stdin_text.is_some())
    {
        stdin_text.unwrap_or("").to_string()
    } else if let Some(inp) = req.input_path.map(str::trim).filter(|s| !s.is_empty()) {
        let resolved_input = if Path::new(inp).is_absolute() {
            PathBuf::from(inp)
        } else {
            req.cwd.join(inp)
        };
        match fs::symlink_metadata(&resolved_input) {
            Ok(st) if !st.file_type().is_file() && !st.file_type().is_symlink() => {
                let _ = writeln!(stderr, "Input path \"{inp}\" is not a regular file.");
                return 2;
            }
            Ok(_) => {}
            Err(err) => {
                let _ = writeln!(stderr, "Could not read input \"{inp}\": {err}");
                return 2;
            }
        }
        match fs::read_to_string(&resolved_input) {
            Ok(s) => s,
            Err(err) => {
                let _ = writeln!(stderr, "Could not read input \"{inp}\": {err}");
                return 2;
            }
        }
    } else {
        let _ = writeln!(
            stderr,
            "Provide an input JSON path or pipe JSON on stdin (for example `pdd vector export cases.json --out tests/story.formal.json` or `pdd vector export --out tests/story.formal.json < cases.json`)."
        );
        return 2;
    };

    let parsed: Value = match serde_json::from_str(&raw_text) {
        Ok(v) => v,
        Err(err) => {
            let refusal = VectorExportRefusal::new(
                "invalid-json",
                "root",
                format!("Invalid input JSON: {err}"),
                Some(
                    "Provide valid JSON (pdd.formal-vectors.v1 or Quint ITF trace) and rerun `pdd vector export`."
                        .to_string(),
                ),
            );
            if req.json {
                let payload = json!({
                    "schema_version": FORMAL_EXPORT_RESULT_SCHEMA,
                    "ok": false,
                    "written": false,
                    "refusal": refusal,
                });
                let _ = writeln!(stdout, "{}", stringify_exact_json_pretty(&payload));
            } else {
                let _ = writeln!(stderr, "{}", refusal.message());
            }
            return 1;
        }
    };

    let output_base_path = if let Some(out_p) = req.out_path {
        let clean_out = out_p.trim();
        if req.write {
            match validate_safe_output_path(&real_root, clean_out) {
                Ok((label, _)) => label,
                Err(err) => {
                    let _ = writeln!(stderr, "{err}");
                    return 2;
                }
            }
        } else {
            clean_out.to_string()
        }
    } else {
        "tests/formal-export.json".to_string()
    };

    let candidate_story = req
        .story_path
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.strip_prefix("./").unwrap_or(s))
        .or_else(|| {
            parsed
                .get("story_path")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(|s| s.strip_prefix("./").unwrap_or(s))
        });
    let story_source = candidate_story
        .filter(|s| is_canonical_repo_path(s))
        .and_then(|s| read_safe_utf8(&real_root, s, DEFAULT_MAX_FILE_BYTES));

    let exported = match export_formal_vectors(
        &parsed,
        &VectorExportOptions {
            story_path: req.story_path,
            entry_path: req.entry_path,
            default_op: req.op,
            default_criterion: req.criterion,
            max_steps: req.max_steps,
            split: req.split,
            output_base_path: &output_base_path,
            story_source: story_source.as_deref(),
        },
    ) {
        Ok(res) => res,
        Err(refusal) => {
            if req.json {
                let payload = json!({
                    "schema_version": FORMAL_EXPORT_RESULT_SCHEMA,
                    "ok": false,
                    "written": false,
                    "refusal": refusal,
                });
                let _ = writeln!(stdout, "{}", stringify_exact_json_pretty(&payload));
            } else {
                let _ = writeln!(
                    stderr,
                    "Error [{}] ({}): {}",
                    refusal.code(),
                    refusal.section(),
                    refusal.message()
                );
                if !refusal.hint().is_empty() {
                    let _ = writeln!(stderr, "  Fix: {}", refusal.hint());
                }
            }
            return 1;
        }
    };

    if req.write {
        let mut validated_targets = Vec::with_capacity(exported.files().len());
        for file in exported.files() {
            match validate_safe_output_path(&real_root, file.path()) {
                Ok((_, abs)) => validated_targets.push((file, abs)),
                Err(err) => {
                    let _ = writeln!(stderr, "{err}");
                    return 2;
                }
            }
        }
        for (file, abs) in validated_targets {
            if let Some(parent) = abs.parent() {
                if let Err(err) = fs::create_dir_all(parent) {
                    let _ = writeln!(stderr, "Could not write output file: {err}");
                    return 2;
                }
            }
            if let Err(err) = fs::write(&abs, file.text()) {
                let _ = writeln!(stderr, "Could not write output file: {err}");
                return 2;
            }
        }
    }

    if req.json {
        let file_rows: Vec<Value> = exported
            .files()
            .iter()
            .map(|f| {
                json!({
                    "path": f.path(),
                    "step_count": f.step_count(),
                    "check_count": f.check_count(),
                    "doc": f.doc(),
                })
            })
            .collect();
        let payload = json!({
            "schema_version": FORMAL_EXPORT_RESULT_SCHEMA,
            "ok": true,
            "written": req.write,
            "files": file_rows,
            "warnings": exported.warnings(),
        });
        let _ = writeln!(stdout, "{}", stringify_exact_json_pretty(&payload));
        return 0;
    }

    for w in exported.warnings() {
        let _ = writeln!(stderr, "Warning: {w}");
    }
    if req.write {
        for f in exported.files() {
            let _ = writeln!(
                stdout,
                "Wrote {} ({} steps, {} checks).",
                f.path(),
                f.step_count(),
                f.check_count()
            );
        }
    } else if exported.files().len() == 1 {
        let _ = write!(stdout, "{}", exported.files()[0].text());
    } else {
        for f in exported.files() {
            let _ = write!(
                stdout,
                "--- {} ({} steps, {} checks) ---\n{}",
                f.path(),
                f.step_count(),
                f.check_count(),
                f.text()
            );
        }
    }
    0
}
