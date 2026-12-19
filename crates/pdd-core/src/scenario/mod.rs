// Prompt: prompts/cli/scenario-compile.prompt.md

pub mod checks;
pub mod criteria;
pub mod exact_json;
mod html_selector;
pub use html_selector::validate_html_selector;
mod macros;
pub mod simulation;
pub(crate) mod story_criteria;

use checks::{
    apply_pointer_set_in_place, expand_tuple_checks, is_numeric_or_labeled_id,
    is_numeric_or_labeled_id_exact, is_op_alias, merge_patch_in_place, normalize_op,
    parse_criterion_spec, positional_index, validate_integer_relation_exact, PatchNullWarning,
    ScenarioRefusal,
};
pub use checks::{validate_integer_relation_value, validate_scenario_integer_relations};
use exact_json::{
    from_serde_value, parse_scenario_exact_json as parse_exact_json,
    stringify_scenario_exact_json as stringify_exact_json, to_serde_value, ExactJson, ExactObj,
};
use macros::MacroCtx;
use pdd_infra::glob_regex::sha256_hex;
use serde_json::Value;
pub use simulation::{
    is_valid_rfc6901_pointer, normalize_port_write_binding, validate_scenario_simulation,
    validate_scenario_simulation_with_files, STATE_FIELDS,
};
use simulation::{
    normalize_simulation_map_exact, normalize_simulation_overrides_exact,
    simulation_needs_normalization_exact, simulation_needs_normalization_val,
};
use std::collections::{HashMap, HashSet};
pub use story_criteria::{
    criterion_name, extract_story_criteria, has_acceptance_heading, legacy_criteria,
    normalize_line_endings, numbered_story_criteria,
};

pub const V1_SCENARIO_SCHEMA: &str = "prompt-runtime.program-scenario.v1";
pub const SHORT_SCENARIO_SCHEMA: &str = "pdd.scenario.short.v1";

const ALLOWED_TOP_KEYS: &[&str] = &[
    "schema_version",
    "story_path",
    "criteria",
    "initial_world",
    "steps",
    "entry_paths",
    "simulation",
    "$simulation",
    "check_exemptions",
    "context",
    "context_byte_budget",
    "criteria_scope",
    "prompt_mappings",
    "seeds",
    "entry_path",
];

const ALLOWED_STEP_KEYS: &[&str] = &[
    "step_id",
    "entry_path",
    "operation",
    "input",
    "checks",
    "expected_error",
    "simulation_overrides",
    "model",
    "target",
    "id",
    "op",
    "error",
    "from",
    "patch",
    "set",
];

#[derive(Debug, Clone)]
pub(crate) struct ExactCompileOutput {
    pub doc: ExactJson,
    pub changed: bool,
    pub prompt_only_steps: Vec<String>,
    pub refusal: Option<ScenarioRefusal>,
    pub warnings: Vec<PatchNullWarning>,
}

#[derive(Debug, Clone)]
pub struct CompileResult {
    doc: Value,
    changed: bool,
    prompt_only_steps: Vec<String>,
    refusal: Option<ScenarioRefusal>,
    warnings: Vec<PatchNullWarning>,
}

impl CompileResult {
    pub fn doc(&self) -> &Value {
        &self.doc
    }

    pub fn changed(&self) -> bool {
        self.changed
    }

    pub fn prompt_only_steps(&self) -> &[String] {
        &self.prompt_only_steps
    }

    pub fn refusal(&self) -> Option<&ScenarioRefusal> {
        self.refusal.as_ref()
    }

    pub fn warnings(&self) -> &[PatchNullWarning] {
        &self.warnings
    }
}

#[derive(Debug, Clone)]
pub struct CompileTextResult {
    text: String,
    doc: Value,
    changed: bool,
    prompt_only_steps: Vec<String>,
    refusal: Option<ScenarioRefusal>,
    warnings: Vec<PatchNullWarning>,
}

impl CompileTextResult {
    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn doc(&self) -> &Value {
        &self.doc
    }

    pub fn changed(&self) -> bool {
        self.changed
    }

    pub fn prompt_only_steps(&self) -> &[String] {
        &self.prompt_only_steps
    }

    pub fn refusal(&self) -> Option<&ScenarioRefusal> {
        self.refusal.as_ref()
    }

    pub fn warnings(&self) -> &[PatchNullWarning] {
        &self.warnings
    }
}

pub fn criterion_content_id(text: &str, story_path: &str) -> String {
    let payload = format!("{story_path}\0{text}");
    let hex = sha256_hex(payload.as_bytes());
    format!("ac-sha256-{}", &hex[..48])
}

fn has_value_macro_val(value: &Value, seed_names: &HashSet<&str>) -> bool {
    match value {
        Value::Array(arr) => arr.iter().any(|item| has_value_macro_val(item, seed_names)),
        Value::Object(obj) => {
            if obj.contains_key("$use")
                || obj.contains_key("$from")
                || obj.contains_key("$json")
                || obj.contains_key("$step")
                || obj
                    .get("$seed")
                    .and_then(Value::as_str)
                    .is_some_and(|s| seed_names.contains(s))
                || obj.get("$ref").and_then(Value::as_str).is_some_and(|s| {
                    seed_names.contains(s) || s.starts_with("$seed.") || s.starts_with("step:")
                })
            {
                return true;
            }
            obj.values().any(|v| has_value_macro_val(v, seed_names))
        }
        _ => false,
    }
}

fn has_value_macro_exact(value: &ExactJson, seed_names: &HashSet<&str>) -> bool {
    match value {
        ExactJson::Array(arr) => arr
            .iter()
            .any(|item| has_value_macro_exact(item, seed_names)),
        ExactJson::Object(obj) => {
            if obj.contains_key("$use")
                || obj.contains_key("$from")
                || obj.contains_key("$json")
                || obj.contains_key("$step")
                || obj
                    .get("$seed")
                    .and_then(ExactJson::as_str)
                    .is_some_and(|s| seed_names.contains(s))
                || obj
                    .get("$ref")
                    .and_then(ExactJson::as_str)
                    .is_some_and(|s| {
                        seed_names.contains(s) || s.starts_with("$seed.") || s.starts_with("step:")
                    })
            {
                return true;
            }
            obj.values().any(|v| has_value_macro_exact(v, seed_names))
        }
        _ => false,
    }
}

fn is_ac_label_id(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("AC") else {
        return false;
    };
    let bytes = rest.as_bytes();
    !bytes.is_empty()
        && (b'1'..=b'9').contains(&bytes[0])
        && bytes[1..].iter().all(u8::is_ascii_digit)
}

pub(crate) fn is_id_only_v1_criterion(item: &Value) -> bool {
    if let Some(s) = item.as_str() {
        return is_ac_label_id(s);
    }
    if let Some(obj) = item.as_object() {
        return obj.len() == 1
            && obj
                .get("id")
                .and_then(Value::as_str)
                .is_some_and(is_ac_label_id);
    }
    false
}

pub(crate) fn is_id_only_v1_criterion_exact(item: &ExactJson) -> bool {
    if let Some(s) = item.as_str() {
        return is_ac_label_id(s);
    }
    if let Some(obj) = item.as_object() {
        return obj.len() == 1
            && obj
                .get("id")
                .and_then(ExactJson::as_str)
                .is_some_and(is_ac_label_id);
    }
    false
}

pub fn is_short_scenario_doc(doc: &Value) -> bool {
    is_short_scenario_doc_with_hint(doc, true)
}

fn is_short_scenario_doc_with_hint(doc: &Value, may_have_dollar: bool) -> bool {
    let Some(obj) = doc.as_object() else {
        return false;
    };
    if obj.get("schema_version").and_then(Value::as_str) == Some(SHORT_SCENARIO_SCHEMA) {
        return true;
    }
    if obj.contains_key("seeds") || obj.contains_key("entry_path") {
        return true;
    }
    let is_v1 = obj.get("schema_version").and_then(Value::as_str) == Some(V1_SCENARIO_SCHEMA);
    let seed_names: HashSet<&str> = obj
        .get("seeds")
        .and_then(Value::as_object)
        .map(|s| s.keys().map(String::as_str).collect())
        .unwrap_or_default();

    if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
        if !obj.contains_key("schema_version") || (!is_v1 && !obj.contains_key("initial_world")) {
            return true;
        }
        for step in steps {
            let Some(st) = step.as_object() else {
                continue;
            };
            if st.contains_key("id")
                || st.contains_key("op")
                || st.contains_key("error")
                || st.contains_key("from")
                || st.contains_key("patch")
                || st.contains_key("set")
                || st.contains_key("target")
                || st.get("checks").is_some_and(Value::is_object)
                || (!is_v1
                    && (!st.contains_key("step_id")
                        || !st.contains_key("entry_path")
                        || !st.contains_key("operation")
                        || !st.contains_key("input")))
            {
                return true;
            }
            if let Some(checks) = st.get("checks").and_then(Value::as_array) {
                for chk in checks {
                    if chk.is_array() {
                        return true;
                    }
                    if let Some(c_obj) = chk.as_object() {
                        if !is_v1 && !c_obj.contains_key("criterion_id") {
                            return true;
                        }
                        if c_obj
                            .get("criterion_id")
                            .is_some_and(is_numeric_or_labeled_id)
                        {
                            return true;
                        }
                        if let Some(op) = c_obj.get("op").and_then(Value::as_str) {
                            if is_op_alias(op)
                                || ((op == "at_least" || op == "at_most")
                                    && !c_obj.contains_key("measure"))
                            {
                                return true;
                            }
                        }
                    }
                }
            }
            if let Some(overrides) = st.get("simulation_overrides").and_then(Value::as_array) {
                for ov in overrides {
                    if ov
                        .as_object()
                        .and_then(|o| o.get("criterion_id"))
                        .is_some_and(is_numeric_or_labeled_id)
                    {
                        return true;
                    }
                }
            }
        }
    }

    if let Some(criteria) = obj.get("criteria").and_then(Value::as_array) {
        for item in criteria {
            if is_numeric_or_labeled_id(item) {
                return true;
            }
            if item
                .as_object()
                .and_then(|o| o.get("id"))
                .is_some_and(is_numeric_or_labeled_id)
            {
                return true;
            }
        }
    }
    if obj
        .get("criteria_scope")
        .and_then(Value::as_array)
        .is_some_and(|arr| arr.iter().any(is_numeric_or_labeled_id))
    {
        return true;
    }
    if obj
        .get("check_exemptions")
        .and_then(Value::as_array)
        .is_some_and(|arr| {
            arr.iter().any(|ex| {
                ex.as_object()
                    .and_then(|o| o.get("criterion_id"))
                    .is_some_and(is_numeric_or_labeled_id)
            })
        })
    {
        return true;
    }

    if !may_have_dollar {
        return false;
    }

    ["initial_world", "steps", "simulation", "check_exemptions"]
        .iter()
        .any(|k| {
            obj.get(*k)
                .is_some_and(|v| has_value_macro_val(v, &seed_names))
        })
}

pub(crate) fn is_short_scenario_doc_exact(doc: &ExactJson, may_have_dollar: bool) -> bool {
    let Some(obj) = doc.as_object() else {
        return false;
    };
    if obj.get("schema_version").and_then(ExactJson::as_str) == Some(SHORT_SCENARIO_SCHEMA) {
        return true;
    }
    if obj.contains_key("seeds") || obj.contains_key("entry_path") {
        return true;
    }
    let is_v1 = obj.get("schema_version").and_then(ExactJson::as_str) == Some(V1_SCENARIO_SCHEMA);
    let seed_names: HashSet<&str> = obj
        .get("seeds")
        .and_then(ExactJson::as_object)
        .map(|s| s.keys().map(String::as_str).collect())
        .unwrap_or_default();

    if let Some(steps) = obj.get("steps").and_then(ExactJson::as_array) {
        if !obj.contains_key("schema_version") || (!is_v1 && !obj.contains_key("initial_world")) {
            return true;
        }
        for step in steps {
            let Some(st) = step.as_object() else {
                continue;
            };
            if st.contains_key("id")
                || st.contains_key("op")
                || st.contains_key("error")
                || st.contains_key("from")
                || st.contains_key("patch")
                || st.contains_key("set")
                || st.contains_key("target")
                || st.get("checks").is_some_and(ExactJson::is_object)
                || (!is_v1
                    && (!st.contains_key("step_id")
                        || !st.contains_key("entry_path")
                        || !st.contains_key("operation")
                        || !st.contains_key("input")))
            {
                return true;
            }
            if let Some(checks) = st.get("checks").and_then(ExactJson::as_array) {
                for chk in checks {
                    if chk.is_array() {
                        return true;
                    }
                    if let Some(c_obj) = chk.as_object() {
                        if !is_v1 && !c_obj.contains_key("criterion_id") {
                            return true;
                        }
                        if c_obj
                            .get("criterion_id")
                            .is_some_and(is_numeric_or_labeled_id_exact)
                        {
                            return true;
                        }
                        if let Some(op) = c_obj.get("op").and_then(ExactJson::as_str) {
                            if is_op_alias(op)
                                || ((op == "at_least" || op == "at_most")
                                    && !c_obj.contains_key("measure"))
                            {
                                return true;
                            }
                        }
                    }
                }
            }
            if let Some(overrides) = st.get("simulation_overrides").and_then(ExactJson::as_array) {
                for ov in overrides {
                    if ov
                        .as_object()
                        .and_then(|o| o.get("criterion_id"))
                        .is_some_and(is_numeric_or_labeled_id_exact)
                    {
                        return true;
                    }
                }
            }
        }
    }

    if let Some(criteria) = obj.get("criteria").and_then(ExactJson::as_array) {
        for item in criteria {
            if is_numeric_or_labeled_id_exact(item) {
                return true;
            }
            if item
                .as_object()
                .and_then(|o| o.get("id"))
                .is_some_and(is_numeric_or_labeled_id_exact)
            {
                return true;
            }
        }
    }
    if obj
        .get("criteria_scope")
        .and_then(ExactJson::as_array)
        .is_some_and(|arr| arr.iter().any(is_numeric_or_labeled_id_exact))
    {
        return true;
    }
    if obj
        .get("check_exemptions")
        .and_then(ExactJson::as_array)
        .is_some_and(|arr| {
            arr.iter().any(|ex| {
                ex.as_object()
                    .and_then(|o| o.get("criterion_id"))
                    .is_some_and(is_numeric_or_labeled_id_exact)
            })
        })
    {
        return true;
    }

    if !may_have_dollar {
        return false;
    }

    ["initial_world", "steps", "simulation", "check_exemptions"]
        .iter()
        .any(|k| {
            obj.get(k)
                .is_some_and(|v| has_value_macro_exact(v, &seed_names))
        })
}

pub fn needs_scenario_compile(doc: &Value) -> bool {
    needs_scenario_compile_with_raw_hint(doc, true)
}

pub(crate) fn needs_scenario_compile_with_raw_hint(doc: &Value, raw_has_dollar: bool) -> bool {
    let Some(obj) = doc.as_object() else {
        return false;
    };
    if is_short_scenario_doc_with_hint(doc, raw_has_dollar) {
        return true;
    }
    if obj.get("schema_version").and_then(Value::as_str) == Some(V1_SCENARIO_SCHEMA)
        && obj.get("steps").is_some_and(Value::is_array)
    {
        if !obj.contains_key("criteria") {
            return true;
        }
        if let Some(arr) = obj.get("criteria").and_then(Value::as_array) {
            if !arr.is_empty() && arr.iter().any(is_id_only_v1_criterion) {
                return true;
            }
        }
        if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
            if steps
                .iter()
                .any(|s| s.as_object().is_some_and(|st| !st.contains_key("checks")))
            {
                return true;
            }
        }
        if simulation_needs_normalization_val(doc) {
            return true;
        }
    }
    false
}

fn needs_scenario_compile_exact(doc: &ExactJson, raw_has_dollar: bool) -> bool {
    let Some(obj) = doc.as_object() else {
        return false;
    };
    if is_short_scenario_doc_exact(doc, raw_has_dollar) {
        return true;
    }
    if obj.get("schema_version").and_then(ExactJson::as_str) == Some(V1_SCENARIO_SCHEMA)
        && obj.get("steps").is_some_and(ExactJson::is_array)
    {
        if !obj.contains_key("criteria") {
            return true;
        }
        if let Some(arr) = obj.get("criteria").and_then(ExactJson::as_array) {
            if !arr.is_empty() && arr.iter().any(is_id_only_v1_criterion_exact) {
                return true;
            }
        }
        if let Some(steps) = obj.get("steps").and_then(ExactJson::as_array) {
            if steps
                .iter()
                .any(|s| s.as_object().is_some_and(|st| !st.contains_key("checks")))
            {
                return true;
            }
        }
        if simulation_needs_normalization_exact(doc) {
            return true;
        }
    }
    false
}

pub(crate) fn bind_omitted_v1_criteria_exact(
    doc: &ExactJson,
    story_source: Option<&str>,
) -> (ExactJson, bool) {
    let Some(obj) = doc.as_object() else {
        return (doc.clone(), false);
    };
    let Some(effective_story_path) = obj
        .get("story_path")
        .and_then(ExactJson::as_str)
        .filter(|s| !s.trim().is_empty())
    else {
        return (doc.clone(), false);
    };
    let numbered = numbered_story_criteria(story_source, true);
    if numbered.is_empty() {
        return (doc.clone(), false);
    }

    let had_criteria = obj.contains_key("criteria");
    let mut id_map: HashMap<String, String> = HashMap::new();
    let mut next_criteria: Vec<ExactJson> = Vec::new();
    let mut next_ids: Vec<String> = Vec::new();

    if !had_criteria {
        for (idx, text) in numbered.iter().enumerate() {
            let bound_id = criterion_content_id(text, effective_story_path);
            id_map.insert(format!("AC{}", idx + 1), bound_id.clone());
            id_map.insert(format!("ac-{}", idx + 1), bound_id.clone());
            id_map.insert(format!("ac{}", idx + 1), bound_id.clone());
            id_map.insert((idx + 1).to_string(), bound_id.clone());
            next_ids.push(bound_id.clone());
            let mut c_obj = ExactObj::new();
            c_obj.insert("id".into(), ExactJson::Str(bound_id));
            c_obj.insert("text".into(), ExactJson::Str(text.clone()));
            next_criteria.push(ExactJson::Object(c_obj));
        }
    } else if let Some(arr) = obj.get("criteria").and_then(ExactJson::as_array) {
        if arr.is_empty() || !arr.iter().any(is_id_only_v1_criterion_exact) {
            return (doc.clone(), false);
        }
        let mut seen_ids = HashSet::new();
        let mut seen_positions = HashSet::new();
        for item in arr {
            if let Some(c_obj) = item.as_object() {
                if c_obj.len() == 2
                    && c_obj
                        .get("id")
                        .and_then(ExactJson::as_str)
                        .is_some_and(|s| !s.is_empty())
                    && c_obj.get("text").is_some_and(ExactJson::is_string)
                {
                    let id_str = c_obj
                        .get("id")
                        .and_then(ExactJson::as_str)
                        .expect("checked");
                    let pos = positional_index(c_obj.get("id").expect("checked"));
                    if seen_ids.contains(id_str) || (pos > 0 && seen_positions.contains(&pos)) {
                        return (doc.clone(), false);
                    }
                    seen_ids.insert(id_str.to_string());
                    if pos > 0 {
                        seen_positions.insert(pos);
                    }
                    next_ids.push(id_str.to_string());
                    next_criteria.push(item.clone());
                    continue;
                }
            }
            let raw_id = item.as_str().or_else(|| {
                item.as_object()
                    .and_then(|o| o.get("id"))
                    .and_then(ExactJson::as_str)
            });
            let Some(rid) = raw_id else {
                return (doc.clone(), false);
            };
            let pos = positional_index(&ExactJson::Str(rid.to_string()));
            if seen_ids.contains(rid)
                || pos == 0
                || pos > numbered.len()
                || seen_positions.contains(&pos)
            {
                return (doc.clone(), false);
            }
            seen_ids.insert(rid.to_string());
            seen_positions.insert(pos);
            let text = &numbered[pos - 1];
            let bound_id = criterion_content_id(text, effective_story_path);
            id_map.insert(rid.to_string(), bound_id.clone());
            next_ids.push(bound_id.clone());
            let mut c_obj = ExactObj::new();
            c_obj.insert("id".into(), ExactJson::Str(bound_id));
            c_obj.insert("text".into(), ExactJson::Str(text.clone()));
            next_criteria.push(ExactJson::Object(c_obj));
        }
    } else {
        return (doc.clone(), false);
    }

    let single_criterion_id = if !had_criteria && next_ids.len() == 1 {
        Some(next_ids[0].clone())
    } else {
        None
    };
    let map_ref = |raw: &ExactJson| -> ExactJson {
        if let Some(s) = raw.as_str() {
            if let Some(mapped) = id_map.get(s) {
                return ExactJson::Str(mapped.clone());
            }
        }
        let pos = positional_index(raw);
        if !had_criteria && pos >= 1 && pos <= next_ids.len() {
            return ExactJson::Str(next_ids[pos - 1].clone());
        }
        raw.clone()
    };

    let mut out_doc = ExactObj::new();
    let mut inserted_criteria = false;
    for (key, val) in obj.js_ordered_entries() {
        if key == "story_path" {
            out_doc.insert(key.to_string(), val.clone());
            if !had_criteria {
                out_doc.insert("criteria".into(), ExactJson::Array(next_criteria.clone()));
                inserted_criteria = true;
            }
            continue;
        }
        if key == "criteria" {
            out_doc.insert("criteria".into(), ExactJson::Array(next_criteria.clone()));
            inserted_criteria = true;
            continue;
        }
        if key == "steps" {
            if let Some(steps) = val.as_array() {
                let next_steps: Vec<ExactJson> = steps
                    .iter()
                    .map(|step| {
                        let Some(st_obj) = step.as_object() else {
                            return step.clone();
                        };
                        let mut next_st = st_obj.clone();
                        if let Some(checks) = next_st.get("checks").and_then(ExactJson::as_array) {
                            let mapped: Vec<ExactJson> = checks
                                .iter()
                                .map(|chk| {
                                    let Some(c_obj) = chk.as_object() else {
                                        return chk.clone();
                                    };
                                    if !c_obj.contains_key("criterion_id") {
                                        if let Some(ref scid) = single_criterion_id {
                                            // Match JS `{ criterion_id: singleCriterionId, ...chk }` key order.
                                            let mut nc = ExactObj::new();
                                            nc.insert(
                                                "criterion_id".into(),
                                                ExactJson::Str(scid.clone()),
                                            );
                                            for (ck, cv) in c_obj.js_ordered_entries() {
                                                nc.insert(ck.to_string(), cv.clone());
                                            }
                                            return ExactJson::Object(nc);
                                        }
                                        return chk.clone();
                                    }
                                    let mut nc = c_obj.clone();
                                    if let Some(cid) = c_obj.get("criterion_id") {
                                        let m = map_ref(cid);
                                        nc.insert("criterion_id".into(), m);
                                    }
                                    ExactJson::Object(nc)
                                })
                                .collect();
                            next_st.insert("checks".into(), ExactJson::Array(mapped));
                        }
                        if let Some(ovs) = next_st
                            .get("simulation_overrides")
                            .and_then(ExactJson::as_array)
                        {
                            let mapped: Vec<ExactJson> = ovs
                                .iter()
                                .map(|ov| {
                                    let Some(o_obj) = ov.as_object() else {
                                        return ov.clone();
                                    };
                                    let mut no = o_obj.clone();
                                    if let Some(cid) = o_obj.get("criterion_id") {
                                        let m = map_ref(cid);
                                        no.insert("criterion_id".into(), m);
                                    }
                                    ExactJson::Object(no)
                                })
                                .collect();
                            next_st.insert("simulation_overrides".into(), ExactJson::Array(mapped));
                        }
                        ExactJson::Object(next_st)
                    })
                    .collect();
                out_doc.insert("steps".into(), ExactJson::Array(next_steps));
                continue;
            }
        }
        if key == "check_exemptions" {
            if let Some(exs) = val.as_array() {
                let mapped: Vec<ExactJson> = exs
                    .iter()
                    .map(|ex| {
                        let Some(e_obj) = ex.as_object() else {
                            return ex.clone();
                        };
                        let mut ne = e_obj.clone();
                        if let Some(cid) = e_obj.get("criterion_id") {
                            let m = map_ref(cid);
                            ne.insert("criterion_id".into(), m);
                        }
                        ExactJson::Object(ne)
                    })
                    .collect();
                out_doc.insert("check_exemptions".into(), ExactJson::Array(mapped));
                continue;
            }
        }
        if key == "criteria_scope" {
            if let Some(scope) = val.as_array() {
                out_doc.insert(
                    "criteria_scope".into(),
                    ExactJson::Array(scope.iter().map(map_ref).collect()),
                );
                continue;
            }
        }
        out_doc.insert(key.to_string(), val.clone());
    }
    if !inserted_criteria {
        out_doc.insert("criteria".into(), ExactJson::Array(next_criteria));
    }
    (ExactJson::Object(out_doc), true)
}

fn normalize_v1_scenario_exact(doc: &ExactJson) -> Result<(ExactJson, bool), ScenarioRefusal> {
    let Some(obj) = doc.as_object() else {
        return Ok((doc.clone(), false));
    };
    let mut out_doc = ExactObj::new();
    let mut changed = false;
    for (key, val) in obj.js_ordered_entries() {
        if key == "simulation" {
            let (norm_sim, sim_changed) = normalize_simulation_map_exact(val)?;
            changed |= sim_changed;
            out_doc.insert("simulation".into(), norm_sim);
            continue;
        }
        if key == "steps" {
            if let Some(steps) = val.as_array() {
                let mut next_steps = Vec::with_capacity(steps.len());
                for (index, step) in steps.iter().enumerate() {
                    let Some(st_obj) = step.as_object() else {
                        next_steps.push(step.clone());
                        continue;
                    };
                    let mut next_st = st_obj.clone();
                    if !next_st.contains_key("checks") {
                        next_st.insert("checks".into(), ExactJson::Array(Vec::new()));
                        changed = true;
                    }
                    if let Some(ovs) = st_obj.get("simulation_overrides") {
                        let (norm_ovs, ovs_changed) = normalize_simulation_overrides_exact(
                            ovs,
                            &format!("steps[{index}].simulation_overrides"),
                            Some(index + 1),
                        )?;
                        if ovs_changed {
                            next_st.insert("simulation_overrides".into(), norm_ovs);
                            changed = true;
                        }
                    }
                    next_steps.push(ExactJson::Object(next_st));
                }
                out_doc.insert("steps".into(), ExactJson::Array(next_steps));
                continue;
            }
        }
        out_doc.insert(key.to_string(), val.clone());
    }
    if changed {
        Ok((ExactJson::Object(out_doc), true))
    } else {
        Ok((doc.clone(), false))
    }
}

pub fn compile_scenario(
    doc: &Value,
    path: &str,
    story_path: Option<&str>,
    story_source: Option<&str>,
) -> CompileResult {
    compile_scenario_with_raw_hint(doc, path, story_path, story_source, true)
}

pub(crate) fn compile_scenario_with_raw_hint(
    doc: &Value,
    path: &str,
    story_path: Option<&str>,
    story_source: Option<&str>,
    raw_has_dollar: bool,
) -> CompileResult {
    let exact = from_serde_value(doc);
    let out = compile_scenario_exact(&exact, path, story_path, story_source, raw_has_dollar);
    CompileResult {
        doc: to_serde_value(&out.doc),
        changed: out.changed,
        prompt_only_steps: out.prompt_only_steps,
        refusal: out.refusal,
        warnings: out.warnings,
    }
}

pub(crate) fn compile_scenario_exact(
    doc: &ExactJson,
    path: &str,
    story_path: Option<&str>,
    story_source: Option<&str>,
    raw_has_dollar: bool,
) -> ExactCompileOutput {
    if !doc.is_object() {
        return ExactCompileOutput {
            doc: doc.clone(),
            changed: false,
            prompt_only_steps: Vec::new(),
            refusal: None,
            warnings: Vec::new(),
        };
    }
    if doc.get("criteria_scope").is_some_and(|scope| {
        scope.as_array().is_none_or(|ids| {
            ids.is_empty()
                || ids
                    .iter()
                    .any(|id| id.as_str().is_none_or(|id| id.trim().is_empty()))
        })
    }) {
        let refusal = ScenarioRefusal::new(
            "invalid-criteria-scope",
            "criteria_scope",
            "criteria_scope must be a nonempty array of criterion ID strings.",
            None,
            None,
        );
        return ExactCompileOutput {
            doc: doc.clone(),
            changed: false,
            prompt_only_steps: Vec::new(),
            refusal: Some(refusal),
            warnings: Vec::new(),
        };
    }
    if !is_short_scenario_doc_exact(doc, raw_has_dollar) {
        if doc.get("schema_version").and_then(ExactJson::as_str) == Some(V1_SCENARIO_SCHEMA)
            && doc.get("steps").is_some_and(ExactJson::is_array)
            && needs_scenario_compile_exact(doc, raw_has_dollar)
        {
            let (bound_doc, criteria_changed) = bind_omitted_v1_criteria_exact(doc, story_source);
            return match normalize_v1_scenario_exact(&bound_doc) {
                Ok((norm_doc, norm_changed)) => ExactCompileOutput {
                    doc: norm_doc,
                    changed: criteria_changed || norm_changed,
                    prompt_only_steps: Vec::new(),
                    refusal: None,
                    warnings: Vec::new(),
                },
                Err(refusal) => ExactCompileOutput {
                    doc: doc.clone(),
                    changed: false,
                    prompt_only_steps: Vec::new(),
                    refusal: Some(refusal),
                    warnings: Vec::new(),
                },
            };
        }
        return ExactCompileOutput {
            doc: doc.clone(),
            changed: false,
            prompt_only_steps: Vec::new(),
            refusal: None,
            warnings: Vec::new(),
        };
    }

    match compile_short_scenario_inner(doc, path, story_path, story_source, raw_has_dollar) {
        Ok((out_doc, prompt_only_steps, warnings)) => ExactCompileOutput {
            doc: out_doc,
            changed: true,
            prompt_only_steps,
            refusal: None,
            warnings,
        },
        Err(refusal) => ExactCompileOutput {
            doc: doc.clone(),
            changed: false,
            prompt_only_steps: Vec::new(),
            refusal: Some(refusal),
            warnings: Vec::new(),
        },
    }
}

fn collect_step_ref_targets<'a>(
    val: &'a ExactJson,
    raw_seeds: &ExactObj,
    out: &mut HashSet<&'a str>,
) {
    match val {
        ExactJson::Array(arr) => {
            for item in arr {
                collect_step_ref_targets(item, raw_seeds, out);
            }
        }
        ExactJson::Object(map) => {
            for key in ["$use", "$from", "$ref"] {
                if let Some(s) = map.get(key).and_then(ExactJson::as_str) {
                    if let Some(sid) = s.strip_prefix("step:") {
                        out.insert(sid);
                    } else if !s.starts_with("$seed.") && !raw_seeds.contains_key(s) {
                        out.insert(s);
                    }
                }
            }
            for v in map.values() {
                collect_step_ref_targets(v, raw_seeds, out);
            }
        }
        _ => {}
    }
}

fn compile_short_scenario_inner(
    doc: &ExactJson,
    path: &str,
    story_path: Option<&str>,
    story_source: Option<&str>,
    raw_has_dollar: bool,
) -> Result<(ExactJson, Vec<String>, Vec<PatchNullWarning>), ScenarioRefusal> {
    let obj = doc.as_object().expect("checked object");
    let unknown_top: Vec<String> = obj
        .js_ordered_entries()
        .into_iter()
        .map(|(k, _)| k)
        .filter(|k| !ALLOWED_TOP_KEYS.contains(k))
        .map(|k| format!("\"{k}\""))
        .collect();
    if !unknown_top.is_empty() {
        return Err(ScenarioRefusal::new(
            "invalid-document",
            "scenario",
            format!(
                "{path} has unknown top-level keys: {}.",
                unknown_top.join(", ")
            ),
            None,
            None,
        ));
    }
    if let Some(sv) = obj.get("schema_version") {
        let sv_str = sv.as_str().unwrap_or("");
        if sv_str != V1_SCENARIO_SCHEMA && sv_str != SHORT_SCENARIO_SCHEMA {
            return Err(ScenarioRefusal::new(
                "invalid-document",
                "schema_version",
                format!(
                    "schema_version must be \"{V1_SCENARIO_SCHEMA}\" or \"{SHORT_SCENARIO_SCHEMA}\"."
                ),
                None,
                None,
            ));
        }
    }

    let effective_story_path = if obj.contains_key("story_path") {
        obj.get("story_path").and_then(ExactJson::as_str)
    } else {
        story_path
    };
    let has_story_path = effective_story_path.is_some_and(|s| !s.trim().is_empty());

    if let Some(ep) = obj.get("entry_path") {
        if ep.as_str().is_none_or(|s| s.trim().is_empty()) {
            return Err(ScenarioRefusal::new(
                "invalid-document",
                "entry_path",
                "Top-level \"entry_path\" must be a nonblank prompt path string.",
                None,
                None,
            ));
        }
    }
    let default_entry_path = obj
        .get("entry_path")
        .and_then(ExactJson::as_str)
        .or_else(|| {
            let arr = obj.get("entry_paths")?.as_array()?;
            if arr.len() == 1 {
                arr[0].as_str()
            } else {
                None
            }
        });

    let empty_seeds = ExactObj::new();
    let raw_seeds = if let Some(s) = obj.get("seeds") {
        s.as_object().ok_or_else(|| {
            ScenarioRefusal::new(
                "invalid-seed",
                "seeds",
                "Top-level \"seeds\" must be a JSON object mapping seed names to values.",
                None,
                None,
            )
        })?
    } else {
        &empty_seeds
    };

    let mut ctx = MacroCtx::new(path, raw_seeds, raw_has_dollar);

    let story_items = extract_story_criteria(story_source);
    let named_ids = story_criteria::named_criterion_ids(obj, &story_items, effective_story_path)?;
    let had_explicit_criteria = obj.contains_key("criteria");
    let mut compiled_criteria: Option<Vec<ExactJson>> = None;
    let mut position_id_overrides: HashMap<usize, String> = HashMap::new();

    if !had_explicit_criteria {
        if !story_items.is_empty() {
            let mut list = Vec::with_capacity(story_items.len());
            for (idx, text) in story_items.iter().enumerate() {
                let id = if has_story_path {
                    criterion_content_id(text, effective_story_path.expect("checked"))
                } else {
                    format!("AC{}", idx + 1)
                };
                position_id_overrides.insert(idx + 1, id.clone());
                let mut c = ExactObj::new();
                c.insert("id".into(), ExactJson::Str(id));
                c.insert("text".into(), ExactJson::Str(text.clone()));
                list.push(ExactJson::Object(c));
            }
            compiled_criteria = Some(list);
        }
    } else {
        let Some(crit_arr) = obj.get("criteria").and_then(ExactJson::as_array) else {
            return Err(ScenarioRefusal::new(
                "invalid-criterion",
                "criteria",
                "The test has no criteria.",
                None,
                None,
            ));
        };
        if crit_arr.is_empty() {
            return Err(ScenarioRefusal::new(
                "invalid-criterion",
                "criteria",
                "The test has no criteria.",
                None,
                None,
            ));
        }
        let mut seen_ids = HashSet::new();
        let mut list = Vec::with_capacity(crit_arr.len());
        for (idx, item) in crit_arr.iter().enumerate() {
            let sec = format!("criteria[{idx}]");
            if let Some(c_obj) = item.as_object() {
                if c_obj.len() == 2
                    && c_obj.contains_key("id")
                    && c_obj
                        .get("text")
                        .and_then(ExactJson::as_str)
                        .is_some_and(|t| !t.is_empty())
                {
                    let spec = parse_criterion_spec(
                        c_obj.get("id").expect("id"),
                        &story_items,
                        &sec,
                        None,
                    )?;
                    if !seen_ids.insert(spec.id.clone()) {
                        return Err(ScenarioRefusal::new(
                            "duplicate-criterion",
                            sec,
                            format!("The criterion ID {} is used twice.", spec.id),
                            None,
                            None,
                        ));
                    }
                    let mut c = ExactObj::new();
                    c.insert("id".into(), ExactJson::Str(spec.id));
                    c.insert("text".into(), c_obj.get("text").expect("text").clone());
                    list.push(ExactJson::Object(c));
                    continue;
                }
            }
            let raw_ref = if let Some(c_obj) = item.as_object() {
                if c_obj.len() == 1 && c_obj.contains_key("id") {
                    c_obj.get("id").expect("id")
                } else {
                    item
                }
            } else {
                item
            };
            let spec = parse_criterion_spec(raw_ref, &story_items, &sec, None)?;
            if story_items.is_empty() {
                if !seen_ids.insert(spec.id.clone()) {
                    return Err(ScenarioRefusal::new(
                        "duplicate-criterion",
                        sec,
                        format!("The criterion ID {} is used twice.", spec.id),
                        None,
                        None,
                    ));
                }
                list.push(ExactJson::Str(spec.id));
                continue;
            }
            if spec.index == 0 || spec.index > story_items.len() {
                let raw_disp = raw_ref
                    .as_str()
                    .map(String::from)
                    .unwrap_or_else(|| stringify_exact_json(raw_ref, None));
                return Err(ScenarioRefusal::new(
                    "invalid-criterion",
                    sec,
                    format!(
                        "Criterion \"{raw_disp}\" does not match numbered item 1..{} in {}.",
                        story_items.len(),
                        effective_story_path.unwrap_or("the Story")
                    ),
                    None,
                    None,
                ));
            }
            let text = &story_items[spec.index - 1];
            let bound_id = if has_story_path {
                criterion_content_id(text, effective_story_path.expect("checked"))
            } else {
                spec.id
            };
            if !seen_ids.insert(bound_id.clone()) {
                return Err(ScenarioRefusal::new(
                    "duplicate-criterion",
                    sec,
                    format!("The criterion ID {bound_id} is used twice."),
                    None,
                    None,
                ));
            }
            position_id_overrides.insert(spec.index, bound_id.clone());
            let mut c = ExactObj::new();
            c.insert("id".into(), ExactJson::Str(bound_id));
            c.insert("text".into(), ExactJson::Str(text.clone()));
            list.push(ExactJson::Object(c));
        }
        let explicit_id_set: HashSet<String> = list
            .iter()
            .filter_map(|c| {
                c.as_str()
                    .or_else(|| {
                        c.as_object()
                            .and_then(|o| o.get("id"))
                            .and_then(ExactJson::as_str)
                    })
                    .map(String::from)
            })
            .collect();
        for (idx, c) in list.iter().enumerate() {
            if let Some(cid) = c
                .as_object()
                .and_then(|o| o.get("id"))
                .and_then(ExactJson::as_str)
            {
                let pos = idx + 1;
                if position_id_overrides.contains_key(&pos) {
                    continue;
                }
                let ac_pos = format!("AC{pos}");
                let num_pos = pos.to_string();
                if cid == ac_pos
                    || cid == num_pos
                    || (!explicit_id_set.contains(&ac_pos) && !explicit_id_set.contains(&num_pos))
                {
                    position_id_overrides.insert(pos, cid.to_string());
                }
            }
        }
        compiled_criteria = Some(list);
    }

    let resolve_criterion_ref =
        |raw: &ExactJson, section: &str, step: Option<usize>| -> Result<String, ScenarioRefusal> {
            if let Some(ids) = &named_ids {
                return story_criteria::resolve_name(ids, raw, section, step);
            }
            let spec = parse_criterion_spec(raw, &story_items, section, step)?;
            if spec.index > 0 {
                if let Some(mapped) = position_id_overrides.get(&spec.index) {
                    return Ok(mapped.clone());
                }
            }
            if !position_id_overrides.is_empty() {
                let pos = positional_index(&ExactJson::Str(spec.id.clone()));
                if pos > 0 {
                    if let Some(mapped) = position_id_overrides.get(&pos) {
                        return Ok(mapped.clone());
                    }
                }
            }
            Ok(spec.id)
        };

    let Some(steps_arr) = obj.get("steps").and_then(ExactJson::as_array) else {
        return Err(ScenarioRefusal::new(
            "missing-steps",
            "steps",
            "The test has no steps.",
            None,
            None,
        ));
    };
    if steps_arr.is_empty() {
        return Err(ScenarioRefusal::new(
            "missing-steps",
            "steps",
            "The test has no steps.",
            None,
            None,
        ));
    }

    let single_implicit = if !had_explicit_criteria && story_items.len() == 1 {
        Some(ExactJson::Int(1))
    } else {
        None
    };

    let mut needed_step_inputs: HashSet<&str> = HashSet::new();
    for step_val in steps_arr {
        if let Some(s) = step_val.get("from").and_then(ExactJson::as_str) {
            if let Some(sid) = s.strip_prefix("step:") {
                needed_step_inputs.insert(sid);
            } else if !s.starts_with("$seed.") && !raw_seeds.contains_key(s) {
                needed_step_inputs.insert(s);
            }
        }
    }
    if raw_has_dollar {
        collect_step_ref_targets(doc, raw_seeds, &mut needed_step_inputs);
    }

    let mut compiled_steps = Vec::with_capacity(steps_arr.len());
    let mut prompt_only_steps: Vec<String> = Vec::new();
    for (index, step_val) in steps_arr.iter().enumerate() {
        let section = format!("steps[{index}]");
        let step_num = Some(index + 1);
        let Some(step) = step_val.as_object() else {
            return Err(ScenarioRefusal::new(
                "invalid-step",
                section,
                "A step must be a JSON object.",
                None,
                step_num,
            ));
        };
        let unknown_step_keys: Vec<String> = step
            .js_ordered_entries()
            .into_iter()
            .map(|(k, _)| k)
            .filter(|k| !ALLOWED_STEP_KEYS.contains(k))
            .map(String::from)
            .collect();
        if !unknown_step_keys.is_empty() {
            let has_prompt_path = unknown_step_keys.iter().any(|k| k == "prompt_path");
            let quoted: Vec<String> = unknown_step_keys
                .iter()
                .map(|k| format!("\"{k}\""))
                .collect();
            let msg = if has_prompt_path {
                format!(
                    "Step has unknown keys: {}. Did you mean \"entry_path\"?",
                    quoted.join(", ")
                )
            } else {
                format!("Step has unknown keys: {}.", quoted.join(", "))
            };
            let hint = if has_prompt_path {
                Some("Rename \"prompt_path\" to \"entry_path\" in the scenario step (or set top-level \"entry_path\"), then rerun `pdd lint`.".to_string())
            } else {
                None
            };
            return Err(ScenarioRefusal::new(
                "invalid-step",
                section,
                msg,
                hint,
                step_num,
            ));
        }
        if step.contains_key("step_id")
            && step.contains_key("id")
            && step.get("step_id") != step.get("id")
        {
            return Err(ScenarioRefusal::new(
                "invalid-step",
                section,
                "Step specifies conflicting \"step_id\" and \"id\".",
                None,
                step_num,
            ));
        }
        if step.contains_key("operation")
            && step.contains_key("op")
            && step.get("operation") != step.get("op")
        {
            return Err(ScenarioRefusal::new(
                "invalid-step",
                section,
                "Step specifies conflicting \"operation\" and \"op\".",
                None,
                step_num,
            ));
        }
        let norm_err_spec = |v: Option<&ExactJson>| -> Option<ExactJson> {
            let val = v?;
            if let Some(o) = val.as_object() {
                if o.len() == 1 {
                    if let Some(code) = o
                        .get("code")
                        .and_then(ExactJson::as_str)
                        .filter(|s| !s.trim().is_empty())
                    {
                        return Some(ExactJson::Str(code.to_string()));
                    }
                }
            }
            Some(val.clone())
        };
        let norm_expected_err = norm_err_spec(step.get("expected_error"));
        let norm_err = norm_err_spec(step.get("error"));
        if step.contains_key("expected_error")
            && step.contains_key("error")
            && norm_expected_err != norm_err
        {
            return Err(ScenarioRefusal::new(
                "invalid-step",
                section,
                "Step specifies conflicting \"expected_error\" and \"error\".",
                None,
                step_num,
            ));
        }
        if step.contains_key("from") && step.contains_key("input") {
            return Err(ScenarioRefusal::new(
                "invalid-step",
                section,
                "Step cannot specify both \"from\" and \"input\"; put \"patch\" alongside \"from\".",
                None,
                step_num,
            ));
        }

        let step_id = match step.get("step_id").or_else(|| step.get("id")) {
            Some(v) => match v.as_str().filter(|s| !s.trim().is_empty()) {
                Some(s) => s.to_string(),
                None => {
                    return Err(ScenarioRefusal::new(
                        "invalid-step",
                        format!("{section}.step_id"),
                        "Step \"step_id\" must be a nonblank string.",
                        None,
                        step_num,
                    ));
                }
            },
            None => format!("step-{}", index + 1),
        };
        if let Some(target_val) = step.get("target") {
            match target_val.as_str() {
                Some("prompt") => {
                    prompt_only_steps.push(step_id.clone());
                }
                Some("both") => {}
                _ => {
                    return Err(ScenarioRefusal::new(
                        "invalid-document",
                        format!("{section}.target"),
                        format!(
                            "Step \"target\" must be \"prompt\" or \"both\", found {}.",
                            stringify_exact_json(target_val, None)
                        ),
                        Some(
                            "Use \"target\": \"prompt\" for a Prompt-Space-only step or omit \"target\" (default \"both\")."
                                .to_string(),
                        ),
                        step_num,
                    ));
                }
            }
        }
        let entry_path = match step.get("entry_path") {
            Some(v) => v.as_str().filter(|s| !s.trim().is_empty()),
            None => default_entry_path,
        }
        .ok_or_else(|| {
            ScenarioRefusal::new(
                "invalid-step",
                format!("{section}.entry_path"),
                "Step has no \"entry_path\" (set step \"entry_path\" or top-level \"entry_path\").",
                None,
                step_num,
            )
        })?
        .to_string();
        let operation = step
            .get("operation")
            .or_else(|| step.get("op"))
            .and_then(ExactJson::as_str)
            .filter(|s| !s.trim().is_empty())
            .ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-step",
                    format!("{section}.operation"),
                    "Step has no \"operation\" (or \"op\").",
                    None,
                    step_num,
                )
            })?
            .to_string();

        let mut step_input = if let Some(from_val) = step.get("from") {
            ctx.resolve_base_ref(from_val, &[], &format!("{section}.from"), step_num)?
        } else if let Some(inp_val) = step.get("input") {
            ctx.expand_value(
                inp_val,
                &format!("{section}.input"),
                &[],
                step_num,
                Some(&step_id),
            )?
        } else {
            ExactJson::Object(ExactObj::new())
        };
        if let Some(patch_raw) = step.get("patch") {
            let patch_sec = format!("{section}.patch");
            let expanded_patch =
                ctx.expand_value(patch_raw, &patch_sec, &[], step_num, Some(&step_id))?;
            ctx.collect_step_patch_null_warnings(
                &step_input,
                &expanded_patch,
                &patch_sec,
                Some(&step_id),
                step_num,
            );
            merge_patch_in_place(&mut step_input, &expanded_patch);
        }
        if let Some(set_raw) = step.get("set") {
            let set_sec = format!("{section}.set");
            let expanded_set =
                ctx.expand_value(set_raw, &set_sec, &[], step_num, Some(&step_id))?;
            apply_pointer_set_in_place(&mut step_input, &expanded_set, &set_sec, step_num)?;
        }
        if needed_step_inputs.contains(step_id.as_str()) {
            ctx.record_step_input(step_id.clone(), step_input.clone());
        }

        let mut compiled_checks = Vec::new();
        let checks_raw = step.get("checks");

        const STEP_RESULT_IN_CHECK: &str = "\"$step\" resolves only in step \"input\"; a check cannot compare against an earlier step's result. Write the expected value literally.";
        fn refuse_step_result(
            value: ExactJson,
            section: &str,
            step: Option<usize>,
        ) -> Result<ExactJson, ScenarioRefusal> {
            fn walk(
                item: &ExactJson,
                section: &str,
                step: Option<usize>,
            ) -> Result<(), ScenarioRefusal> {
                match item {
                    ExactJson::Array(arr) => {
                        for el in arr {
                            walk(el, section, step)?;
                        }
                    }
                    ExactJson::Object(obj) => {
                        if obj.contains_key("$step_result") {
                            return Err(ScenarioRefusal::new(
                                "invalid-step-ref",
                                section,
                                STEP_RESULT_IN_CHECK,
                                None,
                                step,
                            ));
                        }
                        for v in obj.values() {
                            walk(v, section, step)?;
                        }
                    }
                    _ => {}
                }
                Ok(())
            }
            walk(&value, section, step)?;
            Ok(value)
        }
        let check_value = |ctx: &mut MacroCtx<'_>,
                           val: &ExactJson,
                           sub_sec: &str|
         -> Result<ExactJson, ScenarioRefusal> {
            let expanded = ctx.expand_value(val, sub_sec, &[], step_num, Some(&step_id))?;
            refuse_step_result(expanded, sub_sec, step_num)
        };
        let expand_check_item = |item: &ExactJson,
                                 criterion_id: Option<&str>,
                                 check_sec: &str,
                                 ctx: &mut MacroCtx<'_>|
         -> Result<Vec<ExactJson>, ScenarioRefusal> {
            if let Some(arr) = item.as_array() {
                let cid = criterion_id.unwrap_or("");
                return expand_tuple_checks(
                    arr,
                    cid,
                    &entry_path,
                    check_sec,
                    step_num,
                    &mut |val, sub_sec| check_value(ctx, val, sub_sec),
                );
            }
            let Some(c_obj) = item.as_object() else {
                return Err(ScenarioRefusal::new(
                    "invalid-check",
                    check_sec,
                    "Each check must be an object or tuple array.",
                    None,
                    step_num,
                ));
            };
            let cid_val_storage;
            let raw_cid = if let Some(cid) = c_obj.get("criterion_id") {
                cid
            } else if let Some(cid_str) = criterion_id {
                cid_val_storage = ExactJson::Str(cid_str.to_string());
                &cid_val_storage
            } else if let Some(ref sc) = single_implicit {
                sc
            } else {
                return Err(ScenarioRefusal::new(
                    "invalid-check",
                    check_sec,
                    "Check is missing \"criterion_id\".",
                    None,
                    step_num,
                ));
            };
            let norm_cid = if named_ids.is_some() {
                if c_obj.contains_key("criterion_id") || criterion_id.is_none() {
                    return Err(ScenarioRefusal::new(
                        "invalid-check",
                        check_sec,
                        "Named check objects take their criterion from the group.",
                        None,
                        step_num,
                    ));
                }
                criterion_id.expect("grouped name").to_string()
            } else {
                resolve_criterion_ref(raw_cid, check_sec, step_num)?
            };
            let expanded = check_value(ctx, item, check_sec)?;
            let mut out_check = expanded.as_object().cloned().unwrap_or_default();
            out_check.insert("criterion_id".into(), ExactJson::Str(norm_cid));
            if let Some(raw_op) = c_obj.get("op") {
                let is_layout_op = out_check
                    .get("html")
                    .and_then(ExactJson::as_object)
                    .and_then(|h| h.get("kind"))
                    .and_then(ExactJson::as_str)
                    == Some("layout")
                    && matches!(
                        raw_op.as_str(),
                        Some(
                            "no_overlap"
                                | "max_header_viewport_ratio"
                                | "no_horizontal_overflow"
                                | "no_mid_word_wrap"
                                | "svg_geometry"
                                | "dom_transition"
                        )
                    );
                if !is_layout_op {
                    let norm = normalize_op(raw_op, check_sec, step_num)?;
                    let op_name = norm.op.clone();
                    out_check.insert("op".into(), ExactJson::Str(norm.op));
                    if (op_name == "at_least" || op_name == "at_most")
                        && !out_check.contains_key("measure")
                    {
                        out_check.insert(
                            "measure".into(),
                            ExactJson::Str(norm.measure.unwrap_or_else(|| "value".to_string())),
                        );
                    }
                    if op_name == "integer_relation" {
                        let val_ref = out_check.get("value").unwrap_or(&ExactJson::Null);
                        validate_integer_relation_exact(
                            val_ref,
                            &format!("{check_sec}.value"),
                            step_num,
                        )?;
                    }
                }
            }
            Ok(vec![ExactJson::Object(out_check)])
        };

        if let Some(checks_raw) = checks_raw {
            if let Some(checks_obj) = checks_raw.as_object() {
                for (raw_crit_key, raw_group) in checks_obj.js_ordered_entries() {
                    let key_json = serde_json::to_string(raw_crit_key)
                        .unwrap_or_else(|_| format!("\"{raw_crit_key}\""));
                    let group_sec = format!("{section}.checks[{key_json}]");
                    let crit_id = resolve_criterion_ref(
                        &ExactJson::Str(raw_crit_key.to_string()),
                        &group_sec,
                        step_num,
                    )?;
                    let Some(group_arr) = raw_group.as_array() else {
                        return Err(ScenarioRefusal::new(
                            "invalid-check",
                            group_sec,
                            format!(
                                "Checks for \"{raw_crit_key}\" must be a list of check tuples or check objects."
                            ),
                            None,
                            step_num,
                        ));
                    };
                    if group_arr.first().is_some_and(ExactJson::is_string) {
                        compiled_checks.extend(expand_tuple_checks(
                            group_arr,
                            &crit_id,
                            &entry_path,
                            &format!("{group_sec}[0]"),
                            step_num,
                            &mut |val, sub_sec| check_value(&mut ctx, val, sub_sec),
                        )?);
                    } else {
                        for (c_idx, item) in group_arr.iter().enumerate() {
                            compiled_checks.extend(expand_check_item(
                                item,
                                Some(&crit_id),
                                &format!("{group_sec}[{c_idx}]"),
                                &mut ctx,
                            )?);
                        }
                    }
                }
            } else if let Some(checks_arr) = checks_raw.as_array().filter(|_| named_ids.is_none()) {
                for (c_idx, item) in checks_arr.iter().enumerate() {
                    let check_sec = format!("{section}.checks[{c_idx}]");
                    if let Some(tuple) = item.as_array() {
                        if tuple.len() < 3 {
                            return Err(ScenarioRefusal::new(
                                "invalid-check",
                                check_sec,
                                "A tuple inside array \"checks\" must start with criterion ID: [criterion, target, ...].",
                                None,
                                step_num,
                            ));
                        }
                        let crit_id =
                            resolve_criterion_ref(&tuple[0], &format!("{check_sec}[0]"), step_num)?;
                        compiled_checks.extend(expand_tuple_checks(
                            &tuple[1..],
                            &crit_id,
                            &entry_path,
                            &check_sec,
                            step_num,
                            &mut |val, sub_sec| check_value(&mut ctx, val, sub_sec),
                        )?);
                    } else {
                        compiled_checks
                            .extend(expand_check_item(item, None, &check_sec, &mut ctx)?);
                    }
                }
            } else {
                return Err(ScenarioRefusal::new(
                    "invalid-check",
                    format!("{section}.checks"),
                    "Step \"checks\" must be an array or a criterion-keyed object.",
                    None,
                    step_num,
                ));
            }
        }

        let mut has_expected_error =
            step.contains_key("expected_error") || step.contains_key("error");
        let mut resolved_expected_error = norm_expected_err.or(norm_err);
        if !has_expected_error {
            let mut inferred: HashSet<String> = HashSet::new();
            for chk in &compiled_checks {
                if let Some(c_obj) = chk.as_object() {
                    if c_obj.get("target").and_then(ExactJson::as_str) == Some("error")
                        && c_obj.get("path").and_then(ExactJson::as_str) == Some("/code")
                        && c_obj.get("op").and_then(ExactJson::as_str) == Some("equals")
                    {
                        if let Some(v) = c_obj.get("value").and_then(ExactJson::as_str) {
                            if !v.trim().is_empty() {
                                inferred.insert(v.to_string());
                            }
                        }
                    }
                }
            }
            if inferred.len() == 1 {
                has_expected_error = true;
                resolved_expected_error = inferred.into_iter().next().map(ExactJson::Str);
            }
        }

        let mut out_step = ExactObj::new();
        out_step.insert("step_id".into(), ExactJson::Str(step_id.clone()));
        out_step.insert("entry_path".into(), ExactJson::Str(entry_path));
        out_step.insert("operation".into(), ExactJson::Str(operation));
        out_step.insert("input".into(), step_input);
        if has_expected_error {
            if let Some(err_val) = resolved_expected_error {
                out_step.insert("expected_error".into(), err_val);
            }
        }
        if let Some(sim_ov) = step.get("simulation_overrides") {
            let expanded_ov = ctx.expand_value(
                sim_ov,
                &format!("{section}.simulation_overrides"),
                &[],
                step_num,
                Some(&step_id),
            )?;
            let mapped = if let Some(arr) = expanded_ov.as_array() {
                let mut next = Vec::with_capacity(arr.len());
                for (ov_idx, ov) in arr.iter().enumerate() {
                    if let Some(o_obj) = ov.as_object() {
                        if let Some(cid) = o_obj.get("criterion_id").filter(|v| !v.is_null()) {
                            let mut no = o_obj.clone();
                            let mapped_cid = resolve_criterion_ref(
                                cid,
                                &format!("{section}.simulation_overrides[{ov_idx}].criterion_id"),
                                step_num,
                            )?;
                            no.insert("criterion_id".into(), ExactJson::Str(mapped_cid));
                            next.push(ExactJson::Object(no));
                            continue;
                        }
                    }
                    next.push(ov.clone());
                }
                ExactJson::Array(next)
            } else {
                expanded_ov
            };
            let (normalized_ov, _) = normalize_simulation_overrides_exact(
                &mapped,
                &format!("{section}.simulation_overrides"),
                step_num,
            )?;
            out_step.insert("simulation_overrides".into(), normalized_ov);
        }
        if let Some(model) = step.get("model") {
            out_step.insert("model".into(), model.clone());
        }
        out_step.insert("checks".into(), ExactJson::Array(compiled_checks));
        compiled_steps.push(ExactJson::Object(out_step));
    }

    let mut out_doc = ExactObj::new();
    out_doc.insert(
        "schema_version".into(),
        ExactJson::Str(V1_SCENARIO_SCHEMA.to_string()),
    );
    if let Some(sp) = effective_story_path.filter(|s| !s.is_empty()) {
        out_doc.insert("story_path".into(), ExactJson::Str(sp.to_string()));
    }
    if let Some(crits) = compiled_criteria {
        out_doc.insert("criteria".into(), ExactJson::Array(crits));
    }
    let initial_world = if let Some(iw) = obj.get("initial_world") {
        ctx.expand_value(iw, "initial_world", &[], None, None)?
    } else {
        ExactJson::Object(ExactObj::new())
    };
    out_doc.insert("initial_world".into(), initial_world);

    for (key, val) in obj.js_ordered_entries() {
        if matches!(
            key,
            "schema_version"
                | "story_path"
                | "criteria"
                | "initial_world"
                | "steps"
                | "seeds"
                | "entry_path"
        ) {
            continue;
        }
        if key == "simulation" {
            let expanded = ctx.expand_value(val, "simulation", &[], None, None)?;
            let (normalized, _) = normalize_simulation_map_exact(&expanded)?;
            out_doc.insert("simulation".into(), normalized);
        } else if key == "criteria_scope" {
            if let Some(arr) = val.as_array() {
                let mut next = Vec::with_capacity(arr.len());
                for (idx, raw_id) in arr.iter().enumerate() {
                    let mapped =
                        resolve_criterion_ref(raw_id, &format!("criteria_scope[{idx}]"), None)?;
                    next.push(ExactJson::Str(mapped));
                }
                out_doc.insert("criteria_scope".into(), ExactJson::Array(next));
            } else {
                out_doc.insert(key.to_string(), val.clone());
            }
        } else if key == "check_exemptions" {
            let expanded = ctx.expand_value(val, "check_exemptions", &[], None, None)?;
            let mapped = if let Some(arr) = expanded.as_array() {
                let mut next = Vec::with_capacity(arr.len());
                for (idx, ex) in arr.iter().enumerate() {
                    if let Some(e_obj) = ex.as_object() {
                        if let Some(cid) = e_obj.get("criterion_id").filter(|v| !v.is_null()) {
                            let mut ne = e_obj.clone();
                            let mapped_cid = resolve_criterion_ref(
                                cid,
                                &format!("check_exemptions[{idx}].criterion_id"),
                                None,
                            )?;
                            ne.insert("criterion_id".into(), ExactJson::Str(mapped_cid));
                            next.push(ExactJson::Object(ne));
                            continue;
                        }
                    }
                    next.push(ex.clone());
                }
                ExactJson::Array(next)
            } else {
                expanded
            };
            out_doc.insert("check_exemptions".into(), mapped);
        } else {
            out_doc.insert(key.to_string(), val.clone());
        }
    }
    out_doc.insert("steps".into(), ExactJson::Array(compiled_steps));

    Ok((
        ExactJson::Object(out_doc),
        prompt_only_steps,
        ctx.into_warnings(),
    ))
}

/// Bind compatibility rows for transport without changing their authored file.
pub(crate) fn bind_legacy_wire_ids(text: &str, story: &str) -> Option<String> {
    let mut doc = parse_exact_json(text).ok()?;
    let doc = doc.as_object_mut()?;
    let criteria = doc.get_mut("criteria")?.as_array_mut()?;
    let mut mapping = HashMap::new();
    for row in criteria {
        let row = row.as_object_mut()?;
        let id = row.get("id")?.as_str()?.to_string();
        let words = row.get("text")?.as_str()?;
        if !id.starts_with("ac-sha256-") {
            let wire = criterion_content_id(words, story);
            mapping.insert(id, wire.clone());
            row.insert("id".into(), ExactJson::Str(wire));
        }
    }
    if mapping.is_empty() {
        return None;
    }
    let replace = |value: &mut ExactJson| {
        if let Some(bound) = value.as_str().and_then(|id| mapping.get(id)) {
            *value = ExactJson::Str(bound.clone());
        }
    };
    let rewrite_objects = |items: Option<&mut ExactJson>| {
        for row in items
            .and_then(ExactJson::as_array_mut)
            .into_iter()
            .flatten()
        {
            if let Some(reference) = row
                .as_object_mut()
                .and_then(|obj| obj.get_mut("criterion_id"))
            {
                replace(reference);
            }
        }
    };
    for item in doc
        .get_mut("criteria_scope")
        .and_then(ExactJson::as_array_mut)
        .into_iter()
        .flatten()
    {
        replace(item);
    }
    rewrite_objects(doc.get_mut("check_exemptions"));
    for step in doc
        .get_mut("steps")
        .and_then(ExactJson::as_array_mut)
        .into_iter()
        .flatten()
    {
        if let Some(step) = step.as_object_mut() {
            rewrite_objects(step.get_mut("checks"));
            rewrite_objects(step.get_mut("simulation_overrides"));
        }
    }
    Some(format!(
        "{}\n",
        stringify_exact_json(&ExactJson::Object(doc.clone()), Some(2))
    ))
}

pub fn compile_scenario_text(
    text: &str,
    path: &str,
    story_path: Option<&str>,
    story_source: Option<&str>,
) -> Result<CompileTextResult, String> {
    let exact_parsed = parse_exact_json(text)?;
    let raw_has_dollar = text.contains('$');
    let out = compile_scenario_exact(
        &exact_parsed,
        path,
        story_path,
        story_source,
        raw_has_dollar,
    );
    if out.refusal.is_some() || !out.changed {
        return Ok(CompileTextResult {
            text: text.to_string(),
            doc: to_serde_value(&exact_parsed),
            changed: false,
            prompt_only_steps: out.prompt_only_steps,
            refusal: out.refusal,
            warnings: out.warnings,
        });
    }
    let out_text = format!("{}\n", stringify_exact_json(&out.doc, Some(2)));
    Ok(CompileTextResult {
        text: out_text,
        doc: to_serde_value(&out.doc),
        changed: true,
        prompt_only_steps: out.prompt_only_steps,
        refusal: None,
        warnings: out.warnings,
    })
}

#[cfg(test)]
mod step_target_tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn inline_prompt_target_compiles_wire_clean_and_preserves_check_target() {
        let story = "# Orders\n\n## Acceptance criteria\n\n1. **create-order** Creates order.\n2. **apply-coupon** Applies coupon.\n";
        let doc = json!({
            "entry_path": "prompts/orders.prompt.md",
            "steps": [
                {
                    "id": "s1",
                    "op": "place_order",
                    "target": "both",
                    "input": { "id": "ord-1" },
                    "checks": { "create-order": [{ "target": "result", "path": "/ok", "op": "=", "value": true }] }
                },
                {
                    "id": "s2-coupon",
                    "op": "apply_coupon",
                    "target": "prompt",
                    "input": { "code": "SAVE10" },
                    "checks": { "apply-coupon": [["result", "/discount", "=", 10]] }
                }
            ]
        });
        let res = compile_scenario(
            &doc,
            "tests/orders.json",
            Some("user_stories/orders.md"),
            Some(story),
        );
        assert!(res.changed());
        assert!(res.refusal().is_none(), "{:?}", res.refusal());
        assert_eq!(res.prompt_only_steps(), &["s2-coupon".to_string()]);
        let steps = res.doc()["steps"].as_array().unwrap();
        assert!(steps[0].get("target").is_none());
        assert!(steps[1].get("target").is_none());
        // Check objects retain their assertion-surface "target" field without collision.
        assert_eq!(steps[0]["checks"][0]["target"], "result");
        assert_eq!(steps[1]["checks"][0]["target"], "result");
    }

    #[test]
    fn rejects_unknown_step_level_target_with_invalid_document() {
        for bad_target in [
            json!("code-only"),
            json!(""),
            json!(123),
            json!(null),
            json!(true),
        ] {
            let doc = json!({
                "entry_path": "prompts/orders.prompt.md",
                "steps": [{
                    "id": "s1",
                    "op": "place_order",
                    "target": bad_target,
                    "input": { "id": "ord-1" },
                    "checks": { "1": [["result", "/ok", "=", true]] }
                }]
            });
            let res = compile_scenario(&doc, "tests/orders.json", None, None);
            assert!(!res.changed(), "bad target {bad_target}");
            let refusal = res.refusal().expect("refusal expected");
            assert_eq!(
                refusal.code(),
                "invalid-document",
                "bad target {bad_target}"
            );
            assert!(
                refusal.message().contains("\"target\""),
                "message should name target: {}",
                refusal.message()
            );
        }
    }
}
