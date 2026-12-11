//! Universal simulation binding defaults, 1-line compact shorthands, and offline
//! structural + `initial_world` + `scalar-input` validation matching `prompt-runtime`.

use crate::discovery::preflight::operations::extract_prose_operations;
use crate::scenario::checks::ScenarioRefusal;
use crate::scenario::exact_json::{ExactJson, ExactObj};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, HashSet};
use std::sync::OnceLock;

pub const FIXTURE_FIELDS: &[&str] = &["action", "cases", "result_template", "result_value_pointer"];
pub const COMPUTE_FIELDS: &[&str] = &["action", "result_template", "result_value_pointer"];
pub const PORT_FIELDS: &[&str] = &["action", "world_pointer", "result_template"];
pub const BLOB_FIELDS: &[&str] = &[
    "action",
    "world_pointer",
    "path_argument_pointer",
    "content_argument_pointer",
    "result_template",
    "result_value_pointer",
];
pub const STATE_FIELDS: &[&str] = &[
    "action",
    "world_pointer",
    "key_argument_pointer",
    "value_argument_pointer",
    "item_key_pointer",
    "item_value_pointer",
    "result_template",
    "result_value_pointer",
];
pub const ADAPTER_FIELDS: &[&str] = &[
    "action",
    "target",
    "operation",
    "max_calls",
    "request_template",
    "request_mapping",
    "response_template",
    "response_mapping",
];
pub const SQL_FIXED_FIELDS: &[&str] = &[
    "action",
    "world_pointer",
    "statement",
    "result_template",
    "result_value_pointer",
];
pub const SQL_DYNAMIC_FIELDS: &[&str] = &[
    "action",
    "world_pointer",
    "statement_argument_pointer",
    "parameters_argument_pointer",
    "result_mode",
    "result_template",
    "result_value_pointer",
];
const SQL_RESULT_MODES: &[&str] = &[
    "native",
    "rows",
    "json-rows",
    "json-row",
    "json-value",
    "empty",
    "boolean",
];
pub const UNUSED_PORT_POINTERS: &[&str] = &[
    "key_argument_pointer",
    "value_argument_pointer",
    "item_key_pointer",
    "item_value_pointer",
    "result_value_pointer",
];
const OVERRIDE_FIELDS: &[&str] = &[
    "operation",
    "criterion_id",
    "failure_quote",
    "reason",
    "binding",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum BindingKind {
    MappingRequired,
    Adapter,
    Service,
    Compute,
    Clock,
    Fixture,
    Sql,
    Blob,
    Port,
    World,
    Collection,
    KeyValue,
    Unknown,
}

impl BindingKind {
    fn from_action(action: &str) -> Self {
        match action {
            "prompt.mapping-required" => Self::MappingRequired,
            "fake.prompt" | "http.prompt" | "port.prompt" => Self::Adapter,
            "service.prompt" => Self::Service,
            "compute" => Self::Compute,
            "clock.now" => Self::Clock,
            "fixture.lookup" => Self::Fixture,
            "sql.execute" => Self::Sql,
            "blob.read" | "blob.write" | "blob.stat" => Self::Blob,
            "port.write" => Self::Port,
            "world.read" | "world.write" => Self::World,
            "collection.get" | "collection.get-or-null" | "collection.merge" => Self::Collection,
            "key-value.get" | "key-value.put" => Self::KeyValue,
            _ => Self::Unknown,
        }
    }
}

/// Valid RFC 6901 JSON Pointer (`""` for root, or leading `'/'` with only `~0`/`~1` escapes).
pub fn is_valid_rfc6901_pointer(ptr: &str) -> bool {
    if ptr.is_empty() {
        return true;
    }
    if !ptr.starts_with('/') {
        return false;
    }
    let bytes = ptr.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'~' {
            match bytes.get(i + 1) {
                Some(b'0' | b'1') => i += 2,
                _ => return false,
            }
        } else {
            i += 1;
        }
    }
    true
}

fn auto_null_state_fields(action: &str, has_result_template: bool) -> &'static [&'static str] {
    match action {
        "key-value.get" => &[
            "value_argument_pointer",
            "item_key_pointer",
            "item_value_pointer",
        ],
        "key-value.put" if has_result_template => &[
            "item_key_pointer",
            "item_value_pointer",
            "result_value_pointer",
        ],
        "key-value.put" => &["item_key_pointer", "item_value_pointer"],
        "world.read" => &[
            "key_argument_pointer",
            "value_argument_pointer",
            "item_key_pointer",
            "item_value_pointer",
        ],
        "world.write" if has_result_template => &[
            "key_argument_pointer",
            "value_argument_pointer",
            "item_key_pointer",
            "item_value_pointer",
            "result_value_pointer",
        ],
        "world.write" => &[
            "key_argument_pointer",
            "value_argument_pointer",
            "item_key_pointer",
            "item_value_pointer",
        ],
        "collection.get" | "collection.get-or-null" => {
            &["value_argument_pointer", "item_value_pointer"]
        }
        "collection.merge" if has_result_template => {
            &["item_value_pointer", "result_value_pointer"]
        }
        "collection.merge" => &["item_value_pointer"],
        _ => &[],
    }
}

fn is_state_action(action: &str) -> bool {
    matches!(
        action,
        "key-value.get"
            | "key-value.put"
            | "world.read"
            | "world.write"
            | "collection.get"
            | "collection.get-or-null"
            | "collection.merge"
    )
}

fn is_collection_action(action: &str) -> bool {
    matches!(
        action,
        "collection.get" | "collection.get-or-null" | "collection.merge"
    )
}

fn is_blob_action(action: &str) -> bool {
    matches!(action, "blob.read" | "blob.write" | "blob.stat")
}

fn is_adapter_action(action: &str) -> bool {
    matches!(action, "fake.prompt" | "http.prompt" | "port.prompt")
}

/// Strip unused null pointers from a `port.write` binding (`prompt-runtime` parity).
pub fn normalize_port_write_binding(raw: &Value) -> Value {
    let Some(obj) = raw.as_object() else {
        return raw.clone();
    };
    if obj.get("action").and_then(Value::as_str) != Some("port.write") {
        return raw.clone();
    }
    let mut out = Map::with_capacity(obj.len());
    for (key, value) in obj {
        if !(UNUSED_PORT_POINTERS.contains(&key.as_str()) && value.is_null()) {
            out.insert(key.clone(), value.clone());
        }
    }
    Value::Object(out)
}

fn is_shorthand_candidate(raw: &str) -> bool {
    let trimmed = raw.trim();
    trimmed == "clock.now"
        || trimmed.contains('(')
        || trimmed.starts_with("kv.")
        || trimmed.starts_with("world.")
        || trimmed.starts_with("collection.")
        || trimmed.starts_with("blob.")
        || trimmed.starts_with("sql.")
        || trimmed.starts_with("clock.")
        || trimmed.starts_with("port.")
        || trimmed.starts_with("fake.")
        || trimmed.starts_with("http.")
}

fn obj_needs_normalization_keys(
    action: &str,
    has_key: impl Fn(&str) -> bool,
    has_null_unused_port: bool,
    indexed_fixture_missing_call_index: bool,
    is_dynamic_sql: bool,
    sql_mode_is_empty: bool,
) -> bool {
    if action == "port.write" {
        return has_null_unused_port || !has_key("result_template");
    }
    if is_state_action(action) {
        let auto = auto_null_state_fields(action, has_key("result_template"));
        if auto.iter().any(|k| !has_key(k)) {
            return true;
        }
        if is_collection_action(action) && !has_key("item_key_pointer") {
            return true;
        }
        return false;
    }
    if is_blob_action(action) {
        if !has_key("path_argument_pointer") || !has_key("content_argument_pointer") {
            return true;
        }
        if action == "blob.write"
            && (!has_key("result_template") || !has_key("result_value_pointer"))
        {
            return true;
        }
        if action != "blob.write" && !has_key("result_template") && !has_key("result_value_pointer")
        {
            return true;
        }
        return false;
    }
    if action == "fixture.lookup" {
        if indexed_fixture_missing_call_index {
            return true;
        }
        if !has_key("result_template") || !has_key("result_value_pointer") {
            return true;
        }
        return false;
    }
    if action == "sql.execute" {
        if is_dynamic_sql && (!has_key("parameters_argument_pointer") || !has_key("result_mode")) {
            return true;
        }
        if sql_mode_is_empty && (!has_key("result_value_pointer") || !has_key("result_template")) {
            return true;
        }
        if !has_key("result_template") && !has_key("result_value_pointer") {
            return true;
        }
        return false;
    }
    if matches!(action, "clock.now" | "compute") {
        return !has_key("result_template") && !has_key("result_value_pointer");
    }
    if is_adapter_action(action) && has_key("target") && has_key("operation") {
        return [
            "max_calls",
            "request_template",
            "request_mapping",
            "response_template",
            "response_mapping",
        ]
        .iter()
        .any(|k| !has_key(k));
    }
    false
}

pub(crate) fn binding_needs_normalization_val(val: &Value) -> bool {
    if val.as_str().is_some_and(is_shorthand_candidate) {
        return true;
    }
    let Some(obj) = val.as_object() else {
        return false;
    };
    let Some(action) = obj.get("action").and_then(Value::as_str) else {
        return false;
    };
    let has_null_unused_port = action == "port.write"
        && obj
            .iter()
            .any(|(k, v)| UNUSED_PORT_POINTERS.contains(&k.as_str()) && v.is_null());
    let indexed_fixture_missing_call_index = action == "fixture.lookup"
        && obj.contains_key("world_pointer")
        && obj
            .get("cases")
            .and_then(Value::as_array)
            .is_some_and(|cases| {
                cases.iter().any(|c| {
                    c.as_object()
                        .is_some_and(|co| !co.contains_key("call_index"))
                })
            });
    let is_dynamic_sql = obj.contains_key("statement_argument_pointer");
    let sql_mode_is_empty = obj.get("result_mode").and_then(Value::as_str) == Some("empty");
    obj_needs_normalization_keys(
        action,
        |k| obj.contains_key(k),
        has_null_unused_port,
        indexed_fixture_missing_call_index,
        is_dynamic_sql,
        sql_mode_is_empty,
    )
}

pub(crate) fn binding_needs_normalization_exact(val: &ExactJson) -> bool {
    if val.as_str().is_some_and(is_shorthand_candidate) {
        return true;
    }
    let Some(obj) = val.as_object() else {
        return false;
    };
    let Some(action) = obj.get("action").and_then(ExactJson::as_str) else {
        return false;
    };
    let has_null_unused_port = action == "port.write"
        && obj
            .iter()
            .any(|(k, v)| UNUSED_PORT_POINTERS.contains(&k.as_str()) && v.is_null());
    let indexed_fixture_missing_call_index = action == "fixture.lookup"
        && obj.contains_key("world_pointer")
        && obj
            .get("cases")
            .and_then(ExactJson::as_array)
            .is_some_and(|cases| {
                cases.iter().any(|c| {
                    c.as_object()
                        .is_some_and(|co| !co.contains_key("call_index"))
                })
            });
    let is_dynamic_sql = obj.contains_key("statement_argument_pointer");
    let sql_mode_is_empty = obj.get("result_mode").and_then(ExactJson::as_str) == Some("empty");
    obj_needs_normalization_keys(
        action,
        |k| obj.contains_key(k),
        has_null_unused_port,
        indexed_fixture_missing_call_index,
        is_dynamic_sql,
        sql_mode_is_empty,
    )
}

pub(crate) fn simulation_needs_normalization_val(doc: &Value) -> bool {
    if let Some(sim) = doc.get("simulation").and_then(Value::as_object) {
        if sim.values().any(binding_needs_normalization_val) {
            return true;
        }
    }
    if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
        for step in steps {
            if let Some(ovs) = step.get("simulation_overrides").and_then(Value::as_array) {
                for ov in ovs {
                    if ov
                        .as_object()
                        .and_then(|o| o.get("binding"))
                        .is_some_and(binding_needs_normalization_val)
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

pub(crate) fn simulation_needs_normalization_exact(doc: &ExactJson) -> bool {
    if let Some(sim) = doc.get("simulation").and_then(ExactJson::as_object) {
        if sim.values().any(binding_needs_normalization_exact) {
            return true;
        }
    }
    if let Some(steps) = doc.get("steps").and_then(ExactJson::as_array) {
        for step in steps {
            if let Some(ovs) = step
                .get("simulation_overrides")
                .and_then(ExactJson::as_array)
            {
                for ov in ovs {
                    if ov
                        .as_object()
                        .and_then(|o| o.get("binding"))
                        .is_some_and(binding_needs_normalization_exact)
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn unquote_arg(raw: &str) -> &str {
    let trimmed = raw.trim();
    if trimmed.len() >= 2
        && ((trimmed.starts_with('"') && trimmed.ends_with('"'))
            || (trimmed.starts_with('\'') && trimmed.ends_with('\'')))
    {
        &trimmed[1..trimmed.len() - 1]
    } else {
        trimmed
    }
}

fn ok_true_obj() -> ExactJson {
    let mut obj = ExactObj::new();
    obj.insert("ok".into(), ExactJson::Bool(true));
    ExactJson::Object(obj)
}

fn single_null_field_obj(key: &str) -> ExactJson {
    let mut obj = ExactObj::new();
    obj.insert(key.to_string(), ExactJson::Null);
    ExactJson::Object(obj)
}

fn identity_mapping_array() -> ExactJson {
    let mut row = ExactObj::new();
    row.insert("from".into(), ExactJson::Str(String::new()));
    row.insert("to".into(), ExactJson::Str(String::new()));
    ExactJson::Array(vec![ExactJson::Object(row)])
}

fn build_template_for_pointer(ptr: &str) -> ExactJson {
    if ptr.is_empty() {
        return ExactJson::Null;
    }
    let segments: Vec<String> = ptr[1..]
        .split('/')
        .map(|s| s.replace("~1", "/").replace("~0", "~"))
        .collect();
    let mut tmpl = ExactJson::Null;
    for seg in segments.into_iter().rev() {
        let mut obj = ExactObj::new();
        obj.insert(seg, tmpl);
        tmpl = ExactJson::Object(obj);
    }
    tmpl
}

fn default_result_slot(
    result_opt: Option<&str>,
    default_field: Option<&str>,
    allow_null_result: bool,
    section: &str,
    step: Option<usize>,
) -> Result<(ExactJson, ExactJson), ScenarioRefusal> {
    let Some(raw) = result_opt else {
        return match default_field {
            Some("") => Ok((ExactJson::Null, ExactJson::Str(String::new()))),
            Some(field) => Ok((
                single_null_field_obj(field),
                ExactJson::Str(format!("/{field}")),
            )),
            None => Ok((ok_true_obj(), ExactJson::Null)),
        };
    };
    let trimmed = raw.trim();
    if trimmed == "null" && allow_null_result {
        return Ok((ok_true_obj(), ExactJson::Null));
    }
    let ptr = unquote_arg(trimmed);
    if !is_valid_rfc6901_pointer(ptr) {
        return Err(ScenarioRefusal::new(
            "invalid-pointer",
            format!("{section}.result_value_pointer"),
            format!("Invalid RFC 6901 pointer \"{ptr}\" in simulation shorthand result=."),
            Some("Use \"\" for root or a pointer starting with \"/\" (e.g. result=/value).".into()),
            step,
        ));
    }
    Ok((
        build_template_for_pointer(ptr),
        ExactJson::Str(ptr.to_string()),
    ))
}

fn build_state_exact_obj(
    action: &str,
    world_pointer: &str,
    key_argument_pointer: Option<&str>,
    value_argument_pointer: Option<&str>,
    item_key_pointer: Option<&str>,
    result_template: ExactJson,
    result_value_pointer: ExactJson,
) -> ExactJson {
    let mut obj = ExactObj::new();
    obj.insert("action".into(), ExactJson::Str(action.to_string()));
    obj.insert(
        "world_pointer".into(),
        ExactJson::Str(world_pointer.to_string()),
    );
    obj.insert(
        "key_argument_pointer".into(),
        key_argument_pointer
            .map(|s| ExactJson::Str(s.to_string()))
            .unwrap_or(ExactJson::Null),
    );
    obj.insert(
        "value_argument_pointer".into(),
        value_argument_pointer
            .map(|s| ExactJson::Str(s.to_string()))
            .unwrap_or(ExactJson::Null),
    );
    obj.insert(
        "item_key_pointer".into(),
        item_key_pointer
            .map(|s| ExactJson::Str(s.to_string()))
            .unwrap_or(ExactJson::Null),
    );
    obj.insert("item_value_pointer".into(), ExactJson::Null);
    obj.insert("result_template".into(), result_template);
    obj.insert("result_value_pointer".into(), result_value_pointer);
    ExactJson::Object(obj)
}

fn build_blob_exact_obj(
    action: &str,
    world_pointer: &str,
    path_argument_pointer: &str,
    content_argument_pointer: Option<&str>,
    result_template: ExactJson,
    result_value_pointer: ExactJson,
) -> ExactJson {
    let mut obj = ExactObj::new();
    obj.insert("action".into(), ExactJson::Str(action.to_string()));
    obj.insert(
        "world_pointer".into(),
        ExactJson::Str(world_pointer.to_string()),
    );
    obj.insert(
        "path_argument_pointer".into(),
        ExactJson::Str(path_argument_pointer.to_string()),
    );
    obj.insert(
        "content_argument_pointer".into(),
        content_argument_pointer
            .map(|s| ExactJson::Str(s.to_string()))
            .unwrap_or(ExactJson::Null),
    );
    obj.insert("result_template".into(), result_template);
    obj.insert("result_value_pointer".into(), result_value_pointer);
    ExactJson::Object(obj)
}

fn build_adapter_exact_obj(
    action: &str,
    target: &str,
    operation: &str,
    max_calls: i64,
) -> ExactJson {
    let mut obj = ExactObj::new();
    obj.insert("action".into(), ExactJson::Str(action.to_string()));
    obj.insert("target".into(), ExactJson::Str(target.to_string()));
    obj.insert("operation".into(), ExactJson::Str(operation.to_string()));
    obj.insert("max_calls".into(), ExactJson::Int(max_calls));
    obj.insert("request_template".into(), ExactJson::Null);
    obj.insert("request_mapping".into(), identity_mapping_array());
    obj.insert("response_template".into(), ExactJson::Null);
    obj.insert("response_mapping".into(), identity_mapping_array());
    ExactJson::Object(obj)
}

fn parse_shorthand_pointer(
    raw: &str,
    section: &str,
    field: &str,
    step: Option<usize>,
) -> Result<String, ScenarioRefusal> {
    let ptr = unquote_arg(raw);
    if !is_valid_rfc6901_pointer(ptr) {
        return Err(ScenarioRefusal::new(
            "invalid-pointer",
            format!("{section}.{field}"),
            format!("Invalid RFC 6901 pointer \"{ptr}\" for {field}."),
            Some("Use \"\" for root or a JSON pointer starting with \"/\" (e.g. /key).".into()),
            step,
        ));
    }
    Ok(ptr.to_string())
}

/// Expand a 1-line compact simulation binding shorthand string into its canonical
/// `prompt-runtime` JSON object.
pub(crate) fn expand_simulation_shorthand_exact(
    raw: &str,
    section: &str,
    step: Option<usize>,
) -> Result<ExactJson, ScenarioRefusal> {
    let trimmed = raw.trim();
    if trimmed == "clock.now" {
        let mut obj = ExactObj::new();
        obj.insert("action".into(), ExactJson::Str("clock.now".into()));
        obj.insert("result_template".into(), single_null_field_obj("now"));
        obj.insert("result_value_pointer".into(), ExactJson::Str("/now".into()));
        return Ok(ExactJson::Object(obj));
    }

    let Some(open) = trimmed.find('(') else {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            section,
            format!(
                "Invalid simulation binding string \"{trimmed}\". Expected a binding object or shorthand (kv.get, kv.put, world.read, world.write, collection.get/get-or-null/merge, blob.read/write/stat, sql.rows/exec, clock.now, port.write, or fake/http/port.prompt)."
            ),
            None,
            step,
        ));
    };
    if !trimmed.ends_with(')') {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            section,
            format!("Malformed simulation shorthand \"{trimmed}\": missing closing ')'."),
            None,
            step,
        ));
    }
    let name = trimmed[..open].trim();
    let inner = trimmed[open + 1..trimmed.len() - 1].trim();

    if matches!(name, "fake.prompt" | "http.prompt" | "port.prompt") {
        if inner.is_empty() {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                section,
                format!("{name} shorthand requires target#operation (e.g. \"{name}(prompts/svc.prompt.md#run)\")."),
                None,
                step,
            ));
        }
        let mut parts = inner.split(',').map(str::trim);
        let first = parts.next().unwrap_or("");
        let target_spec = unquote_arg(first);
        let Some((target, op)) = target_spec.split_once('#') else {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                section,
                format!("{name} shorthand \"{trimmed}\" must use \"path#operation\" syntax."),
                None,
                step,
            ));
        };
        let target = target.trim();
        let op = op.trim();
        if target.is_empty() || op.is_empty() {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                section,
                format!("{name} shorthand requires non-empty target and operation in \"path#operation\"."),
                None,
                step,
            ));
        }
        let mut max_calls: i64 = 10;
        for extra in parts {
            if let Some((k, v)) = extra.split_once('=') {
                if k.trim() == "max_calls" {
                    let parsed = v
                        .trim()
                        .parse::<i64>()
                        .ok()
                        .filter(|n| (1..=20).contains(n));
                    match parsed {
                        Some(n) => max_calls = n,
                        None => {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                format!("{section}.max_calls"),
                                "max_calls must be an integer between 1 and 20.",
                                None,
                                step,
                            ));
                        }
                    }
                    continue;
                }
            }
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                section,
                format!("Unexpected argument \"{extra}\" in {name} shorthand."),
                None,
                step,
            ));
        }
        return Ok(build_adapter_exact_obj(name, target, op, max_calls));
    }

    if name == "clock.now" {
        let mut result_arg: Option<String> = None;
        if !inner.is_empty() {
            for part in inner.split(',').map(str::trim) {
                if let Some((k, v)) = part.split_once('=') {
                    if k.trim() == "result" && result_arg.is_none() {
                        result_arg = Some(v.trim().to_string());
                        continue;
                    }
                }
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!("Unexpected argument \"{part}\" in clock.now shorthand."),
                    None,
                    step,
                ));
            }
        }
        let (tmpl, rptr) =
            default_result_slot(result_arg.as_deref(), Some("now"), false, section, step)?;
        let mut obj = ExactObj::new();
        obj.insert("action".into(), ExactJson::Str("clock.now".into()));
        obj.insert("result_template".into(), tmpl);
        obj.insert("result_value_pointer".into(), rptr);
        return Ok(ExactJson::Object(obj));
    }

    if !matches!(
        name,
        "kv.get"
            | "kv.put"
            | "world.read"
            | "world.write"
            | "collection.get"
            | "collection.get-or-null"
            | "collection.merge"
            | "blob.read"
            | "blob.write"
            | "blob.stat"
            | "sql.rows"
            | "sql.exec"
            | "port.write"
    ) {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            section,
            format!(
                "Unknown simulation shorthand \"{name}\". Supported shorthands: kv.get, kv.put, world.read, world.write, collection.get, collection.get-or-null, collection.merge, blob.read, blob.write, blob.stat, sql.rows, sql.exec, clock.now, port.write, fake.prompt, http.prompt, port.prompt."
            ),
            None,
            step,
        ));
    }

    let mut world_ptr: Option<String> = None;
    let mut key_ptr: Option<String> = None;
    let mut value_ptr: Option<String> = None;
    let mut item_key_ptr: Option<String> = None;
    let mut path_arg_ptr: Option<String> = None;
    let mut content_arg_ptr: Option<String> = None;
    let mut stmt_arg_ptr: Option<String> = None;
    let mut params_arg_ptr: Option<String> = None;
    let mut mode_arg: Option<String> = None;
    let mut result_arg: Option<String> = None;

    if !inner.is_empty() {
        for (idx, raw_part) in inner.split(',').enumerate() {
            let part = raw_part.trim();
            if part.is_empty() {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!("Empty argument in simulation shorthand \"{trimmed}\"."),
                    None,
                    step,
                ));
            }
            if let Some((k, v)) = part.split_once('=') {
                let k = k.trim();
                let v = v.trim();
                match k {
                    "world" => {
                        if world_ptr.is_some() {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("Duplicate world path argument in \"{trimmed}\"."),
                                None,
                                step,
                            ));
                        }
                        world_ptr =
                            Some(parse_shorthand_pointer(v, section, "world_pointer", step)?);
                    }
                    "path" if is_blob_action(name) => {
                        let ptr =
                            parse_shorthand_pointer(v, section, "path_argument_pointer", step)?;
                        if ptr.is_empty() {
                            return Err(ScenarioRefusal::new(
                                "invalid-pointer",
                                format!("{section}.path_argument_pointer"),
                                "blob path_argument_pointer must be a non-empty pointer (e.g. /path).",
                                None,
                                step,
                            ));
                        }
                        path_arg_ptr = Some(ptr);
                    }
                    "path" => {
                        if world_ptr.is_some() {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("Duplicate world path argument in \"{trimmed}\"."),
                                None,
                                step,
                            ));
                        }
                        world_ptr =
                            Some(parse_shorthand_pointer(v, section, "world_pointer", step)?);
                    }
                    "key" => {
                        if !matches!(
                            name,
                            "kv.get"
                                | "kv.put"
                                | "collection.get"
                                | "collection.get-or-null"
                                | "collection.merge"
                        ) {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("{name} does not accept \"key=\" argument."),
                                None,
                                step,
                            ));
                        }
                        if key_ptr.is_some() {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("Duplicate \"key=\" argument in \"{trimmed}\"."),
                                None,
                                step,
                            ));
                        }
                        key_ptr = Some(parse_shorthand_pointer(
                            v,
                            section,
                            "key_argument_pointer",
                            step,
                        )?);
                    }
                    "item_key" => {
                        if !is_collection_action(name) {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("{name} does not accept \"item_key=\" argument."),
                                None,
                                step,
                            ));
                        }
                        item_key_ptr = Some(parse_shorthand_pointer(
                            v,
                            section,
                            "item_key_pointer",
                            step,
                        )?);
                    }
                    "value" => {
                        if !matches!(name, "kv.put" | "world.write" | "collection.merge") {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("{name} does not accept \"value=\" argument."),
                                None,
                                step,
                            ));
                        }
                        if value_ptr.is_some() {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("Duplicate \"value=\" argument in \"{trimmed}\"."),
                                None,
                                step,
                            ));
                        }
                        value_ptr = Some(parse_shorthand_pointer(
                            v,
                            section,
                            "value_argument_pointer",
                            step,
                        )?);
                    }
                    "content" => {
                        if name != "blob.write" {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("{name} does not accept \"content=\" argument."),
                                None,
                                step,
                            ));
                        }
                        content_arg_ptr = Some(parse_shorthand_pointer(
                            v,
                            section,
                            "content_argument_pointer",
                            step,
                        )?);
                    }
                    "statement" | "sql" => {
                        if !matches!(name, "sql.rows" | "sql.exec") {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("{name} does not accept \"{k}=\" argument."),
                                None,
                                step,
                            ));
                        }
                        stmt_arg_ptr = Some(parse_shorthand_pointer(
                            v,
                            section,
                            "statement_argument_pointer",
                            step,
                        )?);
                    }
                    "params" | "parameters" => {
                        if !matches!(name, "sql.rows" | "sql.exec") {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("{name} does not accept \"{k}=\" argument."),
                                None,
                                step,
                            ));
                        }
                        if v != "null" {
                            params_arg_ptr = Some(parse_shorthand_pointer(
                                v,
                                section,
                                "parameters_argument_pointer",
                                step,
                            )?);
                        }
                    }
                    "mode" => {
                        if !matches!(name, "sql.rows" | "sql.exec") {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("{name} does not accept \"mode=\" argument."),
                                None,
                                step,
                            ));
                        }
                        mode_arg = Some(unquote_arg(v).to_string());
                    }
                    "result" => {
                        if name == "port.write" {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                "port.write shorthand does not accept \"result=\"; use a binding object to customize result_template.",
                                None,
                                step,
                            ));
                        }
                        if result_arg.is_some() {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("Duplicate \"result=\" argument in \"{trimmed}\"."),
                                None,
                                step,
                            ));
                        }
                        result_arg = Some(v.to_string());
                    }
                    other => {
                        return Err(ScenarioRefusal::new(
                            "invalid-simulation-binding",
                            section,
                            format!(
                                "Unknown argument \"{other}\" in simulation shorthand \"{trimmed}\"."
                            ),
                            None,
                            step,
                        ));
                    }
                }
            } else if idx == 0 && world_ptr.is_none() {
                world_ptr = Some(parse_shorthand_pointer(
                    part,
                    section,
                    "world_pointer",
                    step,
                )?);
            } else {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!(
                        "Unexpected positional argument \"{part}\" in simulation shorthand \"{trimmed}\"."
                    ),
                    None,
                    step,
                ));
            }
        }
    }

    match name {
        "kv.get" => {
            let key = key_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "kv.get shorthand requires key=/pointer (e.g. \"kv.get(key=/key)\" or \"kv.get(/path, key=/key)\").",
                    None,
                    step,
                )
            })?;
            let (tmpl, rptr) =
                default_result_slot(result_arg.as_deref(), Some("value"), false, section, step)?;
            Ok(build_state_exact_obj(
                "key-value.get",
                world_ptr.as_deref().unwrap_or(""),
                Some(&key),
                None,
                None,
                tmpl,
                rptr,
            ))
        }
        "kv.put" => {
            let key = key_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "kv.put shorthand requires key=/pointer and value=/pointer (e.g. \"kv.put(key=/key, value=/value)\").",
                    None,
                    step,
                )
            })?;
            let val = value_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "kv.put shorthand requires value=/pointer (e.g. \"kv.put(key=/key, value=/value)\").",
                    None,
                    step,
                )
            })?;
            let (tmpl, rptr) =
                default_result_slot(result_arg.as_deref(), Some("value"), true, section, step)?;
            Ok(build_state_exact_obj(
                "key-value.put",
                world_ptr.as_deref().unwrap_or(""),
                Some(&key),
                Some(&val),
                None,
                tmpl,
                rptr,
            ))
        }
        "world.read" => {
            let wp = world_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "world.read shorthand requires a world pointer (e.g. \"world.read(/path)\").",
                    None,
                    step,
                )
            })?;
            let (tmpl, rptr) =
                default_result_slot(result_arg.as_deref(), Some("value"), false, section, step)?;
            Ok(build_state_exact_obj(
                "world.read",
                &wp,
                None,
                None,
                None,
                tmpl,
                rptr,
            ))
        }
        "world.write" => {
            let wp = world_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "world.write shorthand requires a world pointer (e.g. \"world.write(/path, value=/value)\").",
                    None,
                    step,
                )
            })?;
            let (tmpl, rptr) =
                default_result_slot(result_arg.as_deref(), Some("value"), true, section, step)?;
            Ok(build_state_exact_obj(
                "world.write",
                &wp,
                None,
                value_ptr.as_deref(),
                None,
                tmpl,
                rptr,
            ))
        }
        "collection.get" | "collection.get-or-null" => {
            let wp = world_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!("{name} shorthand requires a world pointer (e.g. \"{name}(/items)\")."),
                    None,
                    step,
                )
            })?;
            let (tmpl, rptr) =
                default_result_slot(result_arg.as_deref(), Some("value"), false, section, step)?;
            Ok(build_state_exact_obj(
                name,
                &wp,
                Some(key_ptr.as_deref().unwrap_or("/id")),
                None,
                Some(item_key_ptr.as_deref().unwrap_or("/id")),
                tmpl,
                rptr,
            ))
        }
        "collection.merge" => {
            let wp = world_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "collection.merge shorthand requires a world pointer (e.g. \"collection.merge(/items)\").",
                    None,
                    step,
                )
            })?;
            let (tmpl, rptr) =
                default_result_slot(result_arg.as_deref(), None, true, section, step)?;
            Ok(build_state_exact_obj(
                "collection.merge",
                &wp,
                Some(key_ptr.as_deref().unwrap_or("/id")),
                Some(value_ptr.as_deref().unwrap_or("/value")),
                Some(item_key_ptr.as_deref().unwrap_or("/id")),
                tmpl,
                rptr,
            ))
        }
        "blob.read" | "blob.stat" => {
            let wp = world_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!("{name} shorthand requires a world pointer (e.g. \"{name}(/files)\")."),
                    None,
                    step,
                )
            })?;
            let (tmpl, rptr) =
                default_result_slot(result_arg.as_deref(), Some("value"), false, section, step)?;
            Ok(build_blob_exact_obj(
                name,
                &wp,
                path_arg_ptr.as_deref().unwrap_or("/path"),
                None,
                tmpl,
                rptr,
            ))
        }
        "blob.write" => {
            let wp = world_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "blob.write shorthand requires a world pointer (e.g. \"blob.write(/files)\").",
                    None,
                    step,
                )
            })?;
            let (tmpl, rptr) =
                default_result_slot(result_arg.as_deref(), None, true, section, step)?;
            Ok(build_blob_exact_obj(
                "blob.write",
                &wp,
                path_arg_ptr.as_deref().unwrap_or("/path"),
                Some(content_arg_ptr.as_deref().unwrap_or("/content")),
                tmpl,
                rptr,
            ))
        }
        "sql.rows" | "sql.exec" => {
            let wp = world_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!("{name} shorthand requires a world pointer (e.g. \"{name}(/db)\")."),
                    None,
                    step,
                )
            })?;
            let mode =
                mode_arg
                    .as_deref()
                    .unwrap_or(if name == "sql.rows" { "rows" } else { "empty" });
            if !SQL_RESULT_MODES.contains(&mode) {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.result_mode"),
                    format!("Unsupported SQL result_mode \"{mode}\"."),
                    None,
                    step,
                ));
            }
            let (tmpl, rptr) = if mode == "empty" {
                default_result_slot(result_arg.as_deref(), None, true, section, step)?
            } else {
                default_result_slot(result_arg.as_deref(), Some(""), false, section, step)?
            };
            let mut obj = ExactObj::new();
            obj.insert("action".into(), ExactJson::Str("sql.execute".into()));
            obj.insert("world_pointer".into(), ExactJson::Str(wp));
            obj.insert(
                "statement_argument_pointer".into(),
                ExactJson::Str(stmt_arg_ptr.unwrap_or_else(|| "/sql".into())),
            );
            obj.insert(
                "parameters_argument_pointer".into(),
                params_arg_ptr
                    .map(ExactJson::Str)
                    .unwrap_or(ExactJson::Null),
            );
            obj.insert("result_mode".into(), ExactJson::Str(mode.to_string()));
            obj.insert("result_template".into(), tmpl);
            obj.insert("result_value_pointer".into(), rptr);
            Ok(ExactJson::Object(obj))
        }
        "port.write" => {
            let wp = world_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "port.write shorthand requires a world pointer (e.g. \"port.write(/log)\").",
                    None,
                    step,
                )
            })?;
            let mut obj = ExactObj::new();
            obj.insert("action".into(), ExactJson::Str("port.write".into()));
            obj.insert("world_pointer".into(), ExactJson::Str(wp));
            obj.insert("result_template".into(), ok_true_obj());
            Ok(ExactJson::Object(obj))
        }
        _ => unreachable!(),
    }
}

/// Normalize a single simulation binding (`ExactJson`) across ALL 10 binding families:
/// 1. Expands 1-line compact string shorthands.
/// 2. Auto-fills forgiving defaults across `key-value.*`, `world.*`, `collection.*`,
///    `blob.*`, `fixture.lookup`, `sql.execute`, `clock.now`, `compute`, `port.write`,
///    and `fake.prompt`/`http.prompt`/`port.prompt`.
///
/// Returns `(normalized, changed)`.
pub(crate) fn normalize_simulation_binding_exact(
    raw: &ExactJson,
    section: &str,
    step: Option<usize>,
) -> Result<(ExactJson, bool), ScenarioRefusal> {
    if let Some(s) = raw.as_str() {
        if !is_shorthand_candidate(s) {
            return Ok((raw.clone(), false));
        }
        let expanded = expand_simulation_shorthand_exact(s, section, step)?;
        return Ok((expanded, true));
    }
    let Some(obj) = raw.as_object() else {
        return Ok((raw.clone(), false));
    };
    let Some(action) = obj.get("action").and_then(ExactJson::as_str) else {
        return Ok((raw.clone(), false));
    };

    if action == "port.write" {
        let has_unused_null = obj
            .iter()
            .any(|(k, v)| UNUSED_PORT_POINTERS.contains(&k.as_str()) && v.is_null());
        let missing_tmpl = !obj.contains_key("result_template");
        if !has_unused_null && !missing_tmpl {
            return Ok((raw.clone(), false));
        }
        let mut out = ExactObj::new();
        for (k, v) in obj.js_ordered_entries() {
            if !(UNUSED_PORT_POINTERS.contains(&k) && v.is_null()) {
                out.insert(k.to_string(), v.clone());
            }
        }
        if missing_tmpl {
            out.insert("result_template".into(), ok_true_obj());
        }
        return Ok((ExactJson::Object(out), true));
    }

    if is_state_action(action) {
        let auto = auto_null_state_fields(action, obj.contains_key("result_template"));
        let needs_collection_key =
            is_collection_action(action) && !obj.contains_key("item_key_pointer");
        if !auto.iter().any(|k| !obj.contains_key(k)) && !needs_collection_key {
            return Ok((raw.clone(), false));
        }
        let mut out = ExactObj::new();
        for &field in STATE_FIELDS {
            if let Some(val) = obj.get(field) {
                out.insert(field.to_string(), val.clone());
            } else if field == "item_key_pointer" && is_collection_action(action) {
                out.insert(field.to_string(), ExactJson::Str("/id".into()));
            } else if auto.contains(&field) {
                out.insert(field.to_string(), ExactJson::Null);
            }
        }
        for (k, v) in obj.js_ordered_entries() {
            if !STATE_FIELDS.contains(&k) {
                out.insert(k.to_string(), v.clone());
            }
        }
        return Ok((ExactJson::Object(out), true));
    }

    if is_blob_action(action) {
        let is_write = action == "blob.write";
        let missing_path = !obj.contains_key("path_argument_pointer");
        let missing_content = !obj.contains_key("content_argument_pointer");
        let missing_tmpl = !obj.contains_key("result_template");
        let missing_rptr = !obj.contains_key("result_value_pointer");
        let fill_result = if is_write {
            missing_tmpl || missing_rptr
        } else {
            missing_tmpl && missing_rptr
        };
        if !missing_path && !missing_content && !fill_result {
            return Ok((raw.clone(), false));
        }
        let mut out = ExactObj::new();
        for &field in BLOB_FIELDS {
            if let Some(val) = obj.get(field) {
                out.insert(field.to_string(), val.clone());
            } else {
                match field {
                    "path_argument_pointer" => {
                        out.insert(field.to_string(), ExactJson::Str("/path".into()));
                    }
                    "content_argument_pointer" => {
                        out.insert(
                            field.to_string(),
                            if is_write {
                                ExactJson::Str("/content".into())
                            } else {
                                ExactJson::Null
                            },
                        );
                    }
                    "result_template" if fill_result => {
                        out.insert(
                            field.to_string(),
                            if is_write {
                                ok_true_obj()
                            } else {
                                single_null_field_obj("value")
                            },
                        );
                    }
                    "result_value_pointer" if fill_result => {
                        out.insert(
                            field.to_string(),
                            if is_write {
                                ExactJson::Null
                            } else {
                                ExactJson::Str("/value".into())
                            },
                        );
                    }
                    _ => {}
                }
            }
        }
        for (k, v) in obj.js_ordered_entries() {
            if !BLOB_FIELDS.contains(&k) {
                out.insert(k.to_string(), v.clone());
            }
        }
        return Ok((ExactJson::Object(out), true));
    }

    if action == "fixture.lookup" {
        let indexed = obj.contains_key("world_pointer");
        let missing_tmpl = !obj.contains_key("result_template");
        let missing_rptr = !obj.contains_key("result_value_pointer");
        let needs_call_index = indexed
            && obj
                .get("cases")
                .and_then(ExactJson::as_array)
                .is_some_and(|cases| {
                    cases.iter().any(|c| {
                        c.as_object()
                            .is_some_and(|co| !co.contains_key("call_index"))
                    })
                });
        if !missing_tmpl && !missing_rptr && !needs_call_index {
            return Ok((raw.clone(), false));
        }
        let mut out = obj.clone();
        if missing_tmpl {
            out.insert("result_template".into(), ExactJson::Null);
        }
        if missing_rptr {
            out.insert("result_value_pointer".into(), ExactJson::Str(String::new()));
        }
        if needs_call_index {
            if let Some(cases) = obj.get("cases").and_then(ExactJson::as_array) {
                let next_cases: Vec<ExactJson> = cases
                    .iter()
                    .enumerate()
                    .map(|(i, c)| {
                        if let Some(co) = c.as_object() {
                            if !co.contains_key("call_index") {
                                let mut nc = co.clone();
                                nc.insert("call_index".into(), ExactJson::Int((i + 1) as i64));
                                return ExactJson::Object(nc);
                            }
                        }
                        c.clone()
                    })
                    .collect();
                out.insert("cases".into(), ExactJson::Array(next_cases));
            }
        }
        return Ok((ExactJson::Object(out), true));
    }

    if action == "sql.execute" {
        let dynamic = obj.contains_key("statement_argument_pointer");
        let mode_is_empty = obj.get("result_mode").and_then(ExactJson::as_str) == Some("empty");
        let missing_params = dynamic && !obj.contains_key("parameters_argument_pointer");
        let missing_mode = dynamic && !obj.contains_key("result_mode");
        let missing_tmpl = !obj.contains_key("result_template");
        let missing_rptr = !obj.contains_key("result_value_pointer");
        let fill_result = if mode_is_empty {
            missing_tmpl || missing_rptr
        } else {
            missing_tmpl && missing_rptr
        };
        if !missing_params && !missing_mode && !fill_result {
            return Ok((raw.clone(), false));
        }
        let mut out = obj.clone();
        if missing_params {
            out.insert("parameters_argument_pointer".into(), ExactJson::Null);
        }
        if missing_mode {
            out.insert("result_mode".into(), ExactJson::Str("native".into()));
        }
        if fill_result {
            if mode_is_empty {
                if missing_tmpl {
                    out.insert("result_template".into(), ok_true_obj());
                }
                if missing_rptr {
                    out.insert("result_value_pointer".into(), ExactJson::Null);
                }
            } else {
                out.insert("result_template".into(), ExactJson::Null);
                out.insert("result_value_pointer".into(), ExactJson::Str(String::new()));
            }
        }
        return Ok((ExactJson::Object(out), true));
    }

    if matches!(action, "clock.now" | "compute") {
        let missing_both =
            !obj.contains_key("result_template") && !obj.contains_key("result_value_pointer");
        if !missing_both {
            return Ok((raw.clone(), false));
        }
        let field = if action == "clock.now" {
            "now"
        } else {
            "value"
        };
        let mut out = obj.clone();
        out.insert("result_template".into(), single_null_field_obj(field));
        out.insert(
            "result_value_pointer".into(),
            ExactJson::Str(format!("/{field}")),
        );
        return Ok((ExactJson::Object(out), true));
    }

    if is_adapter_action(action) && obj.contains_key("target") && obj.contains_key("operation") {
        let missing_any = [
            "max_calls",
            "request_template",
            "request_mapping",
            "response_template",
            "response_mapping",
        ]
        .iter()
        .any(|k| !obj.contains_key(k));
        if !missing_any {
            return Ok((raw.clone(), false));
        }
        let mut out = ExactObj::new();
        for &field in ADAPTER_FIELDS {
            if let Some(val) = obj.get(field) {
                out.insert(field.to_string(), val.clone());
            } else {
                match field {
                    "max_calls" => out.insert(field.to_string(), ExactJson::Int(10)),
                    "request_template" | "response_template" => {
                        out.insert(field.to_string(), ExactJson::Null);
                    }
                    "request_mapping" | "response_mapping" => {
                        out.insert(field.to_string(), identity_mapping_array());
                    }
                    _ => {}
                }
            }
        }
        for (k, v) in obj.js_ordered_entries() {
            if !ADAPTER_FIELDS.contains(&k) {
                out.insert(k.to_string(), v.clone());
            }
        }
        return Ok((ExactJson::Object(out), true));
    }

    Ok((raw.clone(), false))
}

/// Normalize all entries in a top-level `simulation` object (`ExactJson`).
pub(crate) fn normalize_simulation_map_exact(
    sim: &ExactJson,
) -> Result<(ExactJson, bool), ScenarioRefusal> {
    let Some(obj) = sim.as_object() else {
        return Ok((sim.clone(), false));
    };
    let mut out = ExactObj::new();
    let mut changed = false;
    for (op, val) in obj.js_ordered_entries() {
        let sec = format!("simulation.{op}");
        let (norm, entry_changed) = normalize_simulation_binding_exact(val, &sec, None)?;
        changed |= entry_changed;
        out.insert(op.to_string(), norm);
    }
    if changed {
        Ok((ExactJson::Object(out), true))
    } else {
        Ok((sim.clone(), false))
    }
}

/// Normalize `binding` entries inside a step's `simulation_overrides` array (`ExactJson`).
pub(crate) fn normalize_simulation_overrides_exact(
    overrides: &ExactJson,
    section: &str,
    step: Option<usize>,
) -> Result<(ExactJson, bool), ScenarioRefusal> {
    let Some(arr) = overrides.as_array() else {
        return Ok((overrides.clone(), false));
    };
    let mut out = Vec::with_capacity(arr.len());
    let mut changed = false;
    for (idx, item) in arr.iter().enumerate() {
        if let Some(o_obj) = item.as_object() {
            if let Some(binding) = o_obj.get("binding") {
                let b_sec = format!("{section}[{idx}].binding");
                let (norm, b_changed) = normalize_simulation_binding_exact(binding, &b_sec, step)?;
                if b_changed {
                    changed = true;
                    let mut next = o_obj.clone();
                    next.insert("binding".into(), norm);
                    out.push(ExactJson::Object(next));
                    continue;
                }
            }
        }
        out.push(item.clone());
    }
    if changed {
        Ok((ExactJson::Array(out), true))
    } else {
        Ok((overrides.clone(), false))
    }
}

fn format_field_list(items: &[&str]) -> String {
    let quoted: Vec<String> = items.iter().map(|k| format!("\"{k}\"")).collect();
    format!("[{}]", quoted.join(", "))
}

fn require_pointer<'a>(
    binding: &'a Value,
    section: &str,
    field: &str,
    step: Option<usize>,
) -> Result<&'a str, ScenarioRefusal> {
    match binding.get(field).and_then(Value::as_str) {
        Some(ptr) if is_valid_rfc6901_pointer(ptr) => Ok(ptr),
        Some(ptr) => Err(ScenarioRefusal::new(
            "invalid-pointer",
            format!("{section}.{field}"),
            format!("{section}.{field} must be a valid RFC 6901 JSON pointer (got \"{ptr}\")."),
            Some(
                "Use \"\" for root or a JSON pointer starting with \"/\" with valid ~0/~1 escapes."
                    .into(),
            ),
            step,
        )),
        None => Err(ScenarioRefusal::new(
            "invalid-pointer",
            format!("{section}.{field}"),
            format!("{section}.{field} must be a valid RFC 6901 JSON pointer string."),
            Some("Provide a JSON pointer string (\"\" for root or \"/field\").".into()),
            step,
        )),
    }
}

fn validate_binding_fields(
    fields: &Map<String, Value>,
    kind: BindingKind,
    indexed: bool,
    action: &str,
    section: &str,
    legacy_reason: bool,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let mut expected = match kind {
        BindingKind::Compute | BindingKind::Clock => COMPUTE_FIELDS.to_vec(),
        BindingKind::Fixture => FIXTURE_FIELDS.to_vec(),
        BindingKind::Blob => BLOB_FIELDS.to_vec(),
        BindingKind::Port => PORT_FIELDS.to_vec(),
        _ => STATE_FIELDS.to_vec(),
    };
    if indexed {
        expected.push("world_pointer");
        if fields.contains_key("log_world_pointer") {
            expected.push("log_world_pointer");
        }
    }
    let mut extra = Vec::new();
    for (name, value) in fields {
        if (legacy_reason && name == "bypass_reason")
            || (kind == BindingKind::Port
                && value.is_null()
                && UNUSED_PORT_POINTERS.contains(&name.as_str()))
        {
            continue;
        }
        if !expected.contains(&name.as_str()) {
            extra.push(name.as_str());
        }
    }
    let mut missing: Vec<&str> = expected
        .iter()
        .copied()
        .filter(|key| !fields.contains_key(*key))
        .collect();
    if extra.is_empty() && missing.is_empty() {
        return Ok(());
    }
    extra.sort_unstable();
    missing.sort_unstable();
    let guidance = match kind {
        BindingKind::Port => {
            " port.write accepts action, world_pointer and result_template; unused key/value/item/result pointer fields must be absent or null."
        }
        BindingKind::Fixture => {
            " fixture.lookup requires action, cases, result_template and result_value_pointer (plus world_pointer when indexed); use result_template null and result_value_pointer \"\" for a complete root reply."
        }
        _ => "",
    };
    Err(ScenarioRefusal::new(
        "invalid-simulation-binding",
        section,
        format!(
            "{action} binding has unexpected fields {} and missing fields {}.{guidance}",
            format_field_list(&extra),
            format_field_list(&missing),
        ),
        None,
        step,
    ))
}

fn first_nonfinite_float(value: &Value) -> Option<&'static str> {
    let mut pending = vec![value];
    while let Some(val) = pending.pop() {
        match val {
            Value::Array(items) => pending.extend(items.iter().rev()),
            Value::Object(fields) => pending.extend(fields.values().rev()),
            Value::Number(number)
                if number.is_f64() && !number.as_f64().is_some_and(f64::is_finite) =>
            {
                return Some(if number.to_string().starts_with('-') {
                    "-inf"
                } else {
                    "inf"
                });
            }
            _ => {}
        }
    }
    None
}

fn validate_result_slot(
    binding: &Value,
    section: &str,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let Some(rvp) = binding.get("result_value_pointer") else {
        return Ok(());
    };
    if rvp.is_null() {
        return Ok(());
    }
    let ptr = require_pointer(binding, section, "result_value_pointer", step)?;
    if let Some(template) = binding.get("result_template") {
        if template.pointer(ptr).is_none() {
            return Err(ScenarioRefusal::new(
                "impossible-result-value-pointer",
                format!("{section}.result_value_pointer"),
                format!(
                    "{section}.result_value_pointer \"{ptr}\" does not resolve inside result_template."
                ),
                Some(
                    "Ensure result_template contains the placeholder path named by result_value_pointer (or use result_template: null with result_value_pointer: \"\").".into(),
                ),
                step,
            ));
        }
    }
    Ok(())
}

fn world_has_unresolved_seed(world: &Value) -> bool {
    world.as_object().is_some_and(|o| {
        o.contains_key("$seed")
            || o.contains_key("$use")
            || o.contains_key("$from")
            || o.contains_key("$ref")
    })
}

fn lookup_world_value<'a>(world: &'a Value, ptr: &str) -> Option<&'a Value> {
    if let Some(val) = world.pointer(ptr) {
        return Some(val);
    }
    if let Some(set_obj) = world.get("set").and_then(Value::as_object) {
        if let Some(val) = set_obj.get(ptr) {
            return Some(val);
        }
    }
    None
}

fn is_valid_clock_instant(value: &Value) -> bool {
    if let Some(text) = value.as_str() {
        static UTC_RE: OnceLock<Regex> = OnceLock::new();
        let re = UTC_RE.get_or_init(|| {
            Regex::new(
                r"\A([0-9]{4})-([0-9]{2})-([0-9]{2})T([0-9]{2}):([0-9]{2}):([0-5][0-9])(?:\.[0-9]{1,6})?(?:Z|\+00:00)\z",
            )
            .expect("fixed UTC timestamp regex")
        });
        let Some(caps) = re.captures(text) else {
            return false;
        };
        let year: u32 = caps[1].parse().unwrap_or(0);
        let month: u32 = caps[2].parse().unwrap_or(0);
        let day: u32 = caps[3].parse().unwrap_or(0);
        let hour: u32 = caps[4].parse().unwrap_or(99);
        let minute: u32 = caps[5].parse().unwrap_or(99);
        let second: u32 = caps[6].parse().unwrap_or(99);
        let leap =
            (year.is_multiple_of(4) && !year.is_multiple_of(100)) || year.is_multiple_of(400);
        let max_day = match month {
            1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
            4 | 6 | 9 | 11 => 30,
            2 if leap => 29,
            2 => 28,
            _ => return false,
        };
        (1..=9999).contains(&year)
            && (1..=max_day).contains(&day)
            && hour <= 23
            && minute <= 59
            && second <= 59
    } else if let Some(raw) = value.as_f64().filter(|v| v.is_finite()) {
        (-62_135_596_801.0..=253_402_300_800.0).contains(&raw)
    } else {
        false
    }
}

fn is_safe_sql_schema_path(path: &str) -> bool {
    if path.is_empty()
        || !path.ends_with(".sql")
        || path.starts_with('/')
        || path.contains('\\')
        || path.contains('\0')
        || (path.len() >= 2
            && path.as_bytes()[0].is_ascii_alphabetic()
            && path.as_bytes()[1] == b':')
    {
        return false;
    }
    !path
        .split('/')
        .any(|seg| seg.is_empty() || seg == "." || seg == "..")
}

fn is_valid_sql_identifier(name: &str) -> bool {
    let bytes = name.as_bytes();
    !bytes.is_empty()
        && (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        && bytes[1..]
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

fn strip_leading_sql_comments(source: &str) -> &str {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r"(?s)\A(?:[\s\x1c-\x1f]+|--[^\n]*(?:\n|$)|/\*.*?\*/)*").expect("sql comment re")
    });
    let end = re.find(source).map_or(0, |m| m.end());
    &source[end..]
}

fn is_valid_sql_ddl_statement(stmt: &str) -> bool {
    static CREATE_RE: OnceLock<Regex> = OnceLock::new();
    if stmt.len() > 4096 || stmt.contains('\0') {
        return false;
    }
    let trimmed = strip_leading_sql_comments(stmt).trim();
    if trimmed.is_empty() {
        return false;
    }
    CREATE_RE
        .get_or_init(|| {
            Regex::new(r"(?i)\ACREATE[\s\x1c-\x1f]+(?:TABLE|(?:UNIQUE[\s\x1c-\x1f]+)?INDEX)\b")
                .expect("sql create re")
        })
        .is_match(trimmed)
}

type FileReader<'a> = dyn FnMut(&str) -> Option<String> + 'a;

fn validate_sql_world_state(
    state: &Value,
    mut read_file: Option<&mut FileReader<'_>>,
) -> Result<(), String> {
    if state.is_null() || state.is_string() {
        return Ok(());
    }
    let Some(obj) = state.as_object() else {
        return Err(
            "a SQL seed object {\"schema\"|\"schema_paths\": [...], \"rows\": {...}} or snapshot"
                .into(),
        );
    };
    if obj.len() == 2 && obj.contains_key("snapshot") && obj.contains_key("rows") {
        let snap_ok = obj["snapshot"].is_null() || obj["snapshot"].is_string();
        if snap_ok && obj["rows"].is_object() {
            return Ok(());
        }
        return Err("a valid SQL snapshot projection {\"snapshot\", \"rows\"}".into());
    }
    if obj
        .keys()
        .any(|k| !matches!(k.as_str(), "schema" | "schema_paths" | "rows"))
    {
        return Err(
            "a SQL seed object with only \"schema\", \"schema_paths\", and \"rows\" keys".into(),
        );
    }
    let Some(rows_map) = obj.get("rows").and_then(Value::as_object) else {
        return Err("a SQL seed object with a \"rows\" map of table names to row arrays".into());
    };
    let mut total_rows = 0usize;
    for (table, items) in rows_map {
        if !is_valid_sql_identifier(table) {
            return Err(format!("invalid SQL seed table name \"{table}\""));
        }
        let Some(arr) = items.as_array() else {
            return Err(format!("SQL seed rows[\"{table}\"] must be an array"));
        };
        if arr.iter().any(|row| !row.is_object()) {
            return Err(format!(
                "SQL seed rows[\"{table}\"] entries must be JSON objects"
            ));
        }
        total_rows += arr.len();
    }
    if total_rows > 1000 {
        return Err("SQL seed rows must contain at most 1000 rows in total".into());
    }

    let mut schema_count = 0usize;
    if let Some(schema_val) = obj.get("schema") {
        let Some(arr) = schema_val.as_array() else {
            return Err("SQL seed \"schema\" must be an array of CREATE DDL strings".into());
        };
        if arr.len() > 100 {
            return Err("SQL seed \"schema\" must contain at most 100 statements".into());
        }
        for stmt in arr {
            let Some(s) = stmt.as_str() else {
                return Err("SQL seed \"schema\" entries must be strings".into());
            };
            if !is_valid_sql_ddl_statement(s) {
                return Err(format!(
                    "SQL seed \"schema\" statement must be a CREATE TABLE or CREATE [UNIQUE] INDEX statement (<= 4096 chars): \"{s}\""
                ));
            }
        }
        schema_count += arr.len();
    }
    if let Some(paths_val) = obj.get("schema_paths") {
        let Some(arr) = paths_val.as_array() else {
            return Err("SQL seed \"schema_paths\" must be an array of .sql paths".into());
        };
        if arr.len() > 100 {
            return Err("SQL seed \"schema_paths\" must contain at most 100 paths".into());
        }
        let mut seen = HashSet::new();
        for p in arr {
            let Some(ps) = p.as_str() else {
                return Err("SQL seed \"schema_paths\" entries must be strings".into());
            };
            if !is_safe_sql_schema_path(ps) {
                return Err(format!(
                    "SQL seed schema_paths entry \"{ps}\" must be a safe repo-relative .sql path"
                ));
            }
            if !seen.insert(ps) {
                return Err(format!(
                    "SQL seed schema_paths contains duplicate path \"{ps}\""
                ));
            }
            if let Some(rf) = read_file.as_deref_mut() {
                if rf(ps).is_none() {
                    return Err(format!(
                        "SQL seed schema_paths entry \"{ps}\" does not exist in the repository"
                    ));
                }
            }
        }
        schema_count += arr.len();
    }
    if schema_count == 0 {
        return Err("SQL seed requires a non-empty \"schema\" or \"schema_paths\" array".into());
    }
    Ok(())
}

fn pointer_tokens(ptr: &str) -> Vec<String> {
    if ptr.is_empty() {
        return Vec::new();
    }
    ptr[1..]
        .split('/')
        .map(|part| part.replace("~1", "/").replace("~0", "~"))
        .collect()
}

fn validate_world_container(
    world: Option<&Value>,
    ptr: &str,
    section: &str,
    field: &str,
    description: &str,
    predicate: impl Fn(&Value) -> bool,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let Some(world) = world else {
        return Ok(());
    };
    if !world.is_object() {
        return Ok(());
    }
    let unresolved_seed = world_has_unresolved_seed(world);
    match lookup_world_value(world, ptr) {
        Some(val) if predicate(val) => Ok(()),
        Some(_) => Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.{field}"),
            format!("initial_world at \"{ptr}\" must be {description}."),
            None,
            step,
        )),
        None if unresolved_seed => Ok(()),
        None => Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.{field}"),
            format!("initial_world is missing \"{ptr}\" (must be {description})."),
            None,
            step,
        )),
    }
}

fn validate_adapter_mapping(
    template: &Value,
    mapping: &Value,
    section: &str,
    dir: &str,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let Some(rows) = mapping.as_array() else {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.{dir}_mapping"),
            format!("{dir}_mapping must be a JSON array."),
            None,
            step,
        ));
    };
    if rows.len() > 128 {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.{dir}_mapping"),
            format!("{dir}_mapping must have at most 128 entries."),
            None,
            step,
        ));
    }
    let mut targets: Vec<Vec<String>> = Vec::with_capacity(rows.len());
    for (idx, row) in rows.iter().enumerate() {
        let row_sec = format!("{section}.{dir}_mapping[{idx}]");
        let Some(ro) = row.as_object() else {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                row_sec,
                format!("{dir}_mapping[{idx}] must be a JSON object."),
                None,
                step,
            ));
        };
        if let Some(mode) = ro.get("mode") {
            if !matches!(mode.as_str(), Some("static" | "runtime-checked")) {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{row_sec}.mode"),
                    "Adapter mapping \"mode\" must be \"static\" or \"runtime-checked\".",
                    None,
                    step,
                ));
            }
        }
        let mut expected: Vec<&str> = vec!["from", "to"];
        if ro.contains_key("transform") {
            match ro.get("transform").and_then(Value::as_str) {
                Some("json.decode") => {
                    expected.extend(["transform", "decoded_schema", "select"]);
                }
                Some("object.entries") => {
                    expected.extend(["transform", "keys"]);
                }
                Some("json.encode" | "bytes.encode" | "bytes.decode") => {
                    expected.push("transform");
                }
                _ => {
                    return Err(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        format!("{row_sec}.transform"),
                        "Adapter mapping \"transform\" must be one of: \"json.decode\", \"json.encode\", \"object.entries\", \"bytes.encode\", \"bytes.decode\" (never null).",
                        None,
                        step,
                    ));
                }
            }
        }
        if ro.contains_key("mode") {
            expected.push("mode");
        }
        let mut extra: Vec<&str> = ro
            .keys()
            .map(String::as_str)
            .filter(|k| !expected.contains(k))
            .collect();
        let mut missing: Vec<&str> = expected
            .iter()
            .copied()
            .filter(|k| !ro.contains_key(*k))
            .collect();
        if !extra.is_empty() || !missing.is_empty() {
            extra.sort_unstable();
            missing.sort_unstable();
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                row_sec,
                format!(
                    "{dir}_mapping[{idx}] has unexpected fields {} and missing fields {}.",
                    format_field_list(&extra),
                    format_field_list(&missing),
                ),
                None,
                step,
            ));
        }
        if ro.get("transform").and_then(Value::as_str) == Some("json.decode") {
            if !ro.get("decoded_schema").is_some_and(Value::is_object) {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{row_sec}.decoded_schema"),
                    "json.decode transform requires a JSON Schema object in \"decoded_schema\".",
                    None,
                    step,
                ));
            }
            require_pointer(row, &row_sec, "select", step)?;
        }
        if ro.get("transform").and_then(Value::as_str) == Some("object.entries") {
            let valid_keys = ro.get("keys").and_then(Value::as_array).is_some_and(|ks| {
                !ks.is_empty() && ks.iter().all(|k| k.as_str().is_some_and(|s| !s.is_empty()))
            });
            if !valid_keys {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{row_sec}.keys"),
                    "object.entries transform requires a non-empty array of string keys.",
                    None,
                    step,
                ));
            }
        }
        require_pointer(row, &row_sec, "from", step)?;
        let to_ptr = require_pointer(row, &row_sec, "to", step)?;
        if template.pointer(to_ptr).is_none() {
            return Err(ScenarioRefusal::new(
                "impossible-result-value-pointer",
                format!("{row_sec}.to"),
                format!(
                    "{dir}_mapping[{idx}].to \"{to_ptr}\" does not resolve inside {dir}_template."
                ),
                None,
                step,
            ));
        }
        let to_tokens = pointer_tokens(to_ptr);
        if targets
            .iter()
            .any(|existing| existing.starts_with(&to_tokens) || to_tokens.starts_with(existing))
        {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{row_sec}.to"),
                format!(
                    "Overlapping {dir}_mapping destination \"{to_ptr}\" collides with an earlier mapping entry."
                ),
                None,
                step,
            ));
        }
        targets.push(to_tokens);
    }
    Ok(())
}

fn validate_fixture_cases_offline(
    cases: &Value,
    indexed: bool,
    section: &str,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    const MAX_CASES: usize = 1024;
    let Some(rows) = cases.as_array() else {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.cases"),
            "fixture.lookup \"cases\" must be a JSON array.",
            None,
            step,
        ));
    };
    if rows.len() > MAX_CASES {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.cases"),
            format!("fixture.lookup \"cases\" exceeds maximum of {MAX_CASES} entries."),
            None,
            step,
        ));
    }
    let required: &[&str] = if indexed {
        &["args", "call_index", "result"]
    } else {
        &["args", "result"]
    };
    let mut seen_indices: HashSet<u64> = HashSet::new();
    let mut seen_args: Vec<&Value> = Vec::with_capacity(rows.len());
    for (idx, row) in rows.iter().enumerate() {
        let place = format!("{section}.cases[{idx}]");
        let Some(fields) = row.as_object() else {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                place,
                format!(
                    "cases[{idx}] must be a JSON object with fields {}.",
                    format_field_list(required)
                ),
                None,
                step,
            ));
        };
        let mut extra: Vec<&str> = fields
            .keys()
            .map(String::as_str)
            .filter(|k| !required.contains(k))
            .collect();
        let mut missing: Vec<&str> = required
            .iter()
            .copied()
            .filter(|k| !fields.contains_key(*k))
            .collect();
        if !extra.is_empty() || !missing.is_empty() {
            extra.sort_unstable();
            missing.sort_unstable();
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                place,
                format!(
                    "cases[{idx}] has unexpected fields {} and missing fields {}.",
                    format_field_list(&extra),
                    format_field_list(&missing),
                ),
                None,
                step,
            ));
        }
        if !row["args"].is_object() {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{place}.args"),
                format!("cases[{idx}].args must be a JSON object."),
                None,
                step,
            ));
        }
        if let Some(nf) = first_nonfinite_float(&row["args"]) {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{place}.args"),
                format!("Out of range float values are not JSON compliant: {nf}"),
                None,
                step,
            ));
        }
        if let Some(nf) = first_nonfinite_float(&row["result"]) {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{place}.result"),
                format!("Out of range float values are not JSON compliant: {nf}"),
                None,
                step,
            ));
        }
        if indexed {
            let Some(ci) = row["call_index"]
                .as_u64()
                .filter(|n| (1..=MAX_CASES as u64).contains(n))
            else {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{place}.call_index"),
                    format!(
                        "cases[{idx}].call_index must be a one-based integer between 1 and {MAX_CASES}."
                    ),
                    None,
                    step,
                ));
            };
            if !seen_indices.insert(ci) {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{place}.call_index"),
                    format!("Duplicate fixture.lookup call_index {ci}."),
                    None,
                    step,
                ));
            }
        } else {
            if seen_args.iter().any(|prev| *prev == &row["args"]) {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{place}.args"),
                    format!("Duplicate fixture.lookup case args at cases[{idx}]."),
                    None,
                    step,
                ));
            }
            seen_args.push(&row["args"]);
        }
    }
    Ok(())
}

fn validate_sql_binding_offline(
    binding: &Value,
    fields: &Map<String, Value>,
    world: Option<&Value>,
    section: &str,
    step: Option<usize>,
    read_file: Option<&mut FileReader<'_>>,
) -> Result<(), ScenarioRefusal> {
    let dynamic = fields.contains_key("statement_argument_pointer");
    let expected: Vec<&str> = if dynamic {
        SQL_DYNAMIC_FIELDS.to_vec()
    } else {
        let mut f = SQL_FIXED_FIELDS.to_vec();
        if fields.contains_key("result_mode") {
            f.push("result_mode");
        }
        f
    };
    let mut extra: Vec<&str> = fields
        .keys()
        .map(String::as_str)
        .filter(|k| !expected.contains(k))
        .collect();
    let mut missing: Vec<&str> = expected
        .iter()
        .copied()
        .filter(|k| !fields.contains_key(*k))
        .collect();
    if !extra.is_empty() || !missing.is_empty() {
        extra.sort_unstable();
        missing.sort_unstable();
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            section,
            format!(
                "sql.execute binding has unexpected fields {} and missing fields {}.",
                format_field_list(&extra),
                format_field_list(&missing),
            ),
            None,
            step,
        ));
    }

    let wp = require_pointer(binding, section, "world_pointer", step)?;
    let mode = match binding.get("result_mode") {
        None => "native",
        Some(Value::String(m)) if SQL_RESULT_MODES.contains(&m.as_str()) => m.as_str(),
        _ => {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{section}.result_mode"),
                format!(
                    "sql.execute result_mode must be one of: {}.",
                    SQL_RESULT_MODES.join(", ")
                ),
                None,
                step,
            ));
        }
    };
    if dynamic {
        let sp = require_pointer(binding, section, "statement_argument_pointer", step)?;
        if sp.is_empty() {
            return Err(ScenarioRefusal::new(
                "invalid-pointer",
                format!("{section}.statement_argument_pointer"),
                "sql.execute statement_argument_pointer must be a non-empty JSON pointer (e.g. \"/sql\").",
                None,
                step,
            ));
        }
        if binding
            .get("parameters_argument_pointer")
            .is_some_and(|v| !v.is_null())
        {
            let pp = require_pointer(binding, section, "parameters_argument_pointer", step)?;
            if pp.is_empty() {
                return Err(ScenarioRefusal::new(
                    "invalid-pointer",
                    format!("{section}.parameters_argument_pointer"),
                    "sql.execute parameters_argument_pointer must be null or a non-empty JSON pointer.",
                    None,
                    step,
                ));
            }
        }
    } else {
        let stmt_ok = binding
            .get("statement")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.trim().is_empty() && s.len() <= 4096 && !s.contains(';'));
        if !stmt_ok {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{section}.statement"),
                "sql.execute \"statement\" must be a non-empty single SQL statement without ';' (<= 4096 chars).",
                None,
                step,
            ));
        }
    }
    if binding
        .get("result_value_pointer")
        .is_none_or(Value::is_null)
        && mode != "empty"
    {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.result_value_pointer"),
            format!(
                "sql.execute with result_mode \"{mode}\" requires a non-null result_value_pointer."
            ),
            None,
            step,
        ));
    }
    validate_result_slot(binding, section, step)?;
    if let Some(world_val) = world.filter(|w| w.is_object()) {
        let unresolved_seed = world_has_unresolved_seed(world_val);
        match lookup_world_value(world_val, wp) {
            Some(state) => {
                if let Err(reason) = validate_sql_world_state(state, read_file) {
                    return Err(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        format!("{section}.world_pointer"),
                        format!("initial_world at \"{wp}\": {reason}."),
                        None,
                        step,
                    ));
                }
            }
            None if unresolved_seed => {}
            None => {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.world_pointer"),
                    format!(
                        "initial_world is missing \"{wp}\" (must be a SQL seed object {{\"schema\"|\"schema_paths\": [...], \"rows\": {{...}}}} or snapshot)."
                    ),
                    None,
                    step,
                ));
            }
        }
    }
    Ok(())
}

fn validate_structural_binding_offline(
    operation: &str,
    raw_binding: &Value,
    world: Option<&Value>,
    section: &str,
    step: Option<usize>,
    read_file: Option<&mut FileReader<'_>>,
) -> Result<(), ScenarioRefusal> {
    let normalized = normalize_port_write_binding(raw_binding);
    let binding = &normalized;
    let Some(fields) = binding.as_object() else {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            section,
            format!("{section}: simulation binding must be a JSON object."),
            None,
            step,
        ));
    };

    let action_opt = binding.get("action").and_then(Value::as_str);
    if fields.contains_key("bypass_reason") {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.bypass_reason"),
            "Global bypass_reason is unsupported; use a criterion-scoped step simulation_override for deliberate failure simulation.",
            None,
            step,
        ));
    }

    let Some(action) = action_opt else {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            section,
            format!("{section}: simulation binding requires a string \"action\"."),
            None,
            step,
        ));
    };

    let kind = BindingKind::from_action(action);
    match kind {
        BindingKind::Unknown => {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{section}.action"),
                format!(
                    "Unknown simulation action \"{action}\". Supported actions: prompt.mapping-required, fake.prompt, http.prompt, port.prompt, service.prompt, compute, clock.now, fixture.lookup, sql.execute, blob.read|write|stat, port.write, world.read|write, collection.get|get-or-null|merge, key-value.get|put."
                ),
                None,
                step,
            ));
        }
        BindingKind::MappingRequired => {
            let valid_msg = binding
                .get("message")
                .and_then(Value::as_str)
                .is_some_and(|t| !t.trim().is_empty() && t.chars().count() <= 8192);
            if fields.len() != 2 || !valid_msg {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "prompt.mapping-required requires only \"action\" and a non-empty \"message\" up to 8192 characters.",
                    None,
                    step,
                ));
            }
            return Ok(());
        }
        BindingKind::Adapter => {
            let mut extra: Vec<&str> = fields
                .keys()
                .map(String::as_str)
                .filter(|k| !ADAPTER_FIELDS.contains(k))
                .collect();
            let mut missing: Vec<&str> = ADAPTER_FIELDS
                .iter()
                .copied()
                .filter(|k| !fields.contains_key(*k))
                .collect();
            if !extra.is_empty() || !missing.is_empty() {
                extra.sort_unstable();
                missing.sort_unstable();
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!(
                        "{action} binding has unexpected fields {} and missing fields {}.",
                        format_field_list(&extra),
                        format_field_list(&missing),
                    ),
                    None,
                    step,
                ));
            }
            let target_str = binding
                .get("target")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty());
            let op_str = binding
                .get("operation")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty());
            let (Some(target), Some(adapter_op)) = (target_str, op_str) else {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!(
                        "{action} requires non-empty string \"target\" and \"operation\" fields."
                    ),
                    None,
                    step,
                ));
            };
            if let Some(rf) = read_file {
                let norm_target = target.strip_prefix("./").unwrap_or(target);
                let Some(source) = rf(norm_target) else {
                    return Err(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        format!("{section}.target"),
                        format!("{action} target \"{target}\" does not exist in the repository."),
                        None,
                        step,
                    ));
                };
                let declared_ops = extract_prose_operations(&source);
                if !declared_ops.is_empty() && !declared_ops.contains(adapter_op) {
                    return Err(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        format!("{section}.operation"),
                        format!(
                            "{action} target \"{target}\" has no declared operation \"{adapter_op}\"."
                        ),
                        None,
                        step,
                    ));
                }
            }
            if !binding
                .get("max_calls")
                .and_then(Value::as_u64)
                .is_some_and(|n| (1..=20).contains(&n))
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.max_calls"),
                    format!("{action} max_calls must be an integer between 1 and 20."),
                    None,
                    step,
                ));
            }
            validate_adapter_mapping(
                &binding["request_template"],
                &binding["request_mapping"],
                section,
                "request",
                step,
            )?;
            validate_adapter_mapping(
                &binding["response_template"],
                &binding["response_mapping"],
                section,
                "response",
                step,
            )?;
            return Ok(());
        }
        BindingKind::Service => {
            if fields.len() != 1 {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "service.prompt accepts only the \"action\" field.",
                    None,
                    step,
                ));
            }
            return Ok(());
        }
        BindingKind::Sql => {
            return validate_sql_binding_offline(binding, fields, world, section, step, read_file);
        }
        _ => {}
    }

    let indexed = kind == BindingKind::Fixture && fields.contains_key("world_pointer");
    validate_binding_fields(fields, kind, indexed, action, section, false, step)?;

    match kind {
        BindingKind::Compute => {
            if !operation.starts_with("compute.") {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!(
                        "Simulation action \"compute\" can only bind a \"compute.*\" operation (got \"{operation}\")."
                    ),
                    None,
                    step,
                ));
            }
        }
        BindingKind::Clock => {
            if binding
                .get("result_value_pointer")
                .is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.result_value_pointer"),
                    "clock.now requires a non-null result_value_pointer.",
                    None,
                    step,
                ));
            }
            if let Some(clock_val) = world.and_then(|w| w.get("clock")) {
                let valid_clock = clock_val
                    .as_object()
                    .is_some_and(|co| co.get("now").is_none_or(is_valid_clock_instant));
                if !valid_clock {
                    return Err(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        format!("{section}.clock"),
                        "initial_world.clock must be an object whose optional \"now\" is an ISO-8601 UTC timestamp string or finite epoch seconds.",
                        None,
                        step,
                    ));
                }
            }
        }
        BindingKind::Fixture => {
            validate_fixture_cases_offline(&binding["cases"], indexed, section, step)?;
            if binding
                .get("result_value_pointer")
                .is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.result_value_pointer"),
                    "fixture.lookup requires a non-null string result_value_pointer (use \"\" with result_template: null for a complete root reply).",
                    None,
                    step,
                ));
            }
            if indexed {
                let wp = require_pointer(binding, section, "world_pointer", step)?;
                validate_world_container(
                    world,
                    wp,
                    section,
                    "world_pointer",
                    "an integer fixture counter between 0 and 1000",
                    |v| v.as_i64().is_some_and(|n| (0..=1000).contains(&n)),
                    step,
                )?;
                if fields.contains_key("log_world_pointer") {
                    let lwp = require_pointer(binding, section, "log_world_pointer", step)?;
                    validate_world_container(
                        world,
                        lwp,
                        section,
                        "log_world_pointer",
                        "a JSON array",
                        Value::is_array,
                        step,
                    )?;
                }
            }
        }
        BindingKind::Port => {
            let wp = require_pointer(binding, section, "world_pointer", step)?;
            validate_world_container(
                world,
                wp,
                section,
                "world_pointer",
                "a JSON array for port.write",
                Value::is_array,
                step,
            )?;
        }
        BindingKind::Blob => {
            let wp = require_pointer(binding, section, "world_pointer", step)?;
            validate_world_container(
                world,
                wp,
                section,
                "world_pointer",
                "a JSON object for blob storage",
                Value::is_object,
                step,
            )?;
            let path_ptr = require_pointer(binding, section, "path_argument_pointer", step)?;
            if path_ptr.is_empty() {
                return Err(ScenarioRefusal::new(
                    "invalid-pointer",
                    format!("{section}.path_argument_pointer"),
                    "blob path_argument_pointer must be a non-empty RFC 6901 pointer (e.g. \"/path\").",
                    None,
                    step,
                ));
            }
            let content = binding
                .get("content_argument_pointer")
                .unwrap_or(&Value::Null);
            if (action == "blob.write") == content.is_null() {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.content_argument_pointer"),
                    if action == "blob.write" {
                        "blob.write requires a non-null content_argument_pointer."
                    } else {
                        "blob.read/blob.stat require content_argument_pointer to be null."
                    },
                    None,
                    step,
                ));
            }
            if action == "blob.write" {
                require_pointer(binding, section, "content_argument_pointer", step)?;
            } else if binding
                .get("result_value_pointer")
                .is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.result_value_pointer"),
                    format!("{action} requires a non-null result_value_pointer."),
                    None,
                    step,
                ));
            }
        }
        BindingKind::World | BindingKind::Collection | BindingKind::KeyValue => {
            require_pointer(binding, section, "world_pointer", step)?;
            if kind != BindingKind::World
                || binding
                    .get("key_argument_pointer")
                    .is_some_and(|v| !v.is_null())
            {
                require_pointer(binding, section, "key_argument_pointer", step)?;
            }
            for field in [
                "value_argument_pointer",
                "item_key_pointer",
                "item_value_pointer",
            ] {
                if binding.get(field).is_some_and(|v| !v.is_null()) {
                    require_pointer(binding, section, field, step)?;
                }
            }
            if kind == BindingKind::Collection
                && binding.get("item_key_pointer").is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.item_key_pointer"),
                    format!("{action} requires a non-null item_key_pointer."),
                    None,
                    step,
                ));
            }
            if matches!(action, "collection.merge" | "key-value.put")
                && binding
                    .get("value_argument_pointer")
                    .is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.value_argument_pointer"),
                    format!("{action} requires a non-null value_argument_pointer."),
                    None,
                    step,
                ));
            }
        }
        _ => {}
    }

    validate_result_slot(binding, section, step)?;

    if let Some(template) = binding.get("result_template") {
        if let Some(nonfinite) = first_nonfinite_float(template) {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{section}.result_template"),
                format!("Out of range float values are not JSON compliant: {nonfinite}"),
                None,
                step,
            ));
        }
    }

    Ok(())
}

#[derive(Clone, Copy)]
struct ResourceReq<'a> {
    operation: &'a str,
    action: &'a str,
    kinds: &'static [&'static str],
}

fn required_resource_kinds(action: &str, binding: &Value) -> &'static [&'static str] {
    match action {
        "world.read" | "world.write" => &["key-value"],
        "clock.now" | "port.write" | "port.prompt" => &["port"],
        "blob.read" | "blob.write" | "blob.stat" => &["blob"],
        "sql.execute" => &["sql"],
        "http.prompt" => &["http"],
        "service.prompt" => &["command", "http", "model", "port"],
        "prompt.mapping-required" => &["http", "port"],
        "fixture.lookup" if binding.get("world_pointer").is_some() => &["command", "port"],
        "fixture.lookup" => &["blob", "command", "http", "model"],
        _ => &[],
    }
}

/// Validate all top-level `simulation.*` bindings, `initial_world` container shapes,
/// `steps[].simulation_overrides[]`, and bare `{"$step_result": ...}` step inputs (`scalar-input`)
/// offline against `prompt-runtime`'s exact rules.
pub fn validate_scenario_simulation(doc: &Value) -> Vec<ScenarioRefusal> {
    validate_scenario_simulation_inner(doc, None)
}

/// Same as [`validate_scenario_simulation`], plus repository file resolution for adapter
/// `target`/`operation` existence and SQL `schema_paths` existence.
pub fn validate_scenario_simulation_with_files<F>(
    doc: &Value,
    mut read_file: F,
) -> Vec<ScenarioRefusal>
where
    F: FnMut(&str) -> Option<String>,
{
    validate_scenario_simulation_inner(doc, Some(&mut read_file))
}

fn validate_scenario_simulation_inner(
    doc: &Value,
    mut read_file: Option<&mut FileReader<'_>>,
) -> Vec<ScenarioRefusal> {
    let mut errors = Vec::new();
    let Some(root) = doc.as_object() else {
        return errors;
    };
    let world = root.get("initial_world");

    if let Some(sim_val) = root.get("simulation") {
        let Some(sim_map) = sim_val.as_object() else {
            errors.push(ScenarioRefusal::new(
                "invalid-simulation-binding",
                "simulation",
                "Top-level \"simulation\" must be a JSON object mapping operation names to bindings.",
                None,
                None,
            ));
            return errors;
        };

        let mut grouped = BTreeMap::<&str, Vec<ResourceReq<'_>>>::new();
        for (operation, binding) in sim_map {
            let section = format!("simulation.{operation}");
            if let Err(err) = validate_structural_binding_offline(
                operation,
                binding,
                world,
                &section,
                None,
                read_file.as_deref_mut(),
            ) {
                errors.push(err);
                continue;
            }
            if let (Some((resource, _)), Some(action)) = (
                operation.split_once('.'),
                binding.get("action").and_then(Value::as_str),
            ) {
                let kinds = required_resource_kinds(action, binding);
                if !resource.is_empty() && !kinds.is_empty() {
                    grouped.entry(resource).or_default().push(ResourceReq {
                        operation,
                        action,
                        kinds,
                    });
                }
            }
        }

        for (resource, mut entries) in grouped {
            if entries.len() < 2
                || entries[0]
                    .kinds
                    .iter()
                    .any(|k| entries.iter().all(|e| e.kinds.contains(k)))
            {
                continue;
            }
            entries.sort_unstable_by_key(|e| e.operation);
            let mut conflict = None;
            for (i, left) in entries.iter().enumerate() {
                if let Some(right) = entries[i + 1..]
                    .iter()
                    .find(|right| !left.kinds.iter().any(|k| right.kinds.contains(k)))
                {
                    conflict = Some((*left, *right));
                    break;
                }
            }
            let (first, second) = conflict.unwrap_or((entries[0], entries[1]));
            errors.push(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("simulation.{}", first.operation),
                format!(
                    "simulation.{} ({}, requires kind '{}') conflicts with simulation.{} ({}, requires kind '{}') on resource '{resource}'; use separate resource prefixes or matching simulation action families.",
                    first.operation,
                    first.action,
                    first.kinds.join("'|'"),
                    second.operation,
                    second.action,
                    second.kinds.join("'|'"),
                ),
                None,
                None,
            ));
        }
    }

    if let Some(steps) = root.get("steps").and_then(Value::as_array) {
        for (step_idx, step_val) in steps.iter().enumerate() {
            let step_num = Some(step_idx + 1);
            let Some(step_obj) = step_val.as_object() else {
                continue;
            };
            if let Some(input_val) = step_obj.get("input") {
                if input_val
                    .as_object()
                    .is_some_and(|o| o.contains_key("$step_result"))
                {
                    errors.push(ScenarioRefusal::new(
                        "scalar-input",
                        format!("steps[{step_idx}].input"),
                        "Step \"input\" cannot be a bare \"$step\" / \"$step_result\" reference; pass an object whose field values reference \"$step\".",
                        Some("Wrap the step reference inside a named input field, e.g. {\"id\": {\"$step\": \"s1#/id\"}}.".into()),
                        step_num,
                    ));
                }
            }
            let Some(ov_val) = step_obj.get("simulation_overrides") else {
                continue;
            };
            let ov_sec = format!("steps[{step_idx}].simulation_overrides");
            let Some(overrides) = ov_val.as_array() else {
                errors.push(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    ov_sec,
                    "Step \"simulation_overrides\" must be a JSON array of override objects.",
                    None,
                    step_num,
                ));
                continue;
            };
            let mut seen_ops: HashSet<&str> = HashSet::new();
            for (ov_idx, row) in overrides.iter().enumerate() {
                let row_sec = format!("{ov_sec}[{ov_idx}]");
                let Some(fields) = row.as_object() else {
                    errors.push(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        row_sec,
                        format!("simulation_overrides[{ov_idx}] must be a JSON object."),
                        None,
                        step_num,
                    ));
                    continue;
                };
                let mut extra: Vec<&str> = fields
                    .keys()
                    .map(String::as_str)
                    .filter(|k| !OVERRIDE_FIELDS.contains(k))
                    .collect();
                let mut missing: Vec<&str> = OVERRIDE_FIELDS
                    .iter()
                    .copied()
                    .filter(|k| !fields.contains_key(*k))
                    .collect();
                if !extra.is_empty() || !missing.is_empty() {
                    extra.sort_unstable();
                    missing.sort_unstable();
                    errors.push(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        row_sec,
                        format!(
                            "simulation_overrides[{ov_idx}] has unexpected fields {} and missing fields {}.",
                            format_field_list(&extra),
                            format_field_list(&missing),
                        ),
                        None,
                        step_num,
                    ));
                    continue;
                }
                let Some(operation) = row
                    .get("operation")
                    .and_then(Value::as_str)
                    .filter(|s| !s.trim().is_empty())
                else {
                    errors.push(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        format!("{row_sec}.operation"),
                        format!(
                            "simulation_overrides[{ov_idx}].operation must be a non-empty string."
                        ),
                        None,
                        step_num,
                    ));
                    continue;
                };
                if !seen_ops.insert(operation) {
                    errors.push(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        row_sec.clone(),
                        format!(
                            "duplicate simulation_overrides entry for \"{operation}\" in the same step."
                        ),
                        None,
                        step_num,
                    ));
                }
                for text_field in ["criterion_id", "failure_quote", "reason"] {
                    if !row
                        .get(text_field)
                        .and_then(Value::as_str)
                        .is_some_and(|s| !s.trim().is_empty())
                    {
                        errors.push(ScenarioRefusal::new(
                            "invalid-simulation-binding",
                            format!("{row_sec}.{text_field}"),
                            format!(
                                "simulation_overrides[{ov_idx}].{text_field} must be a non-empty string."
                            ),
                            None,
                            step_num,
                        ));
                    }
                }
                if let Err(err) = validate_structural_binding_offline(
                    operation,
                    &row["binding"],
                    world,
                    &format!("{row_sec}.binding"),
                    step_num,
                    read_file.as_deref_mut(),
                ) {
                    errors.push(err);
                }
            }
        }
    }

    errors
}
