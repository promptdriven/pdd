// Prompt: prompts/cli/scenario-compile.prompt.md

use super::{
    is_valid_rfc6901_pointer, ADAPTER_FIELDS, BLOB_FIELDS, SQL_RESULT_MODES, STATE_FIELDS,
    UNUSED_PORT_POINTERS,
};
use crate::scenario::checks::ScenarioRefusal;
use crate::scenario::exact_json::{ExactJson, ExactObj};
use serde_json::Value;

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

fn is_shorthand_candidate(raw: &str) -> bool {
    let trimmed = raw.trim();
    trimmed == "clock.now"
        || trimmed.contains('(')
        || trimmed.starts_with("kv.")
        || trimmed.starts_with("key-value.")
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
            | "key-value.get"
            | "key-value.put"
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
                "Unknown simulation shorthand \"{name}\". Supported shorthands: kv.get, kv.put, key-value.get, key-value.put, world.read, world.write, collection.get, collection.get-or-null, collection.merge, blob.read, blob.write, blob.stat, sql.rows, sql.exec, clock.now, port.write, fake.prompt, http.prompt, port.prompt."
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
                                | "key-value.get"
                                | "key-value.put"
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
                        if !matches!(
                            name,
                            "kv.put" | "key-value.put" | "world.write" | "collection.merge"
                        ) {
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
                    "mode" | "result_mode" => {
                        if !matches!(name, "sql.rows" | "sql.exec") {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("{name} does not accept \"{k}=\" argument."),
                                None,
                                step,
                            ));
                        }
                        if mode_arg.is_some() {
                            return Err(ScenarioRefusal::new(
                                "invalid-simulation-binding",
                                section,
                                format!("Duplicate \"{k}=\" argument in \"{trimmed}\"."),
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
        "kv.get" | "key-value.get" => {
            let key = key_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!("{name} shorthand requires key=/pointer (e.g. \"{name}(key=/key)\" or \"{name}(/path, key=/key)\")."),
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
        "kv.put" | "key-value.put" => {
            let key = key_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!("{name} shorthand requires key=/pointer and value=/pointer (e.g. \"{name}(key=/key, value=/value)\")."),
                    None,
                    step,
                )
            })?;
            let val = value_ptr.ok_or_else(|| {
                ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!("{name} shorthand requires value=/pointer (e.g. \"{name}(key=/key, value=/value)\")."),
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
