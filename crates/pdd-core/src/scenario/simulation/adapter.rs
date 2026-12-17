// Prompt: prompts/cli/scenario-compile.prompt.md

use super::{
    exceeds_json_byte_cap, first_nonfinite_float, format_field_list, pointer_tokens,
    require_pointer, validate_template_value, FileReader, OpExtractor, ADAPTER_FIELDS,
    MAX_TEMPLATE_JSON_BYTES,
};
use crate::scenario::checks::ScenarioRefusal;
use serde_json::{Map, Value};
use std::collections::HashSet;

const MAX_ADAPTER_MAPPING_ENTRIES: usize = 128;
const MAX_OBJECT_ENTRIES_KEYS: usize = 128;
const MAX_OBJECT_ENTRIES_KEY_BYTES: usize = 512;
const MAX_DECODED_SCHEMA_DEPTH: usize = 32;

const SCHEMA_ANNOTATIONS: &[&str] = &["default", "description", "title", "examples", "format"];
const SCHEMA_FORBIDDEN: &[&str] = &[
    "$ref",
    "$dynamicRef",
    "anyOf",
    "allOf",
    "not",
    "if",
    "then",
    "else",
    "contains",
    "unevaluatedProperties",
    "patternProperties",
    "propertyNames",
    "contentEncoding",
];
const COUNT_FIELDS: &[&str] = &[
    "minLength",
    "maxLength",
    "minItems",
    "maxItems",
    "minProperties",
    "maxProperties",
];
const BOUND_FIELDS: &[&str] = &["minimum", "maximum", "exclusiveMinimum", "exclusiveMaximum"];

fn is_safe_adapter_prompt_target(path: &str) -> bool {
    if path.is_empty()
        || !path.ends_with(".prompt.md")
        || path.starts_with('/')
        || path.contains('\\')
        || path.contains('\0')
        || (path.len() >= 2
            && path.as_bytes()[0].is_ascii_alphabetic()
            && path.as_bytes()[1] == b':')
    {
        return false;
    }
    if path
        .split('/')
        .any(|seg| seg.is_empty() || seg == "." || seg == "..")
    {
        return false;
    }
    path.rsplit('/')
        .next()
        .is_some_and(|base| base.len() > ".prompt.md".len())
}

fn allowed_schema_fields(ty: &str) -> Option<&'static [&'static str]> {
    match ty {
        "null" | "boolean" => Some(&["type", "enum", "const"]),
        "string" => Some(&["type", "enum", "const", "minLength", "maxLength", "pattern"]),
        "integer" | "number" => Some(&[
            "type",
            "enum",
            "const",
            "minimum",
            "maximum",
            "exclusiveMinimum",
            "exclusiveMaximum",
            "multipleOf",
        ]),
        "array" => Some(&[
            "type",
            "items",
            "enum",
            "const",
            "minItems",
            "maxItems",
            "uniqueItems",
        ]),
        "object" => Some(&[
            "type",
            "properties",
            "required",
            "additionalProperties",
            "enum",
            "const",
            "minProperties",
            "maxProperties",
        ]),
        _ => None,
    }
}

fn is_whole_json_number(val: &Value) -> bool {
    let Some(num) = val.as_number() else {
        return false;
    };
    if num.is_i64() || num.is_u64() {
        return true;
    }
    num.as_f64()
        .is_some_and(|f| f.is_finite() && f.fract() == 0.0)
}

fn is_non_negative_whole(val: &Value) -> bool {
    let Some(num) = val.as_number() else {
        return false;
    };
    if num.is_u64() {
        return true;
    }
    if let Some(i) = num.as_i64() {
        return i >= 0;
    }
    num.as_f64()
        .is_some_and(|f| f.is_finite() && f.fract() == 0.0 && f >= 0.0)
}

fn type_matches(val: &Value, expected: &str) -> bool {
    match expected {
        "null" => val.is_null(),
        "boolean" => val.is_boolean(),
        "string" => val.is_string(),
        "integer" => is_whole_json_number(val),
        "number" => val.is_number(),
        "array" => val.is_array(),
        "object" => val.is_object(),
        _ => false,
    }
}

fn validate_schema_annotations(schema: &Map<String, Value>) -> Result<(), String> {
    for key in ["description", "title", "format"] {
        if let Some(val) = schema.get(key) {
            if !val.is_string() {
                return Err(format!("decoded_schema \"{key}\" must be a string"));
            }
        }
    }
    if let Some(val) = schema.get("examples") {
        if !val.is_array() {
            return Err("decoded_schema \"examples\" must be an array".into());
        }
    }
    Ok(())
}

fn validate_decoded_schema(schema_val: &Value, depth: usize) -> Result<(), String> {
    if depth > MAX_DECODED_SCHEMA_DEPTH {
        return Err(format!(
            "decoded_schema exceeds maximum nesting depth of {MAX_DECODED_SCHEMA_DEPTH}"
        ));
    }
    if depth == 0 {
        if let Some(nf) = first_nonfinite_float(schema_val) {
            return Err(format!(
                "decoded_schema contains non-finite float value: {nf}"
            ));
        }
        if exceeds_json_byte_cap(schema_val, MAX_TEMPLATE_JSON_BYTES) {
            return Err(format!(
                "decoded_schema exceeds maximum size of {MAX_TEMPLATE_JSON_BYTES} bytes (1 MiB)"
            ));
        }
    }
    let Some(schema) = schema_val.as_object() else {
        return Err("decoded_schema must be a non-empty JSON Schema object".into());
    };
    if schema.is_empty() {
        return Err(
            "decoded_schema cannot be empty; provide a \"type\" or \"oneOf\" schema descriptor"
                .into(),
        );
    }
    for key in schema.keys() {
        if SCHEMA_FORBIDDEN.contains(&key.as_str()) {
            return Err(format!("decoded_schema uses unsupported keyword \"{key}\""));
        }
    }
    if schema.get("type").is_some_and(Value::is_array) {
        return Err(
            "decoded_schema \"type\" must be a string (use \"oneOf\" for union types)".into(),
        );
    }
    if let Some(one_of_val) = schema.get("oneOf") {
        for key in schema.keys() {
            if key != "oneOf" && !SCHEMA_ANNOTATIONS.contains(&key.as_str()) {
                return Err(format!(
                    "decoded_schema cannot combine \"{key}\" with \"oneOf\""
                ));
            }
        }
        let Some(variants) = one_of_val.as_array().filter(|v| !v.is_empty()) else {
            return Err("decoded_schema \"oneOf\" must be a non-empty array of schemas".into());
        };
        for (idx, variant) in variants.iter().enumerate() {
            validate_decoded_schema(variant, depth + 1)?;
            if variants[..idx].iter().any(|prev| prev == variant) {
                return Err("decoded_schema \"oneOf\" contains duplicate schema variants".into());
            }
        }
        return validate_schema_annotations(schema);
    }

    let Some(ty) = schema
        .get("type")
        .and_then(Value::as_str)
        .filter(|t| allowed_schema_fields(t).is_some())
    else {
        return Err(
            "decoded_schema requires a valid \"type\" (null, boolean, string, integer, number, array, object) or \"oneOf\""
                .into(),
        );
    };
    let allowed = allowed_schema_fields(ty).expect("validated type");
    for key in schema.keys() {
        if !allowed.contains(&key.as_str()) && !SCHEMA_ANNOTATIONS.contains(&key.as_str()) {
            return Err(format!(
                "decoded_schema uses unsupported keyword \"{key}\" for type \"{ty}\""
            ));
        }
    }
    validate_schema_annotations(schema)?;

    if ty == "array" {
        let Some(items) = schema.get("items") else {
            return Err("decoded_schema array schema requires \"items\"".into());
        };
        validate_decoded_schema(items, depth + 1)?;
    }

    if ty == "object" {
        let props = match schema.get("properties") {
            None => None,
            Some(Value::Object(map)) => {
                for child in map.values() {
                    validate_decoded_schema(child, depth + 1)?;
                }
                Some(map)
            }
            Some(_) => {
                return Err("decoded_schema \"properties\" must be a JSON object".into());
            }
        };
        let open_additional = match schema.get("additionalProperties") {
            None => false,
            Some(Value::Bool(b)) => *b,
            Some(ap @ Value::Object(_)) => {
                validate_decoded_schema(ap, depth + 1)?;
                true
            }
            Some(_) => {
                return Err(
                    "decoded_schema \"additionalProperties\" must be a boolean or schema object"
                        .into(),
                );
            }
        };
        if let Some(req_val) = schema.get("required") {
            let Some(req) = req_val.as_array() else {
                return Err(
                    "decoded_schema \"required\" must be an array of property names".into(),
                );
            };
            let mut seen_req = HashSet::new();
            for item in req {
                let Some(name) = item.as_str() else {
                    return Err("decoded_schema \"required\" entries must be strings".into());
                };
                if !seen_req.insert(name) {
                    return Err(format!(
                        "decoded_schema \"required\" contains duplicate property \"{name}\""
                    ));
                }
                if !open_additional && props.is_none_or(|p| !p.contains_key(name)) {
                    return Err(format!(
                        "decoded_schema \"required\" references undeclared property \"{name}\""
                    ));
                }
            }
        }
    }

    for key in COUNT_FIELDS {
        if let Some(val) = schema.get(*key) {
            if !is_non_negative_whole(val) {
                return Err(format!(
                    "decoded_schema \"{key}\" must be a non-negative integer"
                ));
            }
        }
    }
    for key in BOUND_FIELDS {
        if let Some(val) = schema.get(*key) {
            if !val.as_f64().is_some_and(f64::is_finite) {
                return Err(format!("decoded_schema \"{key}\" must be a finite number"));
            }
        }
    }
    if let Some(val) = schema.get("multipleOf") {
        if !val.as_f64().is_some_and(|n| n.is_finite() && n > 0.0) {
            return Err("decoded_schema \"multipleOf\" must be a positive number".into());
        }
    }
    if let Some(val) = schema.get("pattern") {
        if !val.is_string() {
            return Err("decoded_schema \"pattern\" must be a string".into());
        }
    }
    if let Some(val) = schema.get("uniqueItems") {
        if !val.is_boolean() {
            return Err("decoded_schema \"uniqueItems\" must be a boolean".into());
        }
    }
    if let Some(val) = schema.get("enum") {
        let Some(items) = val.as_array().filter(|arr| !arr.is_empty()) else {
            return Err("decoded_schema \"enum\" must be a non-empty array".into());
        };
        for (idx, item) in items.iter().enumerate() {
            if !type_matches(item, ty) {
                return Err(format!(
                    "decoded_schema \"enum\" entry does not match type \"{ty}\""
                ));
            }
            if items[..idx].iter().any(|prev| prev == item) {
                return Err("decoded_schema \"enum\" contains duplicate values".into());
            }
        }
    }
    if let Some(val) = schema.get("const") {
        if !type_matches(val, ty) {
            return Err(format!(
                "decoded_schema \"const\" does not match type \"{ty}\""
            ));
        }
    }
    if let Some(val) = schema.get("default") {
        if !type_matches(val, ty) {
            return Err(format!(
                "decoded_schema \"default\" does not match type \"{ty}\""
            ));
        }
    }
    Ok(())
}

fn is_canonical_array_index(token: &str) -> bool {
    (token == "0"
        || (!token.is_empty()
            && !token.starts_with('0')
            && token.bytes().all(|b| b.is_ascii_digit())))
        && token.parse::<usize>().is_ok()
}

fn select_resolves_in_schema(schema: &Value, tokens: &[String]) -> Result<(), String> {
    if tokens.is_empty() {
        return Ok(());
    }
    if let Some(variants) = schema.get("oneOf").and_then(Value::as_array) {
        if variants
            .iter()
            .any(|variant| select_resolves_in_schema(variant, tokens).is_ok())
        {
            return Ok(());
        }
        return Err(format!(
            "path segment \"{}\" does not resolve in any decoded_schema oneOf variant",
            tokens[0]
        ));
    }
    let token = &tokens[0];
    match schema.get("type").and_then(Value::as_str) {
        Some("object") => {
            if let Some(prop_schema) = schema
                .get("properties")
                .and_then(Value::as_object)
                .and_then(|props| props.get(token))
            {
                return select_resolves_in_schema(prop_schema, &tokens[1..]);
            }
            match schema.get("additionalProperties") {
                Some(ap @ Value::Object(_)) => select_resolves_in_schema(ap, &tokens[1..]),
                Some(Value::Bool(true)) => Ok(()),
                _ => Err(format!(
                    "property \"{token}\" is not declared in decoded_schema"
                )),
            }
        }
        Some("array") => {
            if !is_canonical_array_index(token) {
                return Err(format!(
                    "segment \"{token}\" is not a valid non-negative array index for array decoded_schema"
                ));
            }
            let Some(item_schema) = schema.get("items") else {
                return Err("array decoded_schema is missing \"items\"".into());
            };
            select_resolves_in_schema(item_schema, &tokens[1..])
        }
        Some(ty) => Err(format!(
            "cannot traverse segment \"{token}\" through \"{ty}\" decoded_schema"
        )),
        None => Err("decoded_schema has no resolvable type".into()),
    }
}

fn validate_object_entries_keys(
    keys_val: Option<&Value>,
    row_sec: &str,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let Some(ks) = keys_val.and_then(Value::as_array) else {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{row_sec}.keys"),
            "object.entries transform requires a non-empty array of string keys.",
            None,
            step,
        ));
    };
    if ks.is_empty() {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{row_sec}.keys"),
            "object.entries transform requires a non-empty array of string keys.",
            None,
            step,
        ));
    }
    if ks.len() > MAX_OBJECT_ENTRIES_KEYS {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{row_sec}.keys"),
            format!(
                "object.entries transform \"keys\" must have at most {MAX_OBJECT_ENTRIES_KEYS} entries."
            ),
            None,
            step,
        ));
    }
    let mut seen = HashSet::with_capacity(ks.len());
    for key in ks {
        let Some(s) = key.as_str().filter(|s| !s.is_empty()) else {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{row_sec}.keys"),
                "object.entries transform \"keys\" entries must be non-empty strings.",
                None,
                step,
            ));
        };
        if s.len() > MAX_OBJECT_ENTRIES_KEY_BYTES {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{row_sec}.keys"),
                format!(
                    "object.entries transform key exceeds maximum length of {MAX_OBJECT_ENTRIES_KEY_BYTES} bytes."
                ),
                None,
                step,
            ));
        }
        if !seen.insert(s) {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{row_sec}.keys"),
                format!("object.entries transform \"keys\" contains duplicate key \"{s}\"."),
                None,
                step,
            ));
        }
    }
    Ok(())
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
    if rows.len() > MAX_ADAPTER_MAPPING_ENTRIES {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.{dir}_mapping"),
            format!("{dir}_mapping must have at most {MAX_ADAPTER_MAPPING_ENTRIES} entries."),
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
            let schema_val = &row["decoded_schema"];
            if let Err(reason) = validate_decoded_schema(schema_val, 0) {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{row_sec}.decoded_schema"),
                    format!("json.decode transform has invalid decoded_schema: {reason}."),
                    None,
                    step,
                ));
            }
            let select_ptr = require_pointer(row, &row_sec, "select", step)?;
            let select_tokens = pointer_tokens(select_ptr);
            if let Err(reason) = select_resolves_in_schema(schema_val, &select_tokens) {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{row_sec}.select"),
                    format!(
                        "json.decode transform select \"{select_ptr}\" does not resolve in decoded_schema ({reason})."
                    ),
                    None,
                    step,
                ));
            }
        }
        if ro.get("transform").and_then(Value::as_str) == Some("object.entries") {
            validate_object_entries_keys(ro.get("keys"), &row_sec, step)?;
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

pub(super) fn validate_adapter_binding_offline(
    action: &str,
    binding: &Value,
    fields: &Map<String, Value>,
    section: &str,
    step: Option<usize>,
    read_file: Option<&mut FileReader<'_>>,
    extract_ops: Option<&OpExtractor<'_>>,
) -> Result<(), ScenarioRefusal> {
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
            format!("{action} requires non-empty string \"target\" and \"operation\" fields."),
            None,
            step,
        ));
    };
    if !is_safe_adapter_prompt_target(target) {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.target"),
            format!(
                "{action} target \"{target}\" must be a normalized repo-relative .prompt.md path (without leading \"./\" or path traversal)."
            ),
            None,
            step,
        ));
    }
    if let Some(rf) = read_file {
        let Some(source) = rf(target) else {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{section}.target"),
                format!("{action} target \"{target}\" does not exist in the repository."),
                None,
                step,
            ));
        };
        if let Some(extract) = extract_ops {
            let declared_ops = extract(&source);
            if !declared_ops.contains(adapter_op) {
                let message = if declared_ops.is_empty() {
                    format!(
                        "{action} target \"{target}\" declares no operations (expected \"{adapter_op}\")."
                    )
                } else {
                    format!(
                        "{action} target \"{target}\" has no declared operation \"{adapter_op}\"."
                    )
                };
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.operation"),
                    message,
                    None,
                    step,
                ));
            }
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
    validate_template_value(
        &binding["request_template"],
        format!("{section}.request_template"),
        step,
    )?;
    validate_template_value(
        &binding["response_template"],
        format!("{section}.response_template"),
        step,
    )?;
    Ok(())
}
