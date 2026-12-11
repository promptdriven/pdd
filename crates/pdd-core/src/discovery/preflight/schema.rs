// Prompt: prompts/cli/test-selection.prompt.md

use crate::scenario::exact_json::extract_limits_raw_number_tokens;
use serde_json::{Map, Value};
use std::collections::HashSet;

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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemaProblem {
    pub code: String,
    pub pointer: String,
    pub rule: String,
    pub hint: Option<String>,
}

impl SchemaProblem {
    fn new(code: impl Into<String>, pointer: impl Into<String>, rule: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            pointer: pointer.into(),
            rule: rule.into(),
            hint: None,
        }
    }

    fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }
}

fn escape_pointer_token(token: &str) -> String {
    token.replace('~', "~0").replace('/', "~1")
}

pub(crate) fn show_value(val: &Value) -> String {
    let text = serde_json::to_string(val).unwrap_or_else(|_| val.to_string());
    if text.chars().count() > 60 {
        let prefix: String = text.chars().take(57).collect();
        format!("{prefix}...")
    } else {
        text
    }
}

pub(crate) fn show_str(s: &str) -> String {
    show_value(&Value::String(s.to_string()))
}

fn article(ty: &str) -> String {
    if ty
        .as_bytes()
        .first()
        .is_some_and(|b| matches!(b, b'a' | b'e' | b'i' | b'o' | b'u'))
    {
        format!("an {ty}")
    } else {
        format!("a {ty}")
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
    if let Some(u) = num.as_u64() {
        let _ = u;
        return true;
    }
    if let Some(i) = num.as_i64() {
        return i >= 0;
    }
    num.as_f64()
        .is_some_and(|f| f.is_finite() && f.fract() == 0.0 && f >= 0.0)
}

fn is_positive_integer_json_literal(tok: &str) -> bool {
    if tok.is_empty() || tok.starts_with('-') {
        return false;
    }
    if tok == "0" {
        return false;
    }
    let bytes = tok.as_bytes();
    bytes[0].is_ascii_digit() && bytes[0] != b'0' && bytes.iter().all(|b| b.is_ascii_digit())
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

fn annotation_rules(schema: &Map<String, Value>, pointer: &str, out: &mut Vec<SchemaProblem>) {
    for key in ["description", "title", "format"] {
        if let Some(val) = schema.get(key) {
            if !val.is_string() {
                out.push(SchemaProblem::new(
                    "graph-schema-invalid",
                    pointer,
                    format!("\"{key}\" must be a string."),
                ));
            }
        }
    }
    if let Some(val) = schema.get("examples") {
        if !val.is_array() {
            out.push(SchemaProblem::new(
                "graph-schema-invalid",
                pointer,
                "\"examples\" must be a list.",
            ));
        }
    }
}

pub fn schema_rules(schema_val: &Value, pointer: &str, out: &mut Vec<SchemaProblem>) {
    let Some(schema) = schema_val.as_object() else {
        out.push(SchemaProblem::new(
            "graph-schema-type-invalid",
            pointer,
            "is not a schema. Use an object such as {\"type\": \"string\"}.",
        ));
        return;
    };
    if schema.is_empty() {
        out.push(SchemaProblem::new(
            "graph-schema-type-invalid",
            pointer,
            "is not a schema. Use an object such as {\"type\": \"string\"}.",
        ));
        return;
    }
    if let Some(Value::Array(type_list)) = schema.get("type") {
        let joined: Vec<String> = type_list
            .iter()
            .map(|v| match v {
                Value::String(s) => s.clone(),
                other => other.to_string(),
            })
            .collect();
        out.push(SchemaProblem::new(
            "graph-schema-type-list",
            pointer,
            format!(
                "has a list of types ({}). Use \"oneOf\" with one schema for each type, for example {{\"oneOf\": [{{\"type\": \"string\"}}, {{\"type\": \"null\"}}]}}.",
                joined.join(", ")
            ),
        ));
        return;
    }
    for key in schema.keys() {
        if SCHEMA_FORBIDDEN.contains(&key.as_str()) {
            let suffix = if key == "anyOf" {
                " Use \"oneOf\" with a complete schema for each alternative."
            } else {
                ""
            };
            out.push(SchemaProblem::new(
                "graph-schema-unsupported-keyword",
                pointer,
                format!("uses \"{key}\", which the interpreter does not support.{suffix}"),
            ));
        }
    }
    if let Some(one_of_val) = schema.get("oneOf") {
        for key in schema.keys() {
            if key != "oneOf"
                && !SCHEMA_ANNOTATIONS.contains(&key.as_str())
                && !SCHEMA_FORBIDDEN.contains(&key.as_str())
            {
                out.push(SchemaProblem::new(
                    "graph-schema-unsupported-keyword",
                    pointer,
                    format!("has \"{key}\" next to \"oneOf\". Put it inside each oneOf schema."),
                ));
            }
        }
        match one_of_val.as_array() {
            Some(variants) if !variants.is_empty() => {
                for (index, variant) in variants.iter().enumerate() {
                    schema_rules(variant, &format!("{pointer}/oneOf/{index}"), out);
                }
                let has_dup = variants
                    .iter()
                    .enumerate()
                    .any(|(i, v)| variants[..i].iter().any(|o| o == v));
                if has_dup {
                    out.push(SchemaProblem::new(
                        "graph-schema-invalid",
                        pointer,
                        "\"oneOf\" has the same schema twice.",
                    ));
                }
            }
            _ => {
                out.push(SchemaProblem::new(
                    "graph-schema-invalid",
                    pointer,
                    "\"oneOf\" must be a list of at least one schema.",
                ));
            }
        }
        annotation_rules(schema, pointer, out);
        return;
    }
    let ty_opt = schema.get("type").and_then(Value::as_str);
    let Some(ty) = ty_opt.filter(|t| allowed_schema_fields(t).is_some()) else {
        let desc = match schema.get("type") {
            None => "has no \"type\"".to_string(),
            Some(v) => format!("has the type {}", show_value(v)),
        };
        out.push(SchemaProblem::new(
            "graph-schema-type-invalid",
            pointer,
            format!("{desc}. Use null, boolean, string, integer, number, array or object, or \"oneOf\"."),
        ));
        return;
    };
    let allowed = allowed_schema_fields(ty).expect("checked");
    for key in schema.keys() {
        if !allowed.contains(&key.as_str())
            && !SCHEMA_ANNOTATIONS.contains(&key.as_str())
            && !SCHEMA_FORBIDDEN.contains(&key.as_str())
        {
            out.push(SchemaProblem::new(
                "graph-schema-unsupported-keyword",
                pointer,
                format!(
                    "uses \"{key}\", which a {ty} schema cannot have. It can have {}.",
                    allowed.join(", ")
                ),
            ));
        }
    }
    if ty == "array" {
        match schema.get("items") {
            None => out.push(SchemaProblem::new(
                "graph-schema-invalid",
                pointer,
                "is an array with no \"items\". Add \"items\" with the schema of one item.",
            )),
            Some(items) => schema_rules(items, &format!("{pointer}/items"), out),
        }
    }
    if ty == "object" {
        if schema.get("additionalProperties") != Some(&Value::Bool(false)) {
            out.push(SchemaProblem::new(
                "graph-schema-open-object",
                pointer,
                "needs \"additionalProperties\": false.",
            ));
        }
        let properties = schema.get("properties").and_then(Value::as_object);
        if properties.is_none() {
            out.push(SchemaProblem::new(
                "graph-schema-invalid",
                pointer,
                "needs \"properties\": an object with one schema for each field (it may be empty).",
            ));
        }
        match schema.get("required").and_then(Value::as_array) {
            None => {
                out.push(SchemaProblem::new(
                    "graph-schema-invalid",
                    pointer,
                    "needs \"required\": a list of the property names that must be present. It may be empty; a property that is not in the list is optional.",
                ));
            }
            Some(req) => {
                let wrong = req.iter().find(|item| {
                    item.as_str()
                        .is_none_or(|name| properties.is_none_or(|p| !p.contains_key(name)))
                });
                if let Some(w) = wrong {
                    out.push(SchemaProblem::new(
                        "graph-schema-invalid",
                        pointer,
                        format!(
                            "has {} in \"required\", but not in \"properties\".",
                            show_value(w)
                        ),
                    ));
                } else {
                    let unique: HashSet<&str> = req.iter().filter_map(Value::as_str).collect();
                    if unique.len() != req.len() {
                        out.push(SchemaProblem::new(
                            "graph-schema-invalid",
                            pointer,
                            "names a property twice in \"required\".",
                        ));
                    }
                }
            }
        }
        if let Some(props) = properties {
            for (name, child) in props {
                schema_rules(
                    child,
                    &format!("{pointer}/properties/{}", escape_pointer_token(name)),
                    out,
                );
            }
        }
    }
    for key in COUNT_FIELDS {
        if let Some(val) = schema.get(*key) {
            if !is_non_negative_whole(val) {
                out.push(SchemaProblem::new(
                    "graph-schema-invalid",
                    pointer,
                    format!("\"{key}\" must be a whole number of 0 or more."),
                ));
            }
        }
    }
    for key in BOUND_FIELDS {
        if let Some(val) = schema.get(*key) {
            if !val.is_number() {
                out.push(SchemaProblem::new(
                    "graph-schema-invalid",
                    pointer,
                    format!("\"{key}\" must be a number."),
                ));
            }
        }
    }
    if let Some(val) = schema.get("multipleOf") {
        if !val.as_f64().is_some_and(|n| n > 0.0) {
            out.push(SchemaProblem::new(
                "graph-schema-invalid",
                pointer,
                "\"multipleOf\" must be a number above 0.",
            ));
        }
    }
    if let Some(val) = schema.get("pattern") {
        if !val.is_string() {
            out.push(SchemaProblem::new(
                "graph-schema-invalid",
                pointer,
                "\"pattern\" must be a string.",
            ));
        }
    }
    if let Some(val) = schema.get("uniqueItems") {
        if !val.is_boolean() {
            out.push(SchemaProblem::new(
                "graph-schema-invalid",
                pointer,
                "\"uniqueItems\" must be true or false.",
            ));
        }
    }
    if let Some(val) = schema.get("enum") {
        match val.as_array() {
            Some(items) if !items.is_empty() => {
                let has_dup = items
                    .iter()
                    .enumerate()
                    .any(|(i, v)| items[..i].iter().any(|o| o == v));
                if has_dup {
                    out.push(SchemaProblem::new(
                        "graph-schema-invalid",
                        pointer,
                        "\"enum\" has the same value twice.",
                    ));
                } else if items.iter().any(|item| !type_matches(item, ty)) {
                    out.push(SchemaProblem::new(
                        "graph-schema-invalid",
                        pointer,
                        format!("\"enum\" has a value that is not {}.", article(ty)),
                    ));
                }
            }
            _ => {
                out.push(SchemaProblem::new(
                    "graph-schema-invalid",
                    pointer,
                    "\"enum\" must be a list of at least one value.",
                ));
            }
        }
    }
    if let Some(val) = schema.get("const") {
        if !type_matches(val, ty) {
            out.push(SchemaProblem::new(
                "graph-schema-invalid",
                pointer,
                format!("\"const\" is not {}.", article(ty)),
            ));
        }
    }
    if let Some(val) = schema.get("default") {
        if !type_matches(val, ty) {
            out.push(SchemaProblem::new(
                "graph-schema-invalid",
                pointer,
                format!("\"default\" is not {}.", article(ty)),
            ));
        }
    }
    annotation_rules(schema, pointer, out);
}

pub fn limit_problems(
    iface: &Map<String, Value>,
    raw_interface_json: Option<&str>,
) -> Vec<SchemaProblem> {
    let mut out = Vec::new();
    let shape_hint =
        "Fix limits: use exactly \"max_steps\" and \"max_model_calls\", each an integer of at least 1.";
    let Some(limits_val) = iface.get("limits") else {
        out.push(
            SchemaProblem::new("invalid-interface", "/limits", "has no limits object.")
                .with_hint("Add \"limits\": {\"max_steps\": 1, \"max_model_calls\": 1}."),
        );
        return out;
    };
    let Some(limits) = limits_val.as_object() else {
        out.push(
            SchemaProblem::new(
                "invalid-limits",
                "/limits",
                "must be an object with exactly max_steps and max_model_calls.",
            )
            .with_hint(shape_hint),
        );
        return out;
    };
    for key in limits.keys() {
        if key != "max_steps" && key != "max_model_calls" {
            out.push(
                SchemaProblem::new(
                    "invalid-limits",
                    format!("/limits/{}", escape_pointer_token(key)),
                    "is not an allowed limit field.",
                )
                .with_hint(format!(
                    "Remove the extra limits key {}; use exactly \"max_steps\" and \"max_model_calls\", each an integer of at least 1.",
                    serde_json::to_string(key).unwrap_or_else(|_| format!("\"{key}\""))
                )),
            );
        }
    }
    let (raw_steps, raw_model_calls) = raw_interface_json
        .map(extract_limits_raw_number_tokens)
        .unwrap_or((None, None));
    for (key, raw_tok) in [
        ("max_steps", raw_steps.as_deref()),
        ("max_model_calls", raw_model_calls.as_deref()),
    ] {
        let present = limits.contains_key(key);
        let valid_integer = match (limits.get(key), raw_tok) {
            (Some(val), Some(tok)) if val.is_number() => is_positive_integer_json_literal(tok),
            (Some(val), None) if val.is_number() => {
                if let Some(u) = val.as_u64() {
                    u >= 1
                } else if let Some(i) = val.as_i64() {
                    i >= 1
                } else {
                    val.as_f64()
                        .is_some_and(|f| f.is_finite() && f.fract() == 0.0 && f >= 1.0)
                }
            }
            _ => false,
        };
        if !present || !valid_integer {
            let rule = if present {
                "must be an integer JSON literal of at least 1."
            } else {
                "is missing; must be an integer JSON literal of at least 1."
            };
            out.push(
                SchemaProblem::new("invalid-limits", format!("/limits/{key}"), rule).with_hint(
                    format!(
                        "Fix limits.{key}: set an integer of at least 1 (for example 1), without a decimal point or exponent."
                    ),
                ),
            );
        }
    }
    out
}

pub fn interface_kind_problems(iface: &Map<String, Value>) -> Vec<SchemaProblem> {
    let kind = iface.get("kind");
    let kind_str = match kind {
        None => Some("full"),
        Some(Value::String(s)) => Some(s.as_str()),
        Some(_) => None,
    };
    if !matches!(kind_str, Some("full" | "partial" | "native-only")) {
        return vec![SchemaProblem::new(
            "interface-kind-invalid",
            "/kind",
            "must be full, partial or native-only.",
        )];
    }
    if kind_str == Some("native-only") {
        let valid_reason = iface
            .get("reason")
            .and_then(Value::as_str)
            .is_some_and(|r| !r.trim().is_empty());
        if !valid_reason {
            return vec![SchemaProblem::new(
                "native-reason-missing",
                "/reason",
                "must name the native effect that bound ports cannot fake (see the pdd skill reference prompting.md, or run pdd help prompting).",
            )];
        }
    }
    Vec::new()
}

fn valid_cli_implementation(impl_val: &Value) -> bool {
    let Some(obj) = impl_val.as_object() else {
        return false;
    };
    if obj.len() != 2 || obj.get("kind").and_then(Value::as_str) != Some("cli") {
        return false;
    }
    let Some(cmd) = obj.get("command").and_then(Value::as_str) else {
        return false;
    };
    if cmd.trim().is_empty() {
        return false;
    }
    !cmd.chars().any(|c| {
        matches!(
            c,
            '\n' | '\r'
                | ';'
                | '|'
                | '&'
                | '<'
                | '>'
                | '`'
                | '$'
                | '\\'
                | '\''
                | '"'
                | '('
                | ')'
                | '{'
                | '}'
                | '*'
                | '?'
                | '['
                | ']'
        )
    })
}

fn valid_call_implementation(impl_val: &Value) -> bool {
    let Some(obj) = impl_val.as_object() else {
        return false;
    };
    if obj.len() != 3
        || obj.get("kind").and_then(Value::as_str) != Some("call")
        || !obj.contains_key("command")
        || !obj.contains_key("symbol")
    {
        return false;
    }
    let Some(cmd) = obj.get("command").and_then(Value::as_array) else {
        return false;
    };
    if cmd.is_empty()
        || !cmd
            .iter()
            .all(|item| item.as_str().is_some_and(|s| !s.contains('\0')))
        || cmd[0].as_str().is_none_or(|s| s.trim().is_empty())
    {
        return false;
    }
    obj.get("symbol")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty() && !s.contains('\0'))
}

pub fn valid_local_implementation(impl_val: &Value) -> bool {
    valid_cli_implementation(impl_val) || valid_call_implementation(impl_val)
}

pub fn interface_schema_problems(
    iface: &Map<String, Value>,
    raw_interface_json: Option<&str>,
) -> Vec<SchemaProblem> {
    let kind_problems = interface_kind_problems(iface);
    if !kind_problems.is_empty() || iface.get("kind").and_then(Value::as_str) == Some("native-only")
    {
        return kind_problems;
    }
    let mut out = limit_problems(iface, raw_interface_json);
    if let Some(gaps) = iface.get("draft_gaps").and_then(Value::as_array) {
        if !gaps.is_empty() {
            let joined: Vec<String> = gaps
                .iter()
                .map(|g| match g {
                    Value::String(s) => s.clone(),
                    other => other.to_string(),
                })
                .collect();
            out.push(SchemaProblem::new(
                "interface-draft-incomplete",
                "/draft_gaps",
                joined.join("; "),
            ));
        }
    }
    if let Some(entries) = iface.get("entries").and_then(Value::as_array) {
        for (index, entry_val) in entries.iter().enumerate() {
            let Some(entry) = entry_val.as_object() else {
                continue;
            };
            for key in ["input_schema", "result_schema"] {
                if let Some(s) = entry.get(key) {
                    schema_rules(s, &format!("/entries/{index}/{key}"), &mut out);
                }
            }
            if let Some(impl_val) = entry.get("implementation") {
                if !valid_local_implementation(impl_val) {
                    out.push(SchemaProblem::new(
                        "interface-implementation-invalid",
                        format!("/entries/{index}/implementation"),
                        "must declare {\"kind\": \"cli\", \"command\": \"...\"} with whitespace-separated argv and no shell syntax, or exactly {\"kind\": \"call\", \"command\": [\"executable\", \"argument\", \"...\"], \"symbol\": \"operation\"} with NUL-free strings and nonblank executable and symbol.",
                    ));
                }
            }
        }
    }
    if let Some(resources) = iface.get("resources").and_then(Value::as_array) {
        for (index, res_val) in resources.iter().enumerate() {
            let Some(ops) = res_val.get("operations").and_then(Value::as_array) else {
                continue;
            };
            for (op_index, op_val) in ops.iter().enumerate() {
                let Some(op) = op_val.as_object() else {
                    continue;
                };
                for key in ["arguments_schema", "result_schema"] {
                    let Some(s) = op.get(key) else {
                        continue;
                    };
                    let pointer = format!("/resources/{index}/operations/{op_index}/{key}");
                    schema_rules(s, &pointer, &mut out);
                    if let Some(s_obj) = s.as_object() {
                        let is_type_arr = s_obj.get("type").is_some_and(Value::is_array);
                        let is_object_ty =
                            s_obj.get("type").and_then(Value::as_str) == Some("object");
                        if !is_type_arr && !is_object_ty && !s_obj.contains_key("oneOf") {
                            out.push(SchemaProblem::new(
                                "graph-schema-invalid",
                                pointer,
                                "must be an object schema (\"type\": \"object\").",
                            ));
                        }
                    }
                }
            }
        }
    }
    out
}
