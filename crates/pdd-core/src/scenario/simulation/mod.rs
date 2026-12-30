// Prompt: prompts/cli/scenario-compile.prompt.md

//! Universal simulation binding defaults, 1-line compact shorthands, and offline
//! structural + `initial_world` + `scalar-input` validation matching `prompt-runtime`.

mod adapter;
mod normalize;
mod sql;
mod validate;

pub(crate) use normalize::{
    normalize_simulation_map_exact, normalize_simulation_overrides_exact,
    simulation_needs_normalization_exact, simulation_needs_normalization_val,
};
pub(crate) use validate::check_simulation_resource_kind_conflicts_exact;
pub use validate::{
    is_valid_clock_instant, validate_scenario_simulation,
    validate_scenario_simulation_with_context, validate_scenario_simulation_with_files,
};

use crate::scenario::checks::ScenarioRefusal;
use serde_json::{Map, Value};
use std::collections::BTreeSet;
use std::io::Write;

fn missing_call_index(section: &str, idx: usize, step: Option<usize>) -> ScenarioRefusal {
    ScenarioRefusal::new(
        "invalid-simulation-binding",
        format!("{section}.cases[{idx}].call_index"),
        format!("Missing {section}.cases[{idx}].call_index for fixture.lookup. Add an explicit one-based call_index per call or remove world_pointer and all indices for repeatable matches with distinct args."),
        None,
        step,
    )
}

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
pub(super) const SQL_RESULT_MODES: &[&str] = &[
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
pub(super) const OVERRIDE_FIELDS: &[&str] = &[
    "operation",
    "criterion_id",
    "failure_quote",
    "reason",
    "binding",
];
pub(super) const MAX_TEMPLATE_JSON_BYTES: usize = 1024 * 1024;

pub(super) type FileReader<'a> = dyn FnMut(&str) -> Option<String> + 'a;
pub(super) type OpExtractor<'a> = dyn Fn(&str) -> BTreeSet<String> + 'a;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BindingKind {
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
    pub(super) fn from_action(action: &str) -> Self {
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

pub(super) fn format_field_list(items: &[&str]) -> String {
    let quoted: Vec<String> = items.iter().map(|k| format!("\"{k}\"")).collect();
    format!("[{}]", quoted.join(", "))
}

pub(super) fn require_pointer<'a>(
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

pub(super) fn pointer_tokens(ptr: &str) -> Vec<String> {
    if ptr.is_empty() {
        return Vec::new();
    }
    ptr[1..]
        .split('/')
        .map(|part| part.replace("~1", "/").replace("~0", "~"))
        .collect()
}

pub(super) fn first_nonfinite_float(value: &Value) -> Option<&'static str> {
    let mut pending = vec![value];
    while let Some(val) = pending.pop() {
        match val {
            Value::Array(items) => pending.extend(items.iter().rev()),
            Value::Object(fields) => pending.extend(fields.values().rev()),
            Value::Number(number)
                if number.as_i64().is_none()
                    && number.as_u64().is_none()
                    && !number.as_f64().is_some_and(f64::is_finite) =>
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

struct BoundedByteCounter {
    count: usize,
    limit: usize,
}

impl Write for BoundedByteCounter {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.count = self.count.saturating_add(buf.len());
        if self.count > self.limit {
            return Err(std::io::Error::other("exceeded byte limit"));
        }
        Ok(buf.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

pub(super) fn exceeds_json_byte_cap(value: &Value, limit: usize) -> bool {
    let mut counter = BoundedByteCounter { count: 0, limit };
    serde_json::to_writer(&mut counter, value).is_err() && counter.count > limit
}

pub(super) fn validate_template_value(
    template: &Value,
    place: String,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    if let Some(nonfinite) = first_nonfinite_float(template) {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            place,
            format!("Out of range float values are not JSON compliant: {nonfinite}"),
            None,
            step,
        ));
    }
    if exceeds_json_byte_cap(template, MAX_TEMPLATE_JSON_BYTES) {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            place,
            format!(
                "Simulation template exceeds maximum size of {MAX_TEMPLATE_JSON_BYTES} bytes (1 MiB)."
            ),
            None,
            step,
        ));
    }
    Ok(())
}

pub(super) fn validate_result_slot(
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

pub(super) fn world_has_unresolved_seed(world: &Value) -> bool {
    world.as_object().is_some_and(|o| {
        o.contains_key("$seed")
            || o.contains_key("$use")
            || o.contains_key("$from")
            || o.contains_key("$ref")
    })
}

pub(super) fn lookup_world_value<'a>(world: &'a Value, ptr: &str) -> Option<&'a Value> {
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
