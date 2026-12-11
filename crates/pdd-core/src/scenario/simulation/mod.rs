//! Universal simulation binding defaults, 1-line compact shorthands, and offline
//! structural + `initial_world` + `scalar-input` validation matching `prompt-runtime`.

mod normalize;
mod validate;

pub(crate) use normalize::{
    normalize_simulation_map_exact, normalize_simulation_overrides_exact,
    simulation_needs_normalization_exact, simulation_needs_normalization_val,
};
pub use validate::{validate_scenario_simulation, validate_scenario_simulation_with_files};

use serde_json::{Map, Value};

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
