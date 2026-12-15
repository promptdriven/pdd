// Prompt: prompts/cli/infra-toml.prompt.md

use serde_json::{Map, Number, Value};

/// Parse a TOML document into a `serde_json::Value` tree.
pub fn parse_toml_to_json(raw: &str) -> Result<Value, String> {
    let parsed: toml::Value = toml::from_str(raw).map_err(|e| e.to_string())?;
    Ok(toml_to_json(parsed))
}

fn toml_to_json(value: toml::Value) -> Value {
    match value {
        toml::Value::String(s) => Value::String(s),
        toml::Value::Integer(n) => Value::Number(Number::from(n)),
        toml::Value::Float(f) => Number::from_f64(f)
            .map(Value::Number)
            .unwrap_or(Value::Null),
        toml::Value::Boolean(b) => Value::Bool(b),
        toml::Value::Datetime(dt) => Value::String(dt.to_string()),
        toml::Value::Array(items) => Value::Array(items.into_iter().map(toml_to_json).collect()),
        toml::Value::Table(table) => {
            let mut map = Map::new();
            for (k, v) in table {
                map.insert(k, toml_to_json(v));
            }
            Value::Object(map)
        }
    }
}
