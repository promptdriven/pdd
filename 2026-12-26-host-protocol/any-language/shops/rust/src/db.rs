use serde_json::Value;

pub fn query(sql: &str, params: &[Value]) -> Vec<Value> {
    panic!("no database configured for {sql} {}", params.len())
}
