//! Pure-Rust stdio JSON-RPC 2.0 MCP server (`pdd mcp`) matching `0.1.54` `try-mcp.mjs`.
//! Raw newline-delimited JSON-RPC 2.0 on stdin/stdout; diagnostics on stderr ONLY.

pub mod judge;
pub mod tools;

use crate::client::auth::CLIENT_VERSION;
use crate::mcp::tools::{list_mcp_tools, McpToolContext};
use pdd_infra::redact::redact_secrets;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, HashMap};
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;

const MAX_REQUEST_BYTES: usize = 1_048_576;
const SUPPORTED_PROTOCOL_VERSIONS: &[&str] = &["2025-06-18", "2025-03-26", "2024-11-05"];

fn jsonrpc_ok(id: Value, result: Value) -> Value {
    serde_json::json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": result,
    })
}

fn jsonrpc_err(id: Value, code: i64, message: &str) -> Value {
    serde_json::json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": {
            "code": code,
            "message": redact_secrets(message, &[]),
        }
    })
}

fn is_valid_jsonrpc_id(id: &Value) -> bool {
    matches!(id, Value::Null | Value::String(_) | Value::Number(_))
}

/// Process a single decoded JSON-RPC 2.0 request object.
/// Returns `Some(response)` for requests with an `id`, or `None` for notifications.
pub fn handle_jsonrpc_message(ctx: &mut McpToolContext, msg: &Value) -> Option<Value> {
    let Some(obj) = msg.as_object() else {
        return Some(jsonrpc_err(Value::Null, -32600, "Invalid Request"));
    };
    if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
        return Some(jsonrpc_err(Value::Null, -32600, "Invalid Request"));
    }
    let Some(method) = obj.get("method").and_then(Value::as_str) else {
        return Some(jsonrpc_err(Value::Null, -32600, "Invalid Request"));
    };
    // Notifications have no id and expect no reply.
    let id_val = obj.get("id")?;
    if !is_valid_jsonrpc_id(id_val) {
        return Some(jsonrpc_err(Value::Null, -32600, "Invalid Request"));
    }
    let req_id = id_val.clone();

    match method {
        "initialize" => {
            let Some(params) = obj.get("params").and_then(Value::as_object) else {
                return Some(jsonrpc_err(req_id, -32602, "Invalid initialize parameters"));
            };
            let Some(proto) = params.get("protocolVersion").and_then(Value::as_str) else {
                return Some(jsonrpc_err(req_id, -32602, "Invalid initialize parameters"));
            };
            if params.contains_key("capabilities") && !params["capabilities"].is_object() {
                return Some(jsonrpc_err(req_id, -32602, "Invalid initialize parameters"));
            }
            if params.contains_key("clientInfo") && !params["clientInfo"].is_object() {
                return Some(jsonrpc_err(req_id, -32602, "Invalid initialize parameters"));
            }
            let negotiated = if SUPPORTED_PROTOCOL_VERSIONS.contains(&proto) {
                proto
            } else {
                SUPPORTED_PROTOCOL_VERSIONS[0]
            };
            Some(jsonrpc_ok(
                req_id,
                serde_json::json!({
                    "protocolVersion": negotiated,
                    "capabilities": {
                        "tools": {}
                    },
                    "serverInfo": {
                        "name": "pdd-try",
                        "version": CLIENT_VERSION,
                    }
                }),
            ))
        }
        "ping" | "tools/list" => {
            if let Some(p) = obj.get("params") {
                if !p.is_object() {
                    return Some(jsonrpc_err(req_id, -32602, "Parameters must be an object"));
                }
            }
            if method == "ping" {
                Some(jsonrpc_ok(req_id, serde_json::json!({})))
            } else {
                Some(jsonrpc_ok(
                    req_id,
                    serde_json::json!({ "tools": list_mcp_tools() }),
                ))
            }
        }
        "tools/call" => {
            let Some(params) = obj.get("params").and_then(Value::as_object) else {
                return Some(jsonrpc_err(req_id, -32602, "Invalid tools/call parameters"));
            };
            let Some(tool_name) = params
                .get("name")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            else {
                return Some(jsonrpc_err(req_id, -32602, "Invalid tools/call parameters"));
            };
            let tool_args = match params.get("arguments") {
                None => Map::new(),
                Some(v) => match v.as_object() {
                    Some(o) => o.clone(),
                    None => {
                        return Some(jsonrpc_err(req_id, -32602, "Invalid tools/call parameters"));
                    }
                },
            };

            match ctx.call_tool(tool_name, &tool_args) {
                Ok(val) => {
                    let text = serde_json::to_string(&val).unwrap_or_else(|_| "{}".to_string());
                    Some(jsonrpc_ok(
                        req_id,
                        serde_json::json!({
                            "content": [{ "type": "text", "text": text }],
                            "structuredContent": val,
                        }),
                    ))
                }
                Err(err_msg) => {
                    let clean = redact_secrets(&err_msg, &[]);
                    Some(jsonrpc_ok(
                        req_id,
                        serde_json::json!({
                            "content": [{ "type": "text", "text": clean }],
                            "isError": true,
                        }),
                    ))
                }
            }
        }
        other => Some(jsonrpc_err(
            req_id,
            -32601,
            &format!("Method not found: {other}"),
        )),
    }
}

/// Serve JSON-RPC 2.0 MCP over any `BufRead` / `Write` pair (for both stdio and unit tests).
pub fn serve_mcp_io<R: BufRead, W: Write, WE: Write>(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    mut input: R,
    mut output: W,
    mut err_out: WE,
) -> i32 {
    let mut ctx = McpToolContext::new(cwd.to_path_buf(), env.clone());
    let mut replay: HashMap<String, (Value, Value)> = HashMap::new();
    let mut line = String::new();
    loop {
        line.clear();
        match input.read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {
                if line.len() > MAX_REQUEST_BYTES {
                    let resp = jsonrpc_err(Value::Null, -32600, "Request exceeds 1 MiB");
                    let encoded = serde_json::to_string(&resp).unwrap_or_default();
                    if writeln!(output, "{encoded}").is_err() || output.flush().is_err() {
                        break;
                    }
                    continue;
                }
                let trimmed = line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                let reply = match serde_json::from_str::<Value>(trimmed) {
                    Ok(msg) => {
                        let id_key = msg.as_object().and_then(|o| o.get("id")).map(|id| {
                            let kind = match id {
                                Value::String(_) => "string",
                                Value::Number(_) => "number",
                                Value::Null => "null",
                                _ => "other",
                            };
                            format!("{kind}:{id}")
                        });
                        if let Some(ref key) = id_key {
                            // Compare values, not text: key order must not matter.
                            let sig = msg.clone();
                            if let Some((prev_sig, prev_resp)) = replay.get(key) {
                                if prev_sig == &sig {
                                    Some(prev_resp.clone())
                                } else {
                                    Some(jsonrpc_err(
                                        msg["id"].clone(),
                                        -32600,
                                        "Request ID already used for a different request",
                                    ))
                                }
                            } else {
                                let resp = handle_jsonrpc_message(&mut ctx, &msg);
                                if let Some(ref r) = resp {
                                    if replay.len() >= 1024 {
                                        if let Some(first_k) = replay.keys().next().cloned() {
                                            replay.remove(&first_k);
                                        }
                                    }
                                    replay.insert(key.clone(), (sig, r.clone()));
                                }
                                resp
                            }
                        } else {
                            handle_jsonrpc_message(&mut ctx, &msg)
                        }
                    }
                    Err(e) => Some(jsonrpc_err(
                        Value::Null,
                        -32700,
                        &format!("Parse error: {e}"),
                    )),
                };
                if let Some(resp) = reply {
                    let encoded = serde_json::to_string(&resp).unwrap_or_default();
                    if writeln!(output, "{encoded}").is_err() || output.flush().is_err() {
                        break;
                    }
                }
            }
            Err(e) => {
                let _ = writeln!(err_out, "pdd mcp read error: {e}");
                return 1;
            }
        }
    }
    0
}

pub fn run_mcp(cwd: &Path, env: &BTreeMap<String, String>) -> i32 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let stderr = io::stderr();
    serve_mcp_io(
        cwd,
        env,
        BufReader::new(stdin.lock()),
        stdout.lock(),
        stderr.lock(),
    )
}
