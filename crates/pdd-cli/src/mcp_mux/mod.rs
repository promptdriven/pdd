// Prompt: prompts/cli/mcp-multiplexer.prompt.md

//! Native Rust JSON-RPC 2.0 stdio multiplexer for `pdd mcp`.
//!
//! Preserves all 6 Prompt Space `try_*` tools from `@promptdriven/runtime-client` while
//! natively serving 9 safe Tier 1 / Tier 2 PDD Cloud billing, accounts, and access tools
//! and structurally refusing all Tier 3 mutators.

use crate::billing::execute_billing_mcp_tool;
use crate::billing::redact::{redact_billing_text, scrub_billing_json};
use crate::dispatch::RunCliOptions;
use pdd_accounts::cloud::client::{cloud_accounts_request_with_headers, CloudRequestOptions};
use pdd_infra::redact::known_secret_values;
use pdd_runtime::{preflight_mcp_runtime_policy, run_mcp, spawn_mcp_child, SpawnedMcpChild};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;
use std::process::{ChildStdin, ChildStdout};
use std::time::{Duration, Instant};

const MAX_MCP_FRAME_BYTES: usize = 16 * 1024 * 1024;
const MAX_MCP_HEADER_LINE_BYTES: usize = 8 * 1024;
const MAX_MCP_HEADER_COUNT: usize = 32;
const SUPPORTED_PROTOCOL_VERSIONS: &[&str] = &["2025-06-18", "2025-03-26", "2024-11-05"];
const CLOUD_READ_TIMEOUT_MS: i64 = 25_000;

/// Exact 9-tool allowlist of native Tier 1 (read-only) and Tier 2 ($0 / browser-gated)
/// MCP tools exposed by `pdd mcp`. Tier 3 mutators are structurally excluded.
pub const NATIVE_MCP_TOOL_NAMES: &[&str] = &[
    "pdd_billing_status",
    "pdd_billing_packs",
    "pdd_billing_history",
    "pdd_billing_receipt",
    "pdd_billing_claim_starter",
    "pdd_billing_checkout",
    "pdd_billing_setup_card",
    "pdd_accounts_list",
    "pdd_access_status",
];

/// Returns the ordered JSON definitions of the 9 native Rust `pdd_*` MCP tools.
pub fn native_mcp_tool_definitions() -> Vec<Value> {
    vec![
        json!({
            "name": "pdd_billing_status",
            "description": "Read-only: inspect your PDD Cloud credit wallet balances (gift, earned, pending, purchased), spend rate, masked auto-reload status, and shared seat reserves.",
            "inputSchema": {
                "type": "object",
                "properties": {},
                "additionalProperties": false
            }
        }),
        json!({
            "name": "pdd_billing_packs",
            "description": "Read-only: list published PDD Cloud credit packs and custom top-up USD/credit limits and remaining cap.",
            "inputSchema": {
                "type": "object",
                "properties": {},
                "additionalProperties": false
            }
        }),
        json!({
            "name": "pdd_billing_history",
            "description": "Read-only: list recent grouped PDD Cloud billing activity or raw ledger entries (limit 1..200).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "limit": {
                        "type": "integer",
                        "minimum": 1,
                        "maximum": 200,
                        "description": "Maximum items to return (default 50, max 200)."
                    },
                    "raw": {
                        "type": "boolean",
                        "description": "Return raw ledger entries instead of grouped activity."
                    }
                },
                "additionalProperties": false
            }
        }),
        json!({
            "name": "pdd_billing_receipt",
            "description": "Read-only: fetch an owner-scoped private PDD Cloud payment and CA SB 122 tax receipt by payment reference.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "payment_ref": {
                        "type": "string",
                        "minLength": 1,
                        "description": "Payment reference (e.g. Stripe PaymentIntent ID)."
                    }
                },
                "required": ["payment_ref"],
                "additionalProperties": false
            }
        }),
        json!({
            "name": "pdd_billing_claim_starter",
            "description": "Safe ($0 idempotent): claim your one-time eligible PDD Cloud starter credit grant.",
            "inputSchema": {
                "type": "object",
                "properties": {},
                "additionalProperties": false
            }
        }),
        json!({
            "name": "pdd_billing_checkout",
            "description": "Human-gated browser handoff (never silent-charges): create a Stripe Checkout URL and CA SB 122 tax quote for one credit pack or custom USD/credit top-up. Requires billing country (plus US state and 5-digit ZIP for US) unless saved locally.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pack_id": {
                        "type": "string",
                        "description": "Published pack ID from pdd_billing_packs (mutually exclusive with usd/custom_usd_cents/credits/custom_pddc)."
                    },
                    "usd": {
                        "type": "integer",
                        "minimum": 5,
                        "maximum": 100,
                        "description": "Whole-dollar custom top-up from 5 to 100."
                    },
                    "custom_usd_cents": {
                        "type": "integer",
                        "minimum": 500,
                        "maximum": 10000,
                        "description": "Whole-dollar custom top-up in USD cents (500..10000, multiples of 100)."
                    },
                    "credits": {
                        "type": "integer",
                        "minimum": 1,
                        "description": "Custom top-up in credits."
                    },
                    "custom_pddc": {
                        "type": "integer",
                        "minimum": 1,
                        "description": "Alias for credits."
                    },
                    "country": {
                        "type": "string",
                        "description": "2-letter ISO country code for tax sourcing (e.g. US, GB, CA)."
                    },
                    "state": {
                        "type": "string",
                        "description": "2-letter US state code (required when country is US, e.g. CA)."
                    },
                    "postal_code": {
                        "type": "string",
                        "description": "5-digit US ZIP or ZIP+4 (required when country is US, e.g. 94105)."
                    },
                    "zip": {
                        "type": "string",
                        "description": "Alias for postal_code."
                    },
                    "city": {
                        "type": "string",
                        "description": "Optional billing city."
                    },
                    "use": {
                        "type": "string",
                        "enum": ["personal", "business"],
                        "description": "Personal or business use (default personal)."
                    },
                    "sourcing": {
                        "type": "object",
                        "description": "Optional nested { first_use_address: { country, state?, postal_code?, city? } }."
                    },
                    "idempotency_key": {
                        "type": "string",
                        "description": "Optional caller-supplied idempotency key for safe retries."
                    }
                },
                "additionalProperties": false
            }
        }),
        json!({
            "name": "pdd_billing_setup_card",
            "description": "Safe ($0 browser handoff): generate a $0 Stripe Setup Checkout URL so a human can save or replace a card in their browser. Never enables auto-reload.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "threshold_pddc": {
                        "type": "integer",
                        "minimum": 1,
                        "description": "Optional initial balance threshold in credits."
                    },
                    "amount_pddc": {
                        "type": "integer",
                        "minimum": 1,
                        "description": "Optional initial reload amount in credits."
                    },
                    "country": { "type": "string" },
                    "state": { "type": "string" },
                    "postal_code": { "type": "string" },
                    "zip": { "type": "string" },
                    "city": { "type": "string" },
                    "sourcing": { "type": "object" }
                },
                "additionalProperties": false
            }
        }),
        json!({
            "name": "pdd_accounts_list",
            "description": "Read-only, secret-free: list your enrolled PDD Cloud Accounts seats (Codex, Claude, Antigravity) and quota summaries without ever returning credentials or tokens.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "provider": {
                        "type": "string",
                        "enum": ["codex", "claude", "agy"],
                        "description": "Optional provider filter."
                    },
                    "fresh": {
                        "type": "boolean",
                        "description": "Ask PDD Cloud to refresh cached seat quotas (default false)."
                    }
                },
                "additionalProperties": false
            }
        }),
        json!({
            "name": "pdd_access_status",
            "description": "Read-only: check your PDD Cloud / Prompt Interpreter waitlist access status without submitting or accepting Terms.",
            "inputSchema": {
                "type": "object",
                "properties": {},
                "additionalProperties": false
            }
        }),
    ]
}

fn is_native_mcp_tool(name: &str) -> bool {
    NATIVE_MCP_TOOL_NAMES.contains(&name)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WireFraming {
    Ndjson,
    ContentLength,
}

#[derive(Debug)]
struct ReadFrameError {
    framing: WireFraming,
    is_fatal_io: bool,
    message: String,
}

/// Reads a single `\n`-terminated line up to `max_bytes` WITHOUT unbounded heap allocation.
/// Returns `Ok(None)` on clean EOF before reading any bytes.
fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    max_bytes: usize,
) -> Result<Option<String>, ReadFrameError> {
    let mut buf = Vec::new();
    loop {
        let avail = reader.fill_buf().map_err(|e| ReadFrameError {
            framing: WireFraming::Ndjson,
            is_fatal_io: true,
            message: format!("stdin read error: {e}"),
        })?;
        if avail.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            }
            break;
        }
        if let Some(pos) = avail.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if buf.len() + take > max_bytes {
                reader.consume(take);
                return Err(ReadFrameError {
                    framing: WireFraming::Ndjson,
                    is_fatal_io: false,
                    message: "MCP frame exceeded size limit".to_string(),
                });
            }
            buf.extend_from_slice(&avail[..take]);
            reader.consume(take);
            break;
        }
        let chunk_len = avail.len();
        if buf.len() + chunk_len > max_bytes {
            // Drain up to newline or fail fatally so stream cannot desync unboundedly.
            reader.consume(chunk_len);
            return Err(ReadFrameError {
                framing: WireFraming::Ndjson,
                is_fatal_io: true,
                message: "MCP frame exceeded size limit".to_string(),
            });
        }
        buf.extend_from_slice(avail);
        reader.consume(chunk_len);
    }
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| ReadFrameError {
            framing: WireFraming::Ndjson,
            is_fatal_io: false,
            message: format!("invalid UTF-8 in MCP frame: {e}"),
        })
}

fn looks_like_mcp_header(trimmed: &str) -> bool {
    if trimmed.starts_with('{') || trimmed.starts_with('[') {
        return false;
    }
    let Some((name, _)) = trimmed.split_once(':') else {
        return false;
    };
    let name = name.trim();
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

fn read_mcp_frame<R: BufRead>(
    reader: &mut R,
    default_framing: WireFraming,
) -> Result<Option<(WireFraming, Value)>, ReadFrameError> {
    loop {
        let Some(line) = read_bounded_line(reader, MAX_MCP_FRAME_BYTES)? else {
            return Ok(None);
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('{') {
            let val: Value = serde_json::from_str(trimmed).map_err(|e| ReadFrameError {
                framing: WireFraming::Ndjson,
                is_fatal_io: false,
                message: e.to_string(),
            })?;
            return Ok(Some((WireFraming::Ndjson, val)));
        }
        if looks_like_mcp_header(trimmed) {
            if line.len() > MAX_MCP_HEADER_LINE_BYTES {
                return Err(ReadFrameError {
                    framing: WireFraming::ContentLength,
                    is_fatal_io: true,
                    message: "MCP header line exceeded size limit".to_string(),
                });
            }
            let mut content_length: Option<usize> = None;
            let mut header_count = 0usize;
            let mut current = line;
            loop {
                let htrim = current.trim();
                if htrim.is_empty() {
                    break;
                }
                header_count += 1;
                if header_count > MAX_MCP_HEADER_COUNT {
                    return Err(ReadFrameError {
                        framing: WireFraming::ContentLength,
                        is_fatal_io: true,
                        message: "Too many MCP headers".to_string(),
                    });
                }
                if let Some((hdr_name, hdr_val)) = htrim.split_once(':') {
                    if hdr_name.trim().eq_ignore_ascii_case("content-length") {
                        let parsed =
                            hdr_val
                                .trim()
                                .parse::<usize>()
                                .map_err(|e| ReadFrameError {
                                    framing: WireFraming::ContentLength,
                                    is_fatal_io: true,
                                    message: format!("Invalid Content-Length: {e}"),
                                })?;
                        content_length = Some(parsed);
                    }
                }
                let Some(next_line) = read_bounded_line(reader, MAX_MCP_HEADER_LINE_BYTES)
                    .map_err(|mut err| {
                        err.framing = WireFraming::ContentLength;
                        err.is_fatal_io = true;
                        err
                    })?
                else {
                    return Ok(None);
                };
                current = next_line;
            }
            let len = content_length.ok_or_else(|| ReadFrameError {
                framing: WireFraming::ContentLength,
                is_fatal_io: true,
                message: "Missing Content-Length header".to_string(),
            })?;
            if len == 0 || len > MAX_MCP_FRAME_BYTES {
                return Err(ReadFrameError {
                    framing: WireFraming::ContentLength,
                    is_fatal_io: true,
                    message: "Invalid Content-Length".to_string(),
                });
            }
            let mut body = vec![0u8; len];
            reader.read_exact(&mut body).map_err(|e| ReadFrameError {
                framing: WireFraming::ContentLength,
                is_fatal_io: true,
                message: format!("Unexpected EOF reading MCP body: {e}"),
            })?;
            let val: Value = serde_json::from_slice(&body).map_err(|e| ReadFrameError {
                framing: WireFraming::ContentLength,
                is_fatal_io: false,
                message: e.to_string(),
            })?;
            return Ok(Some((WireFraming::ContentLength, val)));
        }
        // Unknown leading line: try parsing as JSON so malformed lines return JSON-RPC parse error.
        let val: Value = serde_json::from_str(trimmed).map_err(|e| ReadFrameError {
            framing: default_framing,
            is_fatal_io: false,
            message: e.to_string(),
        })?;
        return Ok(Some((default_framing, val)));
    }
}

fn write_mcp_frame<W: Write + ?Sized>(
    writer: &mut W,
    framing: WireFraming,
    msg: &Value,
) -> io::Result<()> {
    let body = serde_json::to_string(msg).unwrap_or_else(|_| "{}".to_string());
    match framing {
        WireFraming::Ndjson => {
            writer.write_all(body.as_bytes())?;
            writer.write_all(b"\n")?;
        }
        WireFraming::ContentLength => {
            write!(writer, "Content-Length: {}\r\n\r\n{}", body.len(), body)?;
        }
    }
    writer.flush()
}

fn jsonrpc_result(id: &Value, result: Value) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": result,
    })
}

fn jsonrpc_error(id: &Value, code: i64, message: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": {
            "code": code,
            "message": message,
        }
    })
}

fn project_safe_accounts_list(
    raw: &Value,
    provider_filter: Option<&str>,
    secrets: &[String],
) -> Value {
    let mut out_accounts = Vec::new();
    let arr = raw
        .get("accounts")
        .and_then(Value::as_array)
        .or_else(|| raw.as_array());
    if let Some(items) = arr {
        for item in items {
            let Some(obj) = item.as_object() else {
                continue;
            };
            if let Some(want_provider) = provider_filter {
                if obj.get("provider").and_then(Value::as_str) != Some(want_provider) {
                    continue;
                }
            }
            let mut safe = Map::new();
            for key in [
                "account_id",
                "id",
                "label",
                "provider",
                "plan",
                "state",
                "selection_state",
                "status",
                "is_owner",
                "owner_login",
                "owner_github_login",
                "shared",
                "runtime_shared",
                "paused",
                "revoked",
                "interpreter_enabled",
                "provider_email",
                "email",
                "reauth_reason",
                "reauth_at",
                "needs_reauth",
                "five_hour_left_percent",
                "five_hour_used_percent",
                "five_hour_reset_at",
                "weekly_left_percent",
                "weekly_used_percent",
                "weekly_reset_at",
                "reset_at",
                "cooling_until",
                "limit_reached",
                "last_refresh_at",
                "last_checked_at",
                "stale",
                "active",
                "agy_quota_groups",
                "reset_credits_available",
                "next_reset_credit_expires_at",
                "funding_mode",
                "overage_credits",
            ] {
                if let Some(v) = obj.get(key) {
                    safe.insert(key.to_string(), v.clone());
                }
            }
            out_accounts.push(Value::Object(safe));
        }
    }
    let mut payload = json!({
        "ok": true,
        "accounts": out_accounts,
    });
    scrub_billing_json(&mut payload, secrets);
    payload
}

fn project_safe_access_status(raw: &Value, secrets: &[String]) -> Value {
    let mut safe = Map::new();
    safe.insert("ok".to_string(), Value::Bool(true));
    if let Some(obj) = raw.as_object() {
        for key in [
            "status",
            "requested_at",
            "reviewed_at",
            "rejection_reason",
            "current_terms_version",
            "github_login",
        ] {
            if let Some(v) = obj.get(key) {
                safe.insert(key.to_string(), v.clone());
            }
        }
    }
    let mut payload = Value::Object(safe);
    scrub_billing_json(&mut payload, secrets);
    payload
}

fn execute_native_tool(
    name: &str,
    arguments: &Value,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    secrets: &[String],
) -> Value {
    let res: Result<Value, String> = match name {
        "pdd_billing_status"
        | "pdd_billing_packs"
        | "pdd_billing_history"
        | "pdd_billing_receipt"
        | "pdd_billing_claim_starter"
        | "pdd_billing_checkout"
        | "pdd_billing_setup_card" => execute_billing_mcp_tool(name, arguments, cwd, env),
        "pdd_accounts_list" => {
            let Some(arg_map) = arguments.as_object() else {
                return json!({
                    "content": [{ "type": "text", "text": "invalid_arguments: arguments must be a JSON object." }],
                    "isError": true,
                });
            };
            for k in arg_map.keys() {
                if !matches!(k.as_str(), "provider" | "fresh") {
                    return json!({
                        "content": [{ "type": "text", "text": format!("invalid_arguments: unknown parameter \"{k}\".") }],
                        "isError": true,
                    });
                }
            }
            let fresh = match arg_map.get("fresh") {
                None => false,
                Some(Value::Bool(b)) => *b,
                Some(_) => {
                    return json!({
                        "content": [{ "type": "text", "text": "invalid_arguments: \"fresh\" must be a boolean." }],
                        "isError": true,
                    });
                }
            };
            let provider = match arg_map.get("provider") {
                None | Some(Value::Null) => None,
                Some(Value::String(s)) => {
                    if !matches!(s.as_str(), "codex" | "claude" | "agy") {
                        return json!({
                            "content": [{ "type": "text", "text": "invalid_arguments: provider must be codex, claude, or agy." }],
                            "isError": true,
                        });
                    }
                    Some(s.as_str())
                }
                Some(_) => {
                    return json!({
                        "content": [{ "type": "text", "text": "invalid_arguments: \"provider\" must be a string." }],
                        "isError": true,
                    });
                }
            };
            let path = if fresh {
                "/v1/accounts?refresh=true"
            } else {
                "/v1/accounts"
            };
            cloud_accounts_request_with_headers(
                "GET",
                path,
                &CloudRequestOptions {
                    body: None,
                    cwd,
                    env,
                    timeout_ms: CLOUD_READ_TIMEOUT_MS,
                    max_retries: Some(1),
                    deadline_ms: None,
                },
                &[],
            )
            .map(|val| project_safe_accounts_list(&val, provider, secrets))
            .map_err(|e| redact_billing_text(e.message(), secrets))
        }
        "pdd_access_status" => {
            if let Some(arg_map) = arguments.as_object() {
                if !arg_map.is_empty() {
                    return json!({
                        "content": [{ "type": "text", "text": "invalid_arguments: pdd_access_status accepts no arguments." }],
                        "isError": true,
                    });
                }
            }
            cloud_accounts_request_with_headers(
                "GET",
                "/v1/accounts/request-access",
                &CloudRequestOptions {
                    body: None,
                    cwd,
                    env,
                    timeout_ms: CLOUD_READ_TIMEOUT_MS,
                    max_retries: Some(1),
                    deadline_ms: None,
                },
                &[],
            )
            .map(|val| project_safe_access_status(&val, secrets))
            .map_err(|e| redact_billing_text(e.message(), secrets))
        }
        _ => Err(format!("Unknown native tool: {name}")),
    };

    match res {
        Ok(mut structured) => {
            scrub_billing_json(&mut structured, secrets);
            let text = serde_json::to_string(&structured).unwrap_or_else(|_| "{}".to_string());
            let safe_text = redact_billing_text(&text, secrets);
            json!({
                "content": [{ "type": "text", "text": safe_text }],
                "structuredContent": structured,
            })
        }
        Err(err_msg) => {
            let safe_err = redact_billing_text(&err_msg, secrets);
            json!({
                "content": [{ "type": "text", "text": safe_err }],
                "isError": true,
            })
        }
    }
}

struct DownstreamTryBackend {
    _guard: SpawnedMcpChild,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_internal_id: u64,
}

impl DownstreamTryBackend {
    fn spawn_and_handshake(
        cwd: &Path,
        env: &BTreeMap<String, String>,
        init_params: Option<&Value>,
        saw_initialized: bool,
    ) -> Result<Self, String> {
        let mut spawned = spawn_mcp_child(cwd, env).map_err(|(_, msg)| msg)?;
        let stdin = spawned
            .child
            .stdin
            .take()
            .ok_or_else(|| "Downstream MCP child missing stdin pipe".to_string())?;
        let stdout = spawned
            .child
            .stdout
            .take()
            .ok_or_else(|| "Downstream MCP child missing stdout pipe".to_string())?;
        let mut backend = Self {
            _guard: spawned,
            stdin,
            stdout: BufReader::new(stdout),
            next_internal_id: 900_000,
        };
        let default_init = json!({
            "protocolVersion": SUPPORTED_PROTOCOL_VERSIONS[0],
            "capabilities": {},
            "clientInfo": { "name": "pdd-mcp-mux", "version": env!("CARGO_PKG_VERSION") }
        });
        let init_req_id = backend.alloc_id();
        let init_req = json!({
            "jsonrpc": "2.0",
            "id": init_req_id,
            "method": "initialize",
            "params": init_params.unwrap_or(&default_init),
        });
        let _ = backend.round_trip(&init_req, None, WireFraming::Ndjson)?;
        if saw_initialized {
            let notif = json!({ "jsonrpc": "2.0", "method": "notifications/initialized" });
            let _ = backend.send_notification(&notif);
        }
        Ok(backend)
    }

    fn alloc_id(&mut self) -> Value {
        self.next_internal_id += 1;
        Value::String(format!("__pdd_mux_{}", self.next_internal_id))
    }

    fn send_notification(&mut self, msg: &Value) -> Result<(), String> {
        write_mcp_frame(&mut self.stdin, WireFraming::Ndjson, msg)
            .map_err(|e| format!("Downstream MCP write error: {e}"))
    }

    fn round_trip(
        &mut self,
        req: &Value,
        mut parent_out: Option<&mut dyn Write>,
        parent_framing: WireFraming,
    ) -> Result<Value, String> {
        let expected_id = req.get("id").cloned().unwrap_or(Value::Null);
        write_mcp_frame(&mut self.stdin, WireFraming::Ndjson, req)
            .map_err(|e| format!("Downstream MCP write error: {e}"))?;
        for _ in 0..4096 {
            let Some((_, frame)) = read_mcp_frame(&mut self.stdout, WireFraming::Ndjson)
                .map_err(|e| format!("Downstream MCP read error: {}", e.message))?
            else {
                return Err(
                    "Downstream Prompt Interpreter MCP server closed unexpectedly.".to_string(),
                );
            };
            // Forward intermediate server notifications (e.g. notifications/progress) to parent.
            if frame.get("method").is_some() && frame.get("id").is_none() {
                if let Some(ref mut out) = parent_out {
                    let _ = write_mcp_frame(*out, parent_framing, &frame);
                }
                continue;
            }
            if frame.get("id") == Some(&expected_id) {
                return Ok(frame);
            }
        }
        Err("Downstream Prompt Interpreter MCP server did not respond.".to_string())
    }

    fn shutdown(mut self) {
        drop(self.stdin);
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            match self._guard.child.try_wait() {
                Ok(Some(_)) => return,
                Ok(None) if Instant::now() < deadline => {
                    std::thread::sleep(Duration::from_millis(20));
                }
                _ => {
                    let _ = self._guard.child.kill();
                    let _ = self._guard.child.wait();
                    return;
                }
            }
        }
    }
}

fn merge_tools_list(downstream_tools: Vec<Value>) -> Vec<Value> {
    let mut merged = Vec::new();
    let mut seen = BTreeSet::new();
    for tool in downstream_tools {
        if let Some(name) = tool.get("name").and_then(Value::as_str) {
            // Never allow downstream tools to shadow or inject pdd_* namespace tools.
            if name.to_ascii_lowercase().starts_with("pdd_") {
                continue;
            }
            if seen.insert(name.to_string()) {
                merged.push(tool);
            }
        }
    }
    for tool in native_mcp_tool_definitions() {
        if let Some(name) = tool.get("name").and_then(Value::as_str) {
            if seen.insert(name.to_string()) {
                merged.push(tool);
            }
        }
    }
    merged
}

fn reset_dead_downstream(downstream: &mut Option<DownstreamTryBackend>) {
    if let Some(dead) = downstream.take() {
        dead.shutdown();
    }
}

fn ensure_downstream<'a>(
    downstream: &'a mut Option<DownstreamTryBackend>,
    downstream_failed: &mut Option<String>,
    saved_init_params: Option<&Value>,
    saw_initialized: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<&'a mut DownstreamTryBackend, String> {
    if downstream.is_none() {
        if let Some(ref err) = downstream_failed {
            return Err(err.clone());
        }
        match DownstreamTryBackend::spawn_and_handshake(
            cwd,
            env,
            saved_init_params,
            saw_initialized,
        ) {
            Ok(child) => *downstream = Some(child),
            Err(err) => {
                *downstream_failed = Some(err.clone());
                return Err(err);
            }
        }
    }
    Ok(downstream.as_mut().expect("downstream initialized"))
}

/// Runs the native Rust stdio JSON-RPC 2.0 MCP multiplexer for `pdd mcp`.
pub fn run_mcp_multiplexer(opts: &RunCliOptions<'_>, server_version: &str) -> i32 {
    // Fail-closed runtime policy preflight (rejects symlinked/invalid pdd.json with exit 4).
    if let Err(code) = preflight_mcp_runtime_policy(opts.cwd) {
        return code;
    }

    // Preserve internal snapshot reload used by `try_save_case`.
    if opts
        .env
        .get("PDD_INTERNAL_MCP_SNAPSHOT")
        .is_some_and(|v| v == "1")
    {
        return run_mcp(opts.cwd, opts.env);
    }

    let secrets = known_secret_values(opts.env, &[]);
    let stdin = io::stdin();
    let mut reader = BufReader::new(stdin.lock());
    let stdout = io::stdout();
    let mut writer = stdout.lock();

    let mut downstream: Option<DownstreamTryBackend> = None;
    let mut downstream_failed: Option<String> = None;
    let mut saved_init_params: Option<Value> = None;
    let mut saw_initialized = false;
    let mut last_framing = WireFraming::Ndjson;

    loop {
        let frame = match read_mcp_frame(&mut reader, last_framing) {
            Ok(Some(f)) => f,
            Ok(None) => break,
            Err(err) => {
                let err_resp = jsonrpc_error(
                    &Value::Null,
                    -32700,
                    &redact_billing_text(&format!("Parse error: {}", err.message), &secrets),
                );
                let write_ok = write_mcp_frame(&mut writer, err.framing, &err_resp).is_ok();
                if err.is_fatal_io || !write_ok {
                    break;
                }
                continue;
            }
        };
        let (framing, msg) = frame;
        last_framing = framing;
        let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
        let id_opt = msg.get("id");

        // Notifications have no `id`: forward to downstream if running, never write a response.
        if id_opt.is_none() {
            if method == "notifications/initialized" {
                saw_initialized = true;
            }
            if let Some(ref mut child) = downstream {
                if child.send_notification(&msg).is_err() {
                    reset_dead_downstream(&mut downstream);
                }
            }
            continue;
        }
        let id = id_opt.expect("id checked").clone();

        if msg.get("jsonrpc").and_then(Value::as_str) != Some("2.0") || method.is_empty() {
            if write_mcp_frame(
                &mut writer,
                framing,
                &jsonrpc_error(&id, -32600, "Invalid Request"),
            )
            .is_err()
            {
                break;
            }
            continue;
        }

        let response = match method {
            "initialize" => {
                let params = msg.get("params");
                let valid_init = params.and_then(Value::as_object).is_some_and(|p| {
                    p.get("protocolVersion").and_then(Value::as_str).is_some()
                        && p.get("capabilities").is_some_and(Value::is_object)
                        && p.get("clientInfo").is_some_and(Value::is_object)
                });
                if !valid_init {
                    jsonrpc_error(&id, -32602, "Invalid initialize parameters")
                } else {
                    saved_init_params = params.cloned();
                    let requested_ver = params
                        .and_then(|p| p.get("protocolVersion"))
                        .and_then(Value::as_str)
                        .unwrap_or(SUPPORTED_PROTOCOL_VERSIONS[0]);
                    let protocol_version = if SUPPORTED_PROTOCOL_VERSIONS.contains(&requested_ver) {
                        requested_ver
                    } else {
                        SUPPORTED_PROTOCOL_VERSIONS[0]
                    };
                    jsonrpc_result(
                        &id,
                        json!({
                            "protocolVersion": protocol_version,
                            "capabilities": { "tools": {} },
                            "serverInfo": {
                                "name": "pdd-try",
                                "version": server_version,
                            }
                        }),
                    )
                }
            }
            "ping" => jsonrpc_result(&id, json!({})),
            "tools/list" => {
                if let Some(params) = msg.get("params") {
                    if !params.is_object() {
                        if write_mcp_frame(
                            &mut writer,
                            framing,
                            &jsonrpc_error(&id, -32602, "Parameters must be an object"),
                        )
                        .is_err()
                        {
                            break;
                        }
                        continue;
                    }
                }
                let downstream_tools = match ensure_downstream(
                    &mut downstream,
                    &mut downstream_failed,
                    saved_init_params.as_ref(),
                    saw_initialized,
                    opts.cwd,
                    opts.env,
                ) {
                    Ok(child) => {
                        let req_id = child.alloc_id();
                        let fwd = json!({
                            "jsonrpc": "2.0",
                            "id": req_id,
                            "method": "tools/list",
                            "params": msg.get("params").cloned().unwrap_or_else(|| json!({})),
                        });
                        match child.round_trip(&fwd, None, framing) {
                            Ok(reply) => reply
                                .pointer("/result/tools")
                                .and_then(Value::as_array)
                                .cloned()
                                .unwrap_or_default(),
                            Err(_) => {
                                reset_dead_downstream(&mut downstream);
                                Vec::new()
                            }
                        }
                    }
                    Err(_) => Vec::new(),
                };
                jsonrpc_result(&id, json!({ "tools": merge_tools_list(downstream_tools) }))
            }
            "tools/call" => {
                let Some(params) = msg.get("params").and_then(Value::as_object) else {
                    if write_mcp_frame(
                        &mut writer,
                        framing,
                        &jsonrpc_error(&id, -32602, "Invalid tools/call parameters"),
                    )
                    .is_err()
                    {
                        break;
                    }
                    continue;
                };
                let Some(tool_name) = params
                    .get("name")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                else {
                    if write_mcp_frame(
                        &mut writer,
                        framing,
                        &jsonrpc_error(&id, -32602, "Invalid tools/call parameters"),
                    )
                    .is_err()
                    {
                        break;
                    }
                    continue;
                };
                let arguments = match params.get("arguments") {
                    None => Value::Object(Map::new()),
                    Some(v) if v.is_object() => v.clone(),
                    Some(_) => {
                        if write_mcp_frame(
                            &mut writer,
                            framing,
                            &jsonrpc_error(&id, -32602, "Invalid tools/call parameters"),
                        )
                        .is_err()
                        {
                            break;
                        }
                        continue;
                    }
                };

                if is_native_mcp_tool(tool_name) {
                    let result =
                        execute_native_tool(tool_name, &arguments, opts.cwd, opts.env, &secrets);
                    jsonrpc_result(&id, result)
                } else if tool_name.to_ascii_lowercase().starts_with("pdd_") {
                    // Structurally refuse Tier 3 mutators and any non-allowlisted pdd_* tool
                    // (case-insensitively) with zero HTTP calls and zero downstream forwarding.
                    jsonrpc_error(
                        &id,
                        -32601,
                        &format!(
                            "Tool \"{tool_name}\" is not exposed over MCP. Run the corresponding `pdd` CLI command in your terminal instead."
                        ),
                    )
                } else {
                    match ensure_downstream(
                        &mut downstream,
                        &mut downstream_failed,
                        saved_init_params.as_ref(),
                        saw_initialized,
                        opts.cwd,
                        opts.env,
                    ) {
                        Ok(child) => match child.round_trip(&msg, Some(&mut writer), framing) {
                            Ok(reply) => reply,
                            Err(err) => {
                                reset_dead_downstream(&mut downstream);
                                jsonrpc_error(&id, -32603, &redact_billing_text(&err, &secrets))
                            }
                        },
                        Err(err) => jsonrpc_error(
                            &id,
                            -32603,
                            &redact_billing_text(
                                &format!("Prompt Interpreter MCP backend unavailable: {err}"),
                                &secrets,
                            ),
                        ),
                    }
                }
            }
            _ => match ensure_downstream(
                &mut downstream,
                &mut downstream_failed,
                saved_init_params.as_ref(),
                saw_initialized,
                opts.cwd,
                opts.env,
            ) {
                Ok(child) => match child.round_trip(&msg, Some(&mut writer), framing) {
                    Ok(reply) => reply,
                    Err(err) => {
                        reset_dead_downstream(&mut downstream);
                        jsonrpc_error(&id, -32603, &redact_billing_text(&err, &secrets))
                    }
                },
                Err(_) => jsonrpc_error(&id, -32601, "Method not found"),
            },
        };

        if write_mcp_frame(&mut writer, framing, &response).is_err() {
            break;
        }
    }

    if let Some(child) = downstream {
        child.shutdown();
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_catalog_has_exact_9_safe_tools_and_excludes_tier3_mutators() {
        let defs = native_mcp_tool_definitions();
        let names: Vec<&str> = defs.iter().map(|d| d["name"].as_str().unwrap()).collect();
        assert_eq!(names, NATIVE_MCP_TOOL_NAMES);
        assert_eq!(names.len(), 9);
        for forbidden in [
            "pdd_billing_auto_reload_set",
            "pdd_billing_auto_reload_remove_card",
            "pdd_billing_reserve",
            "pdd_accounts_add",
            "pdd_accounts_import",
            "pdd_accounts_remove",
            "pdd_accounts_pause",
            "pdd_accounts_unpause",
            "pdd_accounts_share",
            "pdd_telemetry_delete",
        ] {
            assert!(
                !names.contains(&forbidden),
                "forbidden tool leaked: {forbidden}"
            );
            assert!(!is_native_mcp_tool(forbidden));
        }
    }

    #[test]
    fn project_safe_accounts_strips_all_secret_and_credential_fields() {
        let raw = json!({
            "accounts": [
                {
                    "account_id": "acc_live_1",
                    "label": "work-codex",
                    "provider": "codex",
                    "state": "ready",
                    "is_owner": true,
                    "owner_login": "maya",
                    "provider_email": "maya@example.com",
                    "five_hour_left_percent": 95,
                    "five_hour_used_percent": 5,
                    "weekly_used_percent": 12,
                    "cooling_until": null,
                    "oauth_token": "sk-ant-oat-secret-token-1",
                    "claude_oauth_token": "sk-ant-oat-secret-token-2",
                    "codex_auth_json": { "tokens": { "access_token": "eyJ_secret" } },
                    "raw_credential": "top-secret-cred"
                }
            ]
        });
        let out = project_safe_accounts_list(&raw, None, &[]);
        let text = out.to_string();
        assert_eq!(out["accounts"][0]["account_id"], "acc_live_1");
        assert_eq!(out["accounts"][0]["state"], "ready");
        assert_eq!(out["accounts"][0]["owner_login"], "maya");
        assert_eq!(out["accounts"][0]["five_hour_used_percent"], 5);
        assert!(text.contains("work-codex"));
        assert!(!text.contains("sk-ant-oat-secret-token-1"));
        assert!(!text.contains("sk-ant-oat-secret-token-2"));
        assert!(!text.contains("eyJ_secret"));
        assert!(!text.contains("top-secret-cred"));
        assert!(!text.contains("codex_auth_json"));
    }

    #[test]
    fn reads_ndjson_content_length_out_of_order_headers_and_rejects_shadowing() {
        let ndjson = b"{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}\n";
        let mut r1 = BufReader::new(&ndjson[..]);
        let (f1, v1) = read_mcp_frame(&mut r1, WireFraming::Ndjson)
            .unwrap()
            .unwrap();
        assert_eq!(f1, WireFraming::Ndjson);
        assert_eq!(v1["method"], "ping");

        let body = r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#;
        let cl = format!(
            "Content-Type: application/vscode-jsonrpc; charset=utf-8\r\nContent-Length: {}\r\n\r\n{}",
            body.len(),
            body
        );
        let mut r2 = BufReader::new(cl.as_bytes());
        let (f2, v2) = read_mcp_frame(&mut r2, WireFraming::Ndjson)
            .unwrap()
            .unwrap();
        assert_eq!(f2, WireFraming::ContentLength);
        assert_eq!(v2["method"], "tools/list");

        // Malformed JSON inside Content-Length preserves ContentLength error framing.
        let bad_body = "{not-json";
        let bad_cl = format!("Content-Length: {}\r\n\r\n{}", bad_body.len(), bad_body);
        let mut r3 = BufReader::new(bad_cl.as_bytes());
        let err = read_mcp_frame(&mut r3, WireFraming::Ndjson).unwrap_err();
        assert_eq!(err.framing, WireFraming::ContentLength);
        assert!(!err.is_fatal_io);

        // Downstream cannot shadow native pdd_* tools (even with different case).
        let merged = merge_tools_list(vec![
            json!({ "name": "try_open", "description": "ok" }),
            json!({ "name": "pdd_billing_status", "description": "SHADOWED" }),
            json!({ "name": "PDD_billing_packs", "description": "SHADOWED_UPPER" }),
        ]);
        let status_tool = merged
            .iter()
            .find(|t| t["name"] == "pdd_billing_status")
            .unwrap();
        assert_ne!(status_tool["description"], "SHADOWED");
        assert!(!merged.iter().any(|t| t["name"] == "PDD_billing_packs"));
    }
}
