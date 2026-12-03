//! SSE event stream parsing (`@promptdriven/runtime-client@1.2.2`) and HTTP `400/413/415/422`
//! refusal detail preservation (`#3744`: offending `field` / `fields` / `section` / `details` /
//! `engine_message`).

use super::HttpReply;
use pdd_infra::redact::{cause_text, redact_secrets};
use serde_json::{Map, Value};
use std::io::BufRead;
use std::time::{Duration, Instant};

#[derive(Debug, Clone)]
pub struct SseEvent {
    pub event: String,
    pub data: String,
}

pub fn is_terminal_job_state(state: &str) -> bool {
    !matches!(state, "queued" | "running" | "waiting" | "sent" | "pending")
}

/// Parse an HTTP Server-Sent Events (`text/event-stream`) stream into events and return
/// the last parsed JSON payload, stopping IMMEDIATELY upon receiving a terminal job state
/// or `done` event (never blocking until socket close!).
pub fn parse_sse_stream<R, F>(reader: R, mut on_event: F) -> Result<Option<Value>, String>
where
    R: BufRead,
    F: FnMut(&SseEvent),
{
    let mut event_name = String::new();
    let mut data_lines: Vec<String> = Vec::new();
    let mut last_json: Option<Value> = None;

    let flush = |ev_name: &mut String,
                 d_lines: &mut Vec<String>,
                 last: &mut Option<Value>,
                 cb: &mut F|
     -> bool {
        if d_lines.is_empty() {
            ev_name.clear();
            return false;
        }
        let data = d_lines.join("\n");
        let name = if ev_name.is_empty() {
            "message".to_string()
        } else {
            std::mem::take(ev_name)
        };
        d_lines.clear();
        let evt = SseEvent {
            event: name.clone(),
            data: data.clone(),
        };
        cb(&evt);
        if let Ok(parsed) = serde_json::from_str::<Value>(&data) {
            let terminal = parsed
                .get("state")
                .and_then(Value::as_str)
                .is_some_and(is_terminal_job_state);
            *last = Some(parsed);
            if terminal || name == "done" {
                return true;
            }
        } else if name == "done" {
            return true;
        }
        false
    };

    for line_res in reader.lines() {
        let line = line_res.map_err(|e| format!("SSE stream read error: {e}"))?;
        let line = line.strip_suffix('\r').unwrap_or(&line);
        if line.is_empty() {
            if flush(
                &mut event_name,
                &mut data_lines,
                &mut last_json,
                &mut on_event,
            ) {
                return Ok(last_json);
            }
            continue;
        }
        if line.starts_with(':') {
            continue;
        }
        if let Some((field, raw_val)) = line.split_once(':') {
            let val = raw_val.strip_prefix(' ').unwrap_or(raw_val);
            match field {
                "event" => event_name = val.to_string(),
                "data" => data_lines.push(val.to_string()),
                _ => {}
            }
        }
    }
    flush(
        &mut event_name,
        &mut data_lines,
        &mut last_json,
        &mut on_event,
    );
    Ok(last_json)
}

/// Parse an SSE stream enforcing a per-line/chunk idle timeout (`SSE_IDLE_TIMEOUT_SECS = 45s`)
/// and stopping IMMEDIATELY upon receiving a terminal job state or `done` event.
pub fn parse_sse_stream_with_idle_timeout<R, F>(
    reader: R,
    idle_timeout: Duration,
    on_event: F,
) -> Result<Option<Value>, String>
where
    R: BufRead + Send + 'static,
    F: FnMut(&SseEvent),
{
    parse_sse_stream_with_deadlines(reader, idle_timeout, None, on_event)
}

/// Parse an SSE stream enforcing BOTH a per-line idle timeout and an optional overall wall-clock
/// deadline, stopping IMMEDIATELY upon receiving a terminal job state or `done` event.
pub fn parse_sse_stream_with_deadlines<R, F>(
    mut reader: R,
    idle_timeout: Duration,
    overall_deadline: Option<Instant>,
    mut on_event: F,
) -> Result<Option<Value>, String>
where
    R: BufRead + Send + 'static,
    F: FnMut(&SseEvent),
{
    let (tx, rx) = std::sync::mpsc::channel::<Result<Option<String>, String>>();
    std::thread::spawn(move || loop {
        let mut buf = String::new();
        match reader.read_line(&mut buf) {
            Ok(0) => {
                let _ = tx.send(Ok(None));
                break;
            }
            Ok(_) => {
                if tx.send(Ok(Some(buf))).is_err() {
                    break;
                }
            }
            Err(e) => {
                let _ = tx.send(Err(format!("SSE stream read error: {e}")));
                break;
            }
        }
    });

    let mut event_name = String::new();
    let mut data_lines: Vec<String> = Vec::new();
    let mut last_json: Option<Value> = None;

    let flush = |ev_name: &mut String,
                 d_lines: &mut Vec<String>,
                 last: &mut Option<Value>,
                 cb: &mut F|
     -> bool {
        if d_lines.is_empty() {
            ev_name.clear();
            return false;
        }
        let data = d_lines.join("\n");
        let name = if ev_name.is_empty() {
            "message".to_string()
        } else {
            std::mem::take(ev_name)
        };
        d_lines.clear();
        let evt = SseEvent {
            event: name.clone(),
            data: data.clone(),
        };
        cb(&evt);
        if let Ok(parsed) = serde_json::from_str::<Value>(&data) {
            let terminal = parsed
                .get("state")
                .and_then(Value::as_str)
                .is_some_and(is_terminal_job_state);
            *last = Some(parsed);
            if terminal || name == "done" {
                return true;
            }
        } else if name == "done" {
            return true;
        }
        false
    };

    loop {
        let wait_limit = if let Some(dl) = overall_deadline {
            let rem = dl.saturating_duration_since(Instant::now());
            if rem.is_zero() {
                return Err("SSE stream overall deadline reached".to_string());
            }
            idle_timeout.min(rem)
        } else {
            idle_timeout
        };
        match rx.recv_timeout(wait_limit) {
            Ok(Ok(None)) => break,
            Ok(Ok(Some(raw_line))) => {
                let line = raw_line
                    .strip_suffix('\n')
                    .unwrap_or(&raw_line)
                    .strip_suffix('\r')
                    .unwrap_or(raw_line.strip_suffix('\n').unwrap_or(&raw_line));
                if line.is_empty() {
                    if flush(
                        &mut event_name,
                        &mut data_lines,
                        &mut last_json,
                        &mut on_event,
                    ) {
                        return Ok(last_json);
                    }
                    continue;
                }
                if line.starts_with(':') {
                    continue;
                }
                if let Some((field, raw_val)) = line.split_once(':') {
                    let val = raw_val.strip_prefix(' ').unwrap_or(raw_val);
                    match field {
                        "event" => event_name = val.to_string(),
                        "data" => data_lines.push(val.to_string()),
                        _ => {}
                    }
                }
            }
            Ok(Err(e)) => return Err(e),
            Err(_) => {
                return Err(format!(
                    "SSE stream idle timeout after {}ms",
                    idle_timeout.as_millis()
                ));
            }
        }
    }
    flush(
        &mut event_name,
        &mut data_lines,
        &mut last_json,
        &mut on_event,
    );
    Ok(last_json)
}

/// Extract a compact comma-separated list of offending validation field names from an HTTP
/// `400/413/415/422` refusal payload (`#3744`).
pub fn extract_validation_field_summary(
    err_obj: Option<&Map<String, Value>>,
    details: Option<&Value>,
) -> String {
    let mut fields: Vec<String> = Vec::new();
    let push_str = |fields: &mut Vec<String>, val: Option<&str>| {
        if let Some(s) = val.map(str::trim).filter(|s| !s.is_empty()) {
            let clean = redact_secrets(s, &[]);
            if !fields.contains(&clean) {
                fields.push(clean);
            }
        }
    };
    let push_item = |fields: &mut Vec<String>, item: &Value| {
        if let Some(s) = item.as_str() {
            push_str(fields, Some(s));
            return;
        }
        let Some(obj) = item.as_object() else {
            return;
        };
        push_str(fields, obj.get("field").and_then(Value::as_str));
        if let Some(path_arr) = obj.get("path").and_then(Value::as_array) {
            let joined: Vec<String> = path_arr
                .iter()
                .filter_map(|p| {
                    p.as_str()
                        .map(String::from)
                        .or_else(|| p.as_i64().map(|n| n.to_string()))
                })
                .filter(|s| !s.is_empty())
                .collect();
            if !joined.is_empty() {
                push_str(fields, Some(&joined.join(".")));
            }
        } else {
            push_str(fields, obj.get("path").and_then(Value::as_str));
        }
        push_str(fields, obj.get("name").and_then(Value::as_str));
        push_str(fields, obj.get("parameter").and_then(Value::as_str));
        push_str(fields, obj.get("param").and_then(Value::as_str));
        if let Some(loc_arr) = obj.get("loc").and_then(Value::as_array) {
            let joined: Vec<String> = loc_arr
                .iter()
                .filter_map(|p| {
                    p.as_str()
                        .map(String::from)
                        .or_else(|| p.as_i64().map(|n| n.to_string()))
                })
                .filter(|s| !s.is_empty())
                .collect();
            if !joined.is_empty() {
                push_str(fields, Some(&joined.join(".")));
            }
        } else {
            push_str(fields, obj.get("loc").and_then(Value::as_str));
        }
    };

    if let Some(eo) = err_obj {
        push_str(&mut fields, eo.get("field").and_then(Value::as_str));
        if let Some(arr) = eo.get("fields").and_then(Value::as_array) {
            for item in arr {
                push_item(&mut fields, item);
            }
        } else if let Some(map) = eo.get("fields").and_then(Value::as_object) {
            for k in map.keys() {
                push_str(&mut fields, Some(k));
            }
        }
    }

    if let Some(det) = details {
        if let Some(obj) = det.as_object() {
            push_str(&mut fields, obj.get("field").and_then(Value::as_str));
            push_str(&mut fields, obj.get("path").and_then(Value::as_str));
            push_str(&mut fields, obj.get("parameter").and_then(Value::as_str));
            push_str(&mut fields, obj.get("param").and_then(Value::as_str));
            if let Some(arr) = obj.get("fields").and_then(Value::as_array) {
                for item in arr {
                    push_item(&mut fields, item);
                }
            } else if let Some(map) = obj.get("fields").and_then(Value::as_object) {
                for k in map.keys() {
                    push_str(&mut fields, Some(k));
                }
            }
            if let Some(arr) = obj.get("unexpected_fields").and_then(Value::as_array) {
                for item in arr {
                    push_item(&mut fields, item);
                }
            }
            if let Some(arr) = obj.get("errors").and_then(Value::as_array) {
                for item in arr {
                    push_item(&mut fields, item);
                }
            }
            if let Some(arr) = obj.get("issues").and_then(Value::as_array) {
                for item in arr {
                    push_item(&mut fields, item);
                }
            }
        } else if let Some(arr) = det.as_array() {
            for item in arr {
                push_item(&mut fields, item);
            }
        }
    }

    if fields.is_empty() {
        return String::new();
    }
    let joined = fields.join(", ");
    if joined.len() > 240 {
        format!("{}...", &joined[..237])
    } else {
        joined
    }
}

/// Convert an HTTP `400/413/415/422` refusal response into a normalized refused job document,
/// preserving nested `error.details`, `field`, `fields`, `section`, and `engine_message` (`#3744`).
pub fn refusal_job_from_http_reply(request_id: &str, command: &str, reply: &HttpReply) -> Value {
    let err_obj = reply.json().and_then(|v| {
        v.get("error")
            .and_then(Value::as_object)
            .or_else(|| v.as_object())
    });
    let code = err_obj
        .and_then(|o| o.get("code"))
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or("request-refused")
        .to_string();
    let message = err_obj
        .and_then(|o| o.get("message").or_else(|| o.get("reason")))
        .and_then(Value::as_str)
        .map(|s| redact_secrets(s, &[]))
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| {
            let body_snippet = redact_secrets(reply.body_text().trim(), &[]);
            if body_snippet.is_empty() {
                format!("Interpreter refused {command} (HTTP {}).", reply.status())
            } else {
                format!(
                    "Interpreter refused {command} (HTTP {}): {}",
                    reply.status(),
                    cause_text(&body_snippet, &[])
                )
            }
        });

    let nested_details: Option<Value> = err_obj
        .and_then(|o| o.get("details"))
        .filter(|v| !v.is_null())
        .cloned()
        .or_else(|| {
            err_obj
                .and_then(|o| o.get("fields"))
                .filter(|v| !v.is_null())
                .map(|f| serde_json::json!({ "fields": f }))
        })
        .or_else(|| {
            reply
                .json()
                .and_then(|v| v.get("details"))
                .filter(|v| !v.is_null())
                .cloned()
        });

    let mut refusal = Map::new();
    refusal.insert("code".to_string(), Value::String(code.clone()));
    refusal.insert("message".to_string(), Value::String(message.clone()));
    if let Some(obj) = err_obj {
        for field in [
            "section",
            "reason",
            "fix",
            "hint",
            "cause",
            "path",
            "file",
            "at",
            "field",
            "engine_message",
        ] {
            if let Some(val) = obj
                .get(field)
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                refusal.insert(field.to_string(), Value::String(redact_secrets(val, &[])));
            }
        }
        if let Some(fields_val) = obj.get("fields").filter(|v| !v.is_null()) {
            refusal.insert("fields".to_string(), fields_val.clone());
        }
    }

    if let Some(ref det) = nested_details {
        refusal.insert("details".to_string(), det.clone());
        if !refusal.contains_key("fields") {
            if let Some(f) = det.get("fields").filter(|v| !v.is_null()) {
                refusal.insert("fields".to_string(), f.clone());
            }
        }
        if !refusal.contains_key("engine_message") {
            let engine_msg = match det {
                Value::String(s) => redact_secrets(s.trim(), &[]),
                other => other
                    .get("engine_message")
                    .and_then(Value::as_str)
                    .map(|s| redact_secrets(s.trim(), &[]))
                    .filter(|s| !s.is_empty())
                    .unwrap_or_else(|| {
                        serde_json::to_string(other)
                            .map(|s| redact_secrets(&s, &[]))
                            .unwrap_or_default()
                    }),
            };
            if !engine_msg.is_empty() {
                refusal.insert("engine_message".to_string(), Value::String(engine_msg));
            }
        }
    }

    let field_summary = extract_validation_field_summary(err_obj, nested_details.as_ref());
    if !refusal.contains_key("section") && !field_summary.is_empty() {
        refusal.insert("section".to_string(), Value::String(field_summary.clone()));
    }
    if !refusal.contains_key("field") {
        let sec = refusal
            .get("section")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty());
        let has_engine = refusal
            .get("engine_message")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.trim().is_empty());
        if let Some(s) = sec {
            if code == "invalid-request" || has_engine {
                refusal.insert("field".to_string(), Value::String(s.to_string()));
            }
        } else if !field_summary.is_empty() {
            refusal.insert("field".to_string(), Value::String(field_summary));
        }
    }

    serde_json::json!({
        "id": request_id,
        "requestId": request_id,
        "command": command,
        "state": "refused",
        "reason_code": code,
        "reason": message,
        "result": {
            "refusals": [Value::Object(refusal)],
        }
    })
}
