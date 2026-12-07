//! Try doors: `--cli`/`--shell` shim & `.door.json` (0o600), `--serve [PORT]` localhost HTTP proxy,
//! direct door calls, usage header computation, and Short-JSON-aware case saving.

use crate::client::state::save_door_record;
use crate::client::{RuntimeClient, RuntimeHttpError, WaitRunOptions};
use crate::direct::serve_config::{
    matches_serve_token, parse_serve_options, validate_host_and_origin, ServeOptions,
    EXPOSED_USAGE_HEADERS,
};
use pdd_core::discovery::discover_project;
use pdd_infra::fs_safe::{read_regular_bytes, write_atomic, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use percent_encoding::percent_decode_str;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::{self, OpenOptions};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use url::Url;
use uuid::Uuid;

pub const SCREEN_PREFIX: &str = "/__pdd/screen/";
pub const HEADER_X_CONTENT_TYPE_OPTIONS: &str = "X-Content-Type-Options";
pub const SCREEN_CSP: &str = "default-src 'none'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src data:; connect-src 'self'; frame-src 'self'; base-uri 'self'; form-action 'none'; frame-ancestors 'none'; object-src 'none'";
const MAX_SERVE_BODY_BYTES: usize = 4 * 1024 * 1024;
const HOP_BY_HOP_HEADERS: &[&str] = &[
    "connection",
    "keep-alive",
    "proxy-authenticate",
    "proxy-authorization",
    "te",
    "trailer",
    "transfer-encoding",
    "upgrade",
    "content-length",
];
const RESERVED_USAGE_HEADERS: &[&str] = &[
    "x-pdd-ai-calls",
    "x-pdd-try-used",
    "x-pdd-try-remaining",
    "x-pdd-try-cap",
    "x-pdd-input-tokens",
    "x-pdd-cached-input-tokens",
    "x-pdd-usage-source",
];

#[derive(Debug, Clone)]
struct HttpRouteEntry {
    method: String,
    path: String,
    entry_path: String,
    operation: String,
    input_schema: Value,
}

fn screen_resource_for_request(
    pathname: &str,
    query: Option<&str>,
    method: &str,
) -> Option<String> {
    let has_query = query.is_some_and(|q| !q.is_empty());
    if pathname == "/" && matches!(method, "GET" | "HEAD") && !has_query {
        return Some("index.html".to_string());
    }
    let rest = pathname.strip_prefix(SCREEN_PREFIX)?;
    if matches!(method, "GET" | "HEAD") {
        let is_asset = rest
            .strip_prefix("app-asset/")
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
        if !has_query
            && (matches!(
                rest,
                "index.html" | "door-screen.js" | "door-screen.css" | "try-frame.js" | "api/state"
            ) || is_asset)
        {
            return Some(rest.to_string());
        }
        if rest == "api/action" {
            if let Some(q) = query {
                let pairs: Vec<(String, String)> = url::form_urlencoded::parse(q.as_bytes())
                    .into_owned()
                    .collect();
                if pairs.len() == 1
                    && pairs[0].0 == "id"
                    && !pairs[0].1.is_empty()
                    && pairs[0].1.len() <= 128
                    && pairs[0]
                        .1
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
                {
                    return Some(format!("{rest}?{q}"));
                }
            }
        }
    }
    if method == "POST" && !has_query && matches!(rest, "api/app/open" | "api/act") {
        return Some(rest.to_string());
    }
    None
}

fn default_screen_content_type(resource: &str) -> &'static str {
    if resource == "index.html" {
        "text/html; charset=utf-8"
    } else if resource.ends_with(".js") {
        "text/javascript; charset=utf-8"
    } else if resource.ends_with(".css") {
        "text/css; charset=utf-8"
    } else {
        "application/json; charset=utf-8"
    }
}

fn match_path_params(
    route_path: &str,
    pathname: &str,
) -> Result<Option<Map<String, Value>>, (u16, String)> {
    let wanted: Vec<&str> = route_path.split('/').collect();
    let got: Vec<&str> = pathname.split('/').collect();
    if wanted.len() != got.len() {
        return Ok(None);
    }
    let mut params = Map::new();
    for (w, g) in wanted.iter().zip(got.iter()) {
        if let Some(name) = w.strip_prefix(':') {
            let decoded = percent_decode_str(g).decode_utf8().map_err(|_| {
                (
                    400,
                    "A path parameter has invalid UTF-8 or escaping.".to_string(),
                )
            })?;
            params.insert(name.to_string(), Value::String(decoded.into_owned()));
        } else if w != g {
            return Ok(None);
        }
    }
    Ok(Some(params))
}

fn parse_schema_primitive(values: &[String], schema: &Value) -> Result<Value, (u16, String)> {
    let ty = schema.get("type").and_then(Value::as_str);
    if ty == Some("array") {
        let item_schema = schema.get("items").unwrap_or(&Value::Null);
        let mut out = Vec::with_capacity(values.len());
        for v in values {
            out.push(parse_schema_primitive(
                std::slice::from_ref(v),
                item_schema,
            )?);
        }
        return Ok(Value::Array(out));
    }
    if values.len() != 1 {
        return Err((
            400,
            "A query field was repeated; declare an array to accept repeated values.".to_string(),
        ));
    }
    let v = &values[0];
    match ty {
        Some("string") | None => Ok(Value::String(v.clone())),
        Some("boolean") => match v.as_str() {
            "true" => Ok(Value::Bool(true)),
            "false" => Ok(Value::Bool(false)),
            _ => Err((
                400,
                "A query or path value does not match the prompt's input type.".to_string(),
            )),
        },
        Some("integer") => v
            .parse::<i64>()
            .map(|n| Value::Number(n.into()))
            .map_err(|_| {
                (
                    400,
                    "A query or path value does not match the prompt's input type.".to_string(),
                )
            }),
        Some("number") => {
            if let Ok(n) = v.parse::<i64>() {
                Ok(Value::Number(n.into()))
            } else if let Ok(f) = v.parse::<f64>() {
                if f.is_finite() {
                    serde_json::Number::from_f64(f)
                        .map(Value::Number)
                        .ok_or_else(|| {
                            (
                                400,
                                "A query or path value does not match the prompt's input type."
                                    .to_string(),
                            )
                        })
                } else {
                    Err((
                        400,
                        "A query or path value does not match the prompt's input type.".to_string(),
                    ))
                }
            } else {
                Err((
                    400,
                    "A query or path value does not match the prompt's input type.".to_string(),
                ))
            }
        }
        _ => Err((
            400,
            "A query or path value does not match the prompt's input type.".to_string(),
        )),
    }
}

fn build_http_route_input(
    entry: &HttpRouteEntry,
    req_headers: &HashMap<String, String>,
    pathname: &str,
    query: Option<&str>,
    raw_params: &Map<String, Value>,
    body_text: &str,
) -> Result<Value, (u16, String)> {
    let props = entry
        .input_schema
        .get("properties")
        .and_then(Value::as_object);
    let Some(props) = props else {
        // Fallback for routes without structured input_schema.properties.
        let mut fallback = Map::new();
        fallback.insert("method".to_string(), Value::String(entry.method.clone()));
        fallback.insert("path".to_string(), Value::String(pathname.to_string()));
        if !raw_params.is_empty() {
            fallback.insert("params".to_string(), Value::Object(raw_params.clone()));
        }
        if !body_text.is_empty() {
            let body_val = serde_json::from_str::<Value>(body_text)
                .unwrap_or_else(|_| Value::String(body_text.to_string()));
            fallback.insert("body".to_string(), body_val);
        }
        return Ok(Value::Object(fallback));
    };

    let query_schema = props
        .get("query")
        .and_then(|q| q.get("properties"))
        .and_then(Value::as_object);
    let params_schema = props
        .get("params")
        .and_then(|p| p.get("properties"))
        .and_then(Value::as_object);

    let mut grouped_query: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if let Some(q) = query.filter(|s| !s.is_empty()) {
        for (k, v) in url::form_urlencoded::parse(q.as_bytes()).into_owned() {
            grouped_query.entry(k).or_default().push(v);
        }
    }
    let mut query_vals = Map::new();
    for (k, vals) in &grouped_query {
        let schema = if props.contains_key("query") {
            query_schema.and_then(|qs| qs.get(k))
        } else {
            props.get(k)
        };
        if schema.is_none()
            || (!props.contains_key("query")
                && matches!(
                    k.as_str(),
                    "method" | "path" | "headers" | "body" | "params"
                ))
        {
            return Err((400, format!("The route does not declare query field {k}.")));
        }
        query_vals.insert(k.clone(), parse_schema_primitive(vals, schema.unwrap())?);
    }

    let mut param_vals = Map::new();
    for (k, v) in raw_params {
        let raw_s = v.as_str().unwrap_or("").to_string();
        let schema = if props.contains_key("params") {
            params_schema.and_then(|ps| ps.get(k))
        } else {
            props.get(k)
        };
        let Some(schema) = schema else {
            return Err((
                400,
                "The prompt does not declare this route parameter.".to_string(),
            ));
        };
        param_vals.insert(
            k.clone(),
            parse_schema_primitive(std::slice::from_ref(&raw_s), schema)?,
        );
    }

    let mut body_val: Option<Value> = None;
    let mut body_props = Map::new();
    if !body_text.is_empty() {
        let body_is_str = props
            .get("body")
            .and_then(|b| b.get("type"))
            .and_then(Value::as_str)
            == Some("string");
        if body_is_str {
            body_val = Some(Value::String(body_text.to_string()));
        } else {
            let parsed: Value = serde_json::from_str(body_text)
                .map_err(|_| (400, "The request body is not valid JSON.".to_string()))?;
            if let Some(obj) = parsed.as_object() {
                body_props = obj.clone();
            }
            body_val = Some(parsed);
        }
    }

    let mut input = Map::new();
    for (key, schema) in props {
        match key.as_str() {
            "method" => {
                input.insert(key.clone(), Value::String(entry.method.clone()));
            }
            "path" => {
                input.insert(key.clone(), Value::String(pathname.to_string()));
            }
            "query" => {
                input.insert(key.clone(), Value::Object(query_vals.clone()));
            }
            "params" => {
                input.insert(key.clone(), Value::Object(param_vals.clone()));
            }
            "headers" => {
                let mut hdrs = Map::new();
                if let Some(hprops) = schema.get("properties").and_then(Value::as_object) {
                    for (hname, hschema) in hprops {
                        if let Some(hval) = req_headers.get(&hname.to_ascii_lowercase()) {
                            hdrs.insert(
                                hname.clone(),
                                parse_schema_primitive(std::slice::from_ref(hval), hschema)?,
                            );
                        }
                    }
                }
                input.insert(key.clone(), Value::Object(hdrs));
            }
            "body" => {
                if let Some(ref b) = body_val {
                    input.insert(key.clone(), b.clone());
                }
            }
            _ => {
                if let Some(v) = param_vals.get(key) {
                    input.insert(key.clone(), v.clone());
                } else if let Some(v) = query_vals.get(key) {
                    input.insert(key.clone(), v.clone());
                } else if let Some(v) = body_props.get(key) {
                    input.insert(key.clone(), v.clone());
                }
            }
        }
    }
    Ok(Value::Object(input))
}

type HttpRouteResponse = Result<(u16, Vec<(String, String)>, String), (u16, String)>;

fn unwrap_http_route_response(prog_res: &Value) -> HttpRouteResponse {
    let Some(obj) = prog_res.as_object() else {
        let body = serde_json::to_string(prog_res).unwrap_or_else(|_| "null".to_string());
        return Ok((
            200,
            vec![(
                "Content-Type".to_string(),
                "application/json; charset=utf-8".to_string(),
            )],
            body,
        ));
    };
    let Some(status_u64) = obj.get("status").and_then(Value::as_u64) else {
        // Non-envelope raw JSON fallback (e.g. legacy mock servers returning { ok: true, ... }).
        let body = serde_json::to_string(prog_res).unwrap_or_else(|_| "{}".to_string());
        return Ok((
            200,
            vec![(
                "Content-Type".to_string(),
                "application/json; charset=utf-8".to_string(),
            )],
            body,
        ));
    };
    if !(200..=599).contains(&status_u64) {
        return Err((
            502,
            "The prompt must return an HTTP status from 200 to 599.".to_string(),
        ));
    }
    let status = status_u64 as u16;
    let mut headers: Vec<(String, String)> = Vec::new();
    let mut has_content_type = false;
    if let Some(hdr_val) = obj.get("headers") {
        let Some(hdr_obj) = hdr_val.as_object() else {
            return Err((
                502,
                "The prompt must return an object of HTTP headers.".to_string(),
            ));
        };
        let nominated: HashSet<String> = hdr_obj
            .get("connection")
            .or_else(|| hdr_obj.get("Connection"))
            .and_then(Value::as_str)
            .unwrap_or("")
            .split(',')
            .map(|s| s.trim().to_ascii_lowercase())
            .filter(|s| !s.is_empty())
            .collect();
        for (name, val) in hdr_obj {
            let lower = name.to_ascii_lowercase();
            if HOP_BY_HOP_HEADERS.contains(&lower.as_str())
                || RESERVED_USAGE_HEADERS.contains(&lower.as_str())
                || nominated.contains(&lower)
            {
                continue;
            }
            if name.contains('\r') || name.contains('\n') || name.contains(':') || name.is_empty() {
                return Err((
                    502,
                    "The prompt returned an invalid HTTP header.".to_string(),
                ));
            }
            let values: Vec<&str> = match val {
                Value::String(s) => vec![s.as_str()],
                Value::Array(arr) => {
                    let mut list = Vec::with_capacity(arr.len());
                    for item in arr {
                        let Some(s) = item.as_str() else {
                            return Err((
                                502,
                                "The prompt returned an invalid HTTP header value.".to_string(),
                            ));
                        };
                        list.push(s);
                    }
                    list
                }
                _ => {
                    return Err((
                        502,
                        "The prompt returned an invalid HTTP header value.".to_string(),
                    ));
                }
            };
            if lower == "content-type" {
                has_content_type = true;
            }
            for item in values {
                if item.contains('\r') || item.contains('\n') {
                    return Err((
                        502,
                        "The prompt returned an invalid HTTP header.".to_string(),
                    ));
                }
                headers.push((lower.clone(), item.to_string()));
            }
        }
    }

    let body_value = if let Some(b) = obj.get("body") {
        b.clone()
    } else {
        let mut rest = Map::new();
        for (k, v) in obj {
            if k != "status" && k != "headers" {
                rest.insert(k.clone(), v.clone());
            }
        }
        Value::Object(rest)
    };
    let (body_str, default_ct) = match body_value {
        Value::String(s) => (s, "text/plain; charset=utf-8"),
        other => (
            serde_json::to_string(&other).unwrap_or_else(|_| "null".to_string()),
            "application/json; charset=utf-8",
        ),
    };
    if !has_content_type {
        headers.push(("content-type".to_string(), default_ct.to_string()));
    }
    Ok((status, headers, body_str))
}

fn http_status_reason(status: u16) -> &'static str {
    match status {
        200 => "OK",
        201 => "Created",
        202 => "Accepted",
        204 => "No Content",
        301 => "Moved Permanently",
        302 => "Found",
        304 => "Not Modified",
        400 => "Bad Request",
        401 => "Unauthorized",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        409 => "Conflict",
        413 => "Payload Too Large",
        415 => "Unsupported Media Type",
        422 => "Unprocessable Entity",
        429 => "Too Many Requests",
        500 => "Internal Server Error",
        502 => "Bad Gateway",
        503 => "Service Unavailable",
        _ => "OK",
    }
}

#[derive(Debug, Clone)]
pub struct TryUsageInfo {
    pub ai_calls: u64,
    pub used: u64,
    pub remaining: Option<u64>,
    pub cap: Option<u64>,
    pub input_tokens: Option<u64>,
    pub cached_input_tokens: Option<u64>,
    pub source: String,
}

pub fn try_usage_from_reply(doc: &Value) -> TryUsageInfo {
    let usage = doc.get("usage").and_then(Value::as_object);
    let session = doc
        .get("result")
        .and_then(|r| r.get("session"))
        .or_else(|| doc.get("session"))
        .and_then(Value::as_object);

    let ai_calls = usage
        .and_then(|u| u.get("calls").or_else(|| u.get("ai_calls")))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let cap = session
        .and_then(|s| s.get("max_calls"))
        .and_then(Value::as_u64);
    let remaining = session
        .and_then(|s| s.get("remaining_calls"))
        .and_then(Value::as_u64);
    let used = session
        .and_then(|s| s.get("used_calls"))
        .and_then(Value::as_u64)
        .or_else(|| cap.zip(remaining).map(|(c, r)| c.saturating_sub(r)))
        .unwrap_or(ai_calls);
    let input_tokens = usage
        .and_then(|u| u.get("input_tokens"))
        .and_then(Value::as_u64);
    let cached_input_tokens = usage
        .and_then(|u| u.get("cached_input_tokens"))
        .and_then(Value::as_u64);
    let source = usage
        .and_then(|u| u.get("source"))
        .and_then(Value::as_str)
        .unwrap_or("runtime")
        .to_string();

    TryUsageInfo {
        ai_calls,
        used,
        remaining,
        cap,
        input_tokens,
        cached_input_tokens,
        source,
    }
}

pub fn try_usage_headers(info: &TryUsageInfo) -> Vec<(&'static str, String)> {
    let mut headers = vec![
        ("x-pdd-ai-calls", info.ai_calls.to_string()),
        ("x-pdd-try-used", info.used.to_string()),
        ("x-pdd-usage-source", info.source.clone()),
    ];
    if let Some(rem) = info.remaining {
        headers.push(("x-pdd-try-remaining", rem.to_string()));
    }
    if let Some(cap) = info.cap {
        headers.push(("x-pdd-try-cap", cap.to_string()));
    }
    if let Some(inp) = info.input_tokens {
        headers.push(("x-pdd-input-tokens", inp.to_string()));
    }
    if let Some(cached) = info.cached_input_tokens {
        headers.push(("x-pdd-cached-input-tokens", cached.to_string()));
    }
    headers
}

pub fn run_door_call(
    client: &RuntimeClient,
    session_id: &str,
    operation: &str,
    entry_path: Option<&str>,
    input: &Value,
    fresh: bool,
) -> Result<Value, RuntimeHttpError> {
    let req_id = Uuid::new_v4().to_string();
    let mut payload = Map::new();
    payload.insert("requestId".to_string(), Value::String(req_id.clone()));
    if let Some(ep) = entry_path {
        payload.insert("prompt".to_string(), Value::String(ep.to_string()));
    }
    payload.insert(
        "operation".to_string(),
        Value::String(operation.to_string()),
    );
    payload.insert("input".to_string(), input.clone());
    if fresh {
        payload.insert("fresh".to_string(), Value::Bool(true));
    }
    let path = format!("/v1/try/{session_id}/call");
    let reply = client.post_json_with_prefer(&path, Some(15), &Value::Object(payload))?;
    reply.json().cloned().ok_or_else(|| {
        RuntimeHttpError::new(
            3,
            "invalid-reply",
            format!("Try call returned HTTP {} without JSON.", reply.status()),
        )
    })
}

fn check_not_symlink(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(m) if m.file_type().is_symlink() => {
            Err(format!("Refusing symbolic link at {}.", path.display()))
        }
        Ok(_) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e.to_string()),
    }
}

pub struct CliDoorSpec<'a> {
    pub real_root: &'a Path,
    pub state_dir: &'a Path,
    pub session_id: &'a str,
    pub command_name: &'a str,
    pub entry_path: &'a str,
    pub operation: &'a str,
    pub origin: &'a str,
    pub fresh: bool,
}

/// Set up `.pdd/try/bin/<command>` shim & `<state_dir>/tries/<session_id>.door.json` (mode 0o600).
/// Returns exit code (0 on success, 125 on symlink refusal).
pub fn open_cli_door(spec: &CliDoorSpec<'_>) -> Result<(PathBuf, PathBuf), (i32, String)> {
    let real_root = spec.real_root;
    let state_dir = spec.state_dir;
    let session_id = spec.session_id;
    let command_name = spec.command_name;
    let entry_path = spec.entry_path;
    let operation = spec.operation;
    let origin = spec.origin;
    let fresh = spec.fresh;
    let pdd_dir = real_root.join(".pdd");
    let try_dir = pdd_dir.join("try");
    let bin_dir = try_dir.join("bin");
    for p in [&pdd_dir, &try_dir, &bin_dir] {
        check_not_symlink(p).map_err(|m| (125, m))?;
    }
    fs::create_dir_all(&bin_dir).map_err(|e| (125, format!("mkdir .pdd/try/bin: {e}")))?;

    let gi = pdd_dir.join(".gitignore");
    check_not_symlink(&gi).map_err(|m| (125, m))?;
    if !gi.exists() {
        if let Ok(mut f) = OpenOptions::new().write(true).create_new(true).open(&gi) {
            let _ = f.write_all(b"*\n");
        }
    }

    let mut desc = Map::new();
    desc.insert("version".to_string(), Value::Number(1.into()));
    desc.insert(
        "session_id".to_string(),
        Value::String(session_id.to_string()),
    );
    desc.insert("origin".to_string(), Value::String(origin.to_string()));
    desc.insert(
        "entry_path".to_string(),
        Value::String(entry_path.to_string()),
    );
    desc.insert(
        "operation".to_string(),
        Value::String(operation.to_string()),
    );
    desc.insert(
        "root".to_string(),
        Value::String(real_root.to_string_lossy().into_owned()),
    );
    if fresh {
        desc.insert("fresh".to_string(), Value::Bool(true));
    }

    let door_path = save_door_record(state_dir, session_id, &desc)
        .map_err(|m| (125, format!("Failed to save door descriptor: {m}")))?;

    let safe_cmd: String = command_name
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'))
        .collect();
    let bin_name = if safe_cmd.is_empty() {
        "app".to_string()
    } else {
        safe_cmd
    };
    let shim_path = bin_dir.join(&bin_name);
    check_not_symlink(&shim_path).map_err(|m| (125, m))?;

    let exe = std::env::current_exe()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|_| "pdd".to_string());
    let script = format!(
        "#!/bin/sh\nexec '{}' '{}' \"$@\"\n",
        exe.replace('\'', "'\\''"),
        entry_path.replace('\'', "'\\''")
    );
    write_atomic(&shim_path, script.as_bytes()).map_err(|m| (125, m))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&shim_path, fs::Permissions::from_mode(0o755));
    }
    Ok((shim_path, door_path))
}

/// Start a pure-Rust localhost HTTP proxy forwarding requests to the active Try session.
pub fn open_serve_door(
    client: &RuntimeClient,
    session_id: &str,
    port: u16,
    fresh: bool,
    max_requests: Option<usize>,
) -> i32 {
    open_serve_door_with_options(
        client,
        session_id,
        port,
        fresh,
        &ServeOptions::default(),
        max_requests,
    )
}

/// Start a pure-Rust localhost HTTP proxy with `0.1.54` `--allow-origins`, `--trust-proxy`,
/// `--serve-token`, and `--serve-header` controls (`#3730`).
pub fn open_serve_door_with_options(
    client: &RuntimeClient,
    session_id: &str,
    port: u16,
    fresh: bool,
    serve_opts: &ServeOptions,
    max_requests: Option<usize>,
) -> i32 {
    let serve_config = match parse_serve_options(serve_opts) {
        Ok(c) => c,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };

    // Query `GET /v1/try/{id}/model` to discover admitted Screen & HTTP routes (`try-http.mjs:306-324`).
    let model_reply = match client.get_json(&format!("/v1/try/{session_id}/model"), None) {
        Ok(r) => r,
        Err(e) => {
            write_stderr_safe(&format!(
                "The interpreter could not read this Try's routes: {}\n",
                e.message()
            ));
            return 2;
        }
    };
    let Some(model_doc) = (model_reply.status() == 200)
        .then(|| model_reply.json())
        .flatten()
    else {
        let msg = model_reply
            .json()
            .and_then(|v| v.get("error").and_then(|e| e.get("message")))
            .and_then(Value::as_str)
            .unwrap_or("The interpreter could not read this Try's routes.");
        write_stderr_safe(&format!("{msg}\n"));
        return 2;
    };
    let Some(entries_arr) = model_doc.get("entries").and_then(Value::as_array) else {
        write_stderr_safe("The interpreter returned a Try model without an entries list.\n");
        return 2;
    };
    let mut routes: Vec<HttpRouteEntry> = Vec::new();
    for entry in entries_arr {
        let Some(http_obj) = entry.get("http").and_then(Value::as_object) else {
            continue;
        };
        let Some(method) = http_obj.get("method").and_then(Value::as_str) else {
            continue;
        };
        let Some(path) = http_obj.get("path").and_then(Value::as_str) else {
            continue;
        };
        routes.push(HttpRouteEntry {
            method: method.to_string(),
            path: path.to_string(),
            entry_path: entry
                .get("entry_path")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
            operation: entry
                .get("operation")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
            input_schema: entry
                .get("input_schema")
                .cloned()
                .unwrap_or_else(|| serde_json::json!({})),
        });
    }
    let has_screen = model_doc.get("app_map").and_then(Value::as_bool) == Some(true);
    if has_screen
        && routes.iter().any(|r| {
            (matches!(r.method.as_str(), "GET" | "HEAD") && r.path == "/")
                || r.path.starts_with(SCREEN_PREFIX)
        })
    {
        write_stderr_safe(
            "This app map reserves GET/HEAD / and /__pdd/screen/; its HTTP routes conflict with the Screen.\n",
        );
        return 2;
    }
    if !has_screen && routes.is_empty() {
        write_stderr_safe("This Story has neither a Screen app map nor named HTTP routes.\n");
        return 2;
    }

    let bind_addr = format!("127.0.0.1:{port}");
    let listener = match TcpListener::bind(&bind_addr) {
        Ok(l) => l,
        Err(e) => {
            write_stderr_safe(&format!("Could not listen on {bind_addr}: {e}\n"));
            return 125;
        }
    };
    let bound_port = listener.local_addr().map(|a| a.port()).unwrap_or(port);
    let local_addr = listener
        .local_addr()
        .map(|a| a.to_string())
        .unwrap_or(bind_addr);
    let _ = write_stdout_epipe_safe(&format!(
        "Serving Try session {session_id} on http://{local_addr}\n"
    ));
    if serve_config.trust_proxy {
        let _ = write_stdout_epipe_safe(
            "Proxy: trusting forwarded Host / X-Forwarded-Host (still bound to 127.0.0.1).\n",
        );
    }
    if !serve_config.allow_origins.is_empty() {
        let origins: Vec<&str> = serve_config
            .allow_origins
            .iter()
            .map(String::as_str)
            .collect();
        let _ = write_stdout_epipe_safe(&format!("Allowed origins: {}\n", origins.join(", ")));
    }
    if serve_config.serve_token.is_some() {
        let auth_desc = serve_config
            .serve_header_display
            .as_deref()
            .map(|h| format!("header {h}"))
            .unwrap_or_else(|| "Authorization: Bearer <token> or X-PDD-Serve-Token".to_string());
        let _ = write_stdout_epipe_safe(&format!("Auth gate: enabled ({auth_desc}).\n"));
    }

    let write_error_reply = |stream: &mut std::net::TcpStream,
                             status: u16,
                             reason: &str,
                             message: &str,
                             cors_origin: Option<&str>| {
        let body = format!("pdd: {message}\n");
        let mut resp = format!(
            "HTTP/1.1 {status} {reason}\r\nContent-Type: text/plain; charset=utf-8\r\nCache-Control: no-store\r\nContent-Length: {}\r\nConnection: close\r\n",
            body.len()
        );
        if status == 401
            && serve_config.serve_token.is_some()
            && serve_config.serve_header.is_none()
        {
            resp.push_str("WWW-Authenticate: Bearer realm=\"pdd-serve\"\r\n");
        }
        if let Some(co) = cors_origin {
            resp.push_str(&format!("Access-Control-Allow-Origin: {co}\r\n"));
            resp.push_str(&format!(
                "Access-Control-Expose-Headers: {EXPOSED_USAGE_HEADERS}\r\n"
            ));
            resp.push_str("Vary: Origin\r\n");
        }
        resp.push_str("x-pdd-usage-source: last-known\r\n\r\n");
        resp.push_str(&body);
        let _ = stream.write_all(resp.as_bytes());
        let _ = stream.flush();
    };

    let mut handled = 0usize;
    for stream_res in listener.incoming() {
        let Ok(mut stream) = stream_res else {
            continue;
        };
        let mut reader = BufReader::new(&stream);
        let mut req_line = String::new();
        if reader.read_line(&mut req_line).is_err() || req_line.trim().is_empty() {
            continue;
        }
        let parts: Vec<&str> = req_line.split_whitespace().collect();
        let method = parts.first().copied().unwrap_or("GET").to_string();
        let raw_path = parts.get(1).copied().unwrap_or("/").to_string();

        let mut req_headers: HashMap<String, String> = HashMap::new();
        let mut content_len: usize = 0;
        let mut invalid_content_len = false;
        let mut header_line = String::new();
        while reader.read_line(&mut header_line).unwrap_or(0) > 0 {
            let trimmed = header_line.trim();
            if trimmed.is_empty() {
                break;
            }
            if let Some((k, v)) = trimmed.split_once(':') {
                let lower = k.trim().to_ascii_lowercase();
                let val = v.trim().to_string();
                if lower == "content-length" {
                    match val.parse::<usize>() {
                        Ok(n) => content_len = n,
                        Err(_) => invalid_content_len = true,
                    }
                }
                req_headers.insert(lower, val);
            }
            header_line.clear();
        }
        if invalid_content_len {
            drop(reader);
            write_error_reply(
                &mut stream,
                400,
                "Bad Request",
                "Invalid Content-Length header.",
                None,
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        }
        if content_len > MAX_SERVE_BODY_BYTES {
            drop(reader);
            write_error_reply(
                &mut stream,
                413,
                "Payload Too Large",
                "The request body exceeds 4 MiB.",
                None,
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        }
        let mut body_buf = vec![0u8; content_len];
        if content_len > 0 && reader.read_exact(&mut body_buf).is_err() {
            drop(reader);
            write_error_reply(
                &mut stream,
                400,
                "Bad Request",
                "Incomplete request body before EOF.",
                None,
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        }
        drop(reader);

        if !raw_path.starts_with('/') || raw_path.starts_with("//") || raw_path.contains('\\') {
            write_error_reply(
                &mut stream,
                400,
                "Bad Request",
                "Use a local absolute request path.",
                None,
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        }
        let Ok(parsed_url) = Url::parse(&format!("http://127.0.0.1:{bound_port}{raw_path}")) else {
            write_error_reply(
                &mut stream,
                400,
                "Bad Request",
                "Invalid request URL.",
                None,
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        };
        let pathname = parsed_url.path().to_string();
        let query = parsed_url.query().map(String::from);

        let is_screen_path = has_screen && (pathname == "/" || pathname.starts_with(SCREEN_PREFIX));
        let cors_origin =
            match validate_host_and_origin(&req_headers, bound_port, is_screen_path, &serve_config)
            {
                Ok(co) => co,
                Err((status, msg)) => {
                    write_error_reply(&mut stream, status, "Forbidden", &msg, None);
                    handled += 1;
                    if max_requests.is_some_and(|max| handled >= max) {
                        break;
                    }
                    continue;
                }
            };

        if let Some(ref co) = cors_origin {
            if method == "OPTIONS"
                && req_headers.contains_key("access-control-request-method")
                && !routes.iter().any(|r| {
                    r.method == "OPTIONS"
                        && matches!(match_path_params(&r.path, &pathname), Ok(Some(_)))
                })
            {
                let matching: Vec<&HttpRouteEntry> = routes
                    .iter()
                    .filter(|r| matches!(match_path_params(&r.path, &pathname), Ok(Some(_))))
                    .collect();
                if matching.is_empty() {
                    write_error_reply(
                        &mut stream,
                        404,
                        "Not Found",
                        "No prompt names this HTTP route.",
                        Some(co),
                    );
                    handled += 1;
                    if max_requests.is_some_and(|max| handled >= max) {
                        break;
                    }
                    continue;
                }
                let mut methods_vec: Vec<String> = Vec::new();
                for m in &matching {
                    if !methods_vec.contains(&m.method) {
                        methods_vec.push(m.method.clone());
                    }
                }
                if matching.iter().any(|m| m.method == "GET")
                    && !methods_vec.iter().any(|m| m == "HEAD")
                {
                    methods_vec.push("HEAD".to_string());
                }
                if !methods_vec.iter().any(|m| m == "OPTIONS") {
                    methods_vec.push("OPTIONS".to_string());
                }
                let mut allow_headers = vec![
                    "Authorization".to_string(),
                    "Content-Type".to_string(),
                    "X-PDD-Serve-Token".to_string(),
                ];
                if let Some(ref custom) = serve_config.serve_header_display {
                    allow_headers.push(custom.clone());
                }
                let raw_resp = format!(
                    "HTTP/1.1 204 No Content\r\nAccess-Control-Allow-Origin: {co}\r\nAccess-Control-Allow-Methods: {}\r\nAccess-Control-Allow-Headers: {}\r\nAccess-Control-Max-Age: 600\r\nVary: Origin, Access-Control-Request-Method, Access-Control-Request-Headers\r\nCache-Control: no-store\r\nx-pdd-usage-source: last-known\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                    methods_vec.join(", "),
                    allow_headers.join(", ")
                );
                let _ = stream.write_all(raw_resp.as_bytes());
                let _ = stream.flush();
                handled += 1;
                if max_requests.is_some_and(|max| handled >= max) {
                    break;
                }
                continue;
            }
        }

        if !matches_serve_token(&req_headers, &serve_config) {
            let msg = serve_config
                .serve_header_display
                .as_deref()
                .map(|h| format!("Missing or invalid {h} token."))
                .unwrap_or_else(|| {
                    "Missing or invalid serve token. Send Authorization: Bearer <token> or X-PDD-Serve-Token."
                        .to_string()
                });
            write_error_reply(
                &mut stream,
                401,
                "Unauthorized",
                &msg,
                cors_origin.as_deref(),
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        }

        let Ok(body_text) = String::from_utf8(body_buf) else {
            write_error_reply(
                &mut stream,
                400,
                "Bad Request",
                "The request body must be UTF-8.",
                cors_origin.as_deref(),
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        };

        // Branch 1: Screen asset & Screen API proxy (`/` and `/__pdd/screen/*`).
        let screen_res = if has_screen {
            screen_resource_for_request(&pathname, query.as_deref(), &method)
        } else {
            None
        };
        if let Some(resource) = screen_res {
            if method == "POST" {
                let ct = req_headers
                    .get("content-type")
                    .map(|s| s.split(';').next().unwrap_or("").trim())
                    .unwrap_or("");
                if !ct.eq_ignore_ascii_case("application/json") {
                    write_error_reply(
                        &mut stream,
                        415,
                        "Unsupported Media Type",
                        "Screen actions require application/json.",
                        cors_origin.as_deref(),
                    );
                    handled += 1;
                    if max_requests.is_some_and(|max| handled >= max) {
                        break;
                    }
                    continue;
                }
            }
            let upstream_path = format!("/v1/try/{session_id}/screen/{resource}");
            let reply_res = if method == "POST" {
                let mut payload: Value =
                    serde_json::from_str(&body_text).unwrap_or_else(|_| serde_json::json!({}));
                if fresh {
                    if let Some(obj) = payload.as_object_mut() {
                        obj.entry("fresh".to_string()).or_insert(Value::Bool(true));
                    }
                }
                client.post_json_with_prefer(&upstream_path, Some(15), &payload)
            } else {
                client.get_json(&upstream_path, None)
            };
            match reply_res {
                Ok(reply) => {
                    let status = reply.status();
                    let ct = if !reply.content_type().is_empty() {
                        reply.content_type().to_string()
                    } else {
                        default_screen_content_type(&resource).to_string()
                    };
                    let text = reply.body_text();
                    let extra_usage_hdrs = reply
                        .json()
                        .filter(|j| j.get("usage").is_some() || j.get("result").is_some())
                        .map(|j| try_usage_headers(&try_usage_from_reply(j)))
                        .unwrap_or_default();
                    let mut raw_resp = format!(
                        "HTTP/1.1 {status} {}\r\nContent-Type: {ct}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nContent-Security-Policy: {SCREEN_CSP}\r\nReferrer-Policy: no-referrer\r\n{HEADER_X_CONTENT_TYPE_OPTIONS}: nosniff\r\nConnection: close\r\n",
                        http_status_reason(status),
                        text.len()
                    );
                    for (k, v) in extra_usage_hdrs {
                        raw_resp.push_str(&format!("{k}: {v}\r\n"));
                    }
                    raw_resp.push_str("\r\n");
                    if method != "HEAD" {
                        raw_resp.push_str(text);
                    }
                    let _ = stream.write_all(raw_resp.as_bytes());
                    let _ = stream.flush();
                }
                Err(_) => {
                    write_error_reply(
                        &mut stream,
                        502,
                        "Bad Gateway",
                        "The Screen request result is unknown. Read its action ID; do not resubmit.",
                        cors_origin.as_deref(),
                    );
                }
            }
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        }
        if has_screen && pathname.starts_with(SCREEN_PREFIX) {
            write_error_reply(
                &mut stream,
                404,
                "Not Found",
                "This Screen resource is not available.",
                cors_origin.as_deref(),
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        }

        // Branch 2: Named HTTP API route matching (`:param` support, literal wins over `:param`, HEAD falls back to GET).
        let mut candidates: Vec<&HttpRouteEntry> = routes
            .iter()
            .filter(|r| r.method == method || (method == "HEAD" && r.method == "GET"))
            .collect();
        candidates.sort_by_key(|r| {
            let method_mismatch = usize::from(r.method != method);
            let param_count = r.path.split('/').filter(|s| s.starts_with(':')).count();
            (method_mismatch, param_count)
        });

        let mut matched_route: Option<(&HttpRouteEntry, Map<String, Value>)> = None;
        let mut route_err: Option<(u16, String)> = None;
        for cand in candidates {
            match match_path_params(&cand.path, &pathname) {
                Ok(Some(params)) => {
                    matched_route = Some((cand, params));
                    break;
                }
                Ok(None) => {}
                Err(e) => {
                    route_err = Some(e);
                    break;
                }
            }
        }
        if let Some((status, msg)) = route_err {
            write_error_reply(
                &mut stream,
                status,
                http_status_reason(status),
                &msg,
                cors_origin.as_deref(),
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        }
        let Some((selected_route, raw_params)) = matched_route else {
            write_error_reply(
                &mut stream,
                404,
                "Not Found",
                "No prompt names this HTTP route.",
                cors_origin.as_deref(),
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        };

        // CSRF guard (`try-http.mjs:452`): reject browser navigations & embedded resources (`sec-fetch-dest` != "empty").
        if let Some(dest) = req_headers.get("sec-fetch-dest").filter(|s| !s.is_empty()) {
            if dest != "empty" {
                write_error_reply(
                    &mut stream,
                    403,
                    "Forbidden",
                    "Use curl or fetch for this API route; embedded resources and page navigations cannot spend AI calls.",
                    cors_origin.as_deref(),
                );
                handled += 1;
                if max_requests.is_some_and(|max| handled >= max) {
                    break;
                }
                continue;
            }
        }

        let call_input = match build_http_route_input(
            selected_route,
            &req_headers,
            &pathname,
            query.as_deref(),
            &raw_params,
            &body_text,
        ) {
            Ok(inp) => inp,
            Err((status, msg)) => {
                write_error_reply(
                    &mut stream,
                    status,
                    http_status_reason(status),
                    &msg,
                    cors_origin.as_deref(),
                );
                handled += 1;
                if max_requests.is_some_and(|max| handled >= max) {
                    break;
                }
                continue;
            }
        };

        let call_req_id = Uuid::new_v4().to_string();
        let mut upstream_payload = serde_json::json!({
            "requestId": call_req_id,
            "prompt": selected_route.entry_path,
            "operation": selected_route.operation,
            "input": call_input,
        });
        if fresh {
            if let Some(obj) = upstream_payload.as_object_mut() {
                obj.insert("fresh".to_string(), Value::Bool(true));
            }
        }
        let upstream_path = format!("/v1/try/{session_id}/call");

        let call_reply =
            match client.post_json_with_prefer(&upstream_path, Some(15), &upstream_payload) {
                Ok(r) => r,
                Err(e) => {
                    write_error_reply(
                        &mut stream,
                        502,
                        "Bad Gateway",
                        e.message(),
                        cors_origin.as_deref(),
                    );
                    handled += 1;
                    if max_requests.is_some_and(|max| handled >= max) {
                        break;
                    }
                    continue;
                }
            };

        let final_doc = if matches!(call_reply.status(), 200 | 202)
            && call_reply
                .json()
                .and_then(|v| v.get("state"))
                .and_then(Value::as_str)
                .is_some_and(|s| matches!(s, "queued" | "running"))
        {
            match client.wait_for_run_reply(
                &call_req_id,
                "call",
                &call_reply,
                WaitRunOptions {
                    deadline: Some(Instant::now() + Duration::from_secs(120)),
                    poll_ms: None,
                    use_wait_prefer: true,
                    use_sse_events: false,
                },
                |_, _| {},
            ) {
                Ok(d) => d,
                Err(e) => {
                    write_error_reply(
                        &mut stream,
                        502,
                        "Bad Gateway",
                        e.message(),
                        cors_origin.as_deref(),
                    );
                    handled += 1;
                    if max_requests.is_some_and(|max| handled >= max) {
                        break;
                    }
                    continue;
                }
            }
        } else if let Some(d) = call_reply.json().cloned() {
            d
        } else {
            write_error_reply(
                &mut stream,
                502,
                "Bad Gateway",
                "Upstream returned a non-JSON reply.",
                cors_origin.as_deref(),
            );
            handled += 1;
            if max_requests.is_some_and(|max| handled >= max) {
                break;
            }
            continue;
        };

        let usage_hdrs = try_usage_headers(&try_usage_from_reply(&final_doc));
        let res_part = final_doc.get("result").unwrap_or(&final_doc);
        let prog_val = res_part
            .get("program_result")
            .or_else(|| res_part.get("output"))
            .unwrap_or(res_part);

        match unwrap_http_route_response(prog_val) {
            Ok((resp_status, resp_headers, resp_body)) => {
                let mut raw_resp = format!(
                    "HTTP/1.1 {resp_status} {}\r\nContent-Length: {}\r\nConnection: close\r\n",
                    http_status_reason(resp_status),
                    resp_body.len()
                );
                for (k, v) in resp_headers {
                    raw_resp.push_str(&format!("{k}: {v}\r\n"));
                }
                if let Some(ref co) = cors_origin {
                    raw_resp.push_str(&format!("Access-Control-Allow-Origin: {co}\r\n"));
                    raw_resp.push_str(&format!(
                        "Access-Control-Expose-Headers: {EXPOSED_USAGE_HEADERS}\r\n"
                    ));
                    raw_resp.push_str("Vary: Origin\r\n");
                }
                for (k, v) in usage_hdrs {
                    raw_resp.push_str(&format!("{k}: {v}\r\n"));
                }
                raw_resp.push_str("\r\n");
                if method != "HEAD" {
                    raw_resp.push_str(&resp_body);
                }
                let _ = stream.write_all(raw_resp.as_bytes());
                let _ = stream.flush();
            }
            Err((status, msg)) => {
                write_error_reply(
                    &mut stream,
                    status,
                    http_status_reason(status),
                    &msg,
                    cors_origin.as_deref(),
                );
            }
        }

        handled += 1;
        if max_requests.is_some_and(|max| handled >= max) {
            break;
        }
    }
    0
}

fn is_raw_server_envelope(v: &Value) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    (obj.contains_key("report") && (obj.contains_key("exitCode") || obj.contains_key("refusals")))
        || (obj.contains_key("report")
            && obj.contains_key("input_world")
            && obj.contains_key("output"))
}

fn check_to_short_tuple(chk: &Value) -> Result<Value, String> {
    if let Some(arr) = chk.as_array() {
        if arr.len() >= 4 && arr.len() <= 5 {
            if let Some(val) = arr.get(4) {
                if is_raw_server_envelope(val) {
                    return Err(
                        "Refusing to write raw interpreter envelope into Short JSON check."
                            .to_string(),
                    );
                }
            }
            return Ok(Value::Array(arr.clone()));
        }
        return Err("Invalid Short JSON check tuple.".to_string());
    }
    let Some(obj) = chk.as_object() else {
        return Err("Check must be an object or Short JSON tuple.".to_string());
    };
    let cid = obj
        .get("criterion_id")
        .and_then(Value::as_str)
        .ok_or_else(|| "Check is missing criterion_id.".to_string())?;
    let target = obj
        .get("target")
        .and_then(Value::as_str)
        .ok_or_else(|| "Check is missing target.".to_string())?;
    let path = obj.get("path").and_then(Value::as_str).unwrap_or("");
    let op = obj
        .get("op")
        .and_then(Value::as_str)
        .ok_or_else(|| "Check is missing op.".to_string())?;
    let mut tuple = vec![
        Value::String(cid.to_string()),
        Value::String(target.to_string()),
        Value::String(path.to_string()),
        Value::String(op.to_string()),
    ];
    if let Some(val) = obj.get("value") {
        if is_raw_server_envelope(val) {
            return Err(
                "Refusing to write raw interpreter envelope into Short JSON check.".to_string(),
            );
        }
        tuple.push(val.clone());
    } else if !matches!(op, "exists" | "missing" | "truthy" | "falsy") {
        tuple.push(Value::Null);
    }
    Ok(Value::Array(tuple))
}

fn sanitize_v1_check(chk: &Value) -> Result<Value, String> {
    if let Some(arr) = chk.as_array() {
        if arr.len() < 4 {
            return Err("Invalid check tuple.".to_string());
        }
        let mut obj = Map::new();
        obj.insert("criterion_id".to_string(), arr[0].clone());
        obj.insert("target".to_string(), arr[1].clone());
        obj.insert("path".to_string(), arr[2].clone());
        obj.insert("op".to_string(), arr[3].clone());
        if let Some(v) = arr.get(4) {
            if is_raw_server_envelope(v) {
                return Err(
                    "Refusing to write raw interpreter envelope into scenario check.".to_string(),
                );
            }
            obj.insert("value".to_string(), v.clone());
        }
        return Ok(Value::Object(obj));
    }
    let Some(obj) = chk.as_object() else {
        return Err("Check must be an object.".to_string());
    };
    let mut clean = Map::new();
    for key in ["criterion_id", "target", "path", "op", "value"] {
        if let Some(v) = obj.get(key) {
            if key == "value" && is_raw_server_envelope(v) {
                return Err(
                    "Refusing to write raw interpreter envelope into scenario check.".to_string(),
                );
            }
            clean.insert(key.to_string(), v.clone());
        }
    }
    Ok(Value::Object(clean))
}

/// Normalize criterion IDs back to local IDs if the target test file uses non-hashed local IDs,
/// sanitize step & checks cleanly (Short JSON tuples for Short JSON files; clean v1 objects for v1
/// scenarios; NEVER writing raw server report/proof blobs), and atomically persist to disk.
pub fn save_door_case_to_repo(
    real_root: &Path,
    rel_test_path: &str,
    story_path: Option<&str>,
    new_step: &Value,
) -> Result<String, String> {
    if !is_canonical_repo_path(rel_test_path) {
        return Err(format!(
            "Refusing non-canonical scenario path: {rel_test_path}"
        ));
    }
    let full = real_root.join(rel_test_path);
    check_not_symlink(&full)?;

    let existing_raw =
        match read_regular_bytes(real_root, rel_test_path, DEFAULT_MAX_FILE_BYTES, false) {
            ReadStatus::Ok(b) => {
                String::from_utf8(b).map_err(|_| "Scenario is not valid UTF-8.".to_string())?
            }
            ReadStatus::Missing => {
                let mut skeleton = Map::new();
                if let Some(sp) = story_path {
                    skeleton.insert("story_path".to_string(), Value::String(sp.to_string()));
                }
                skeleton.insert("steps".to_string(), Value::Array(Vec::new()));
                serde_json::to_string_pretty(&Value::Object(skeleton))
                    .unwrap_or_else(|_| "{}".to_string())
            }
            _ => return Err(format!("Could not safely read {rel_test_path}.")),
        };

    let mut doc: Value = serde_json::from_str(&existing_raw)
        .map_err(|e| format!("Invalid JSON in {rel_test_path}: {e}"))?;
    let Some(obj) = doc.as_object_mut() else {
        return Err(format!("{rel_test_path} must be a JSON object."));
    };

    let is_v1_scenario = obj.get("schema_version").and_then(Value::as_str)
        == Some("prompt-runtime.program-scenario.v1");
    let top_entry_path = obj
        .get("entry_path")
        .and_then(Value::as_str)
        .map(String::from);

    let Some(raw_step_obj) = new_step.as_object() else {
        return Err("Recorded step must be a JSON object.".to_string());
    };

    // Map ac-sha256-... criterion IDs back to local IDs when the existing scenario uses local IDs.
    let mut local_first_id: Option<String> = None;
    let mut local_ids_in_use = false;
    if let Ok(found) = discover_project(real_root, false) {
        if let Some(orig) = found.tests().iter().find(|t| t.path() == rel_test_path) {
            if let Some(orig_crits) = orig
                .doc()
                .and_then(|d| d.get("criteria"))
                .and_then(Value::as_array)
            {
                let uses_local_ids = !orig_crits.iter().any(|c| {
                    c.get("id")
                        .and_then(Value::as_str)
                        .is_some_and(|id| id.starts_with("ac-sha256-"))
                });
                if uses_local_ids {
                    local_ids_in_use = true;
                    local_first_id = orig_crits
                        .first()
                        .and_then(|c| c.get("id"))
                        .and_then(Value::as_str)
                        .map(String::from);
                }
            }
        }
    }
    if !local_ids_in_use {
        // Also detect Short JSON files that use AC1/AC2 in existing check tuples.
        if let Some(existing_steps) = obj.get("steps").and_then(Value::as_array) {
            for s in existing_steps {
                if let Some(chks) = s.get("checks").and_then(Value::as_array) {
                    for c in chks {
                        let cid = c
                            .as_array()
                            .and_then(|a| a.first())
                            .and_then(Value::as_str)
                            .or_else(|| c.get("criterion_id").and_then(Value::as_str));
                        if let Some(id) = cid {
                            if !id.starts_with("ac-sha256-") {
                                local_ids_in_use = true;
                                if local_first_id.is_none() {
                                    local_first_id = Some(id.to_string());
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Deduplicate step_id against existing steps.
    let existing_step_ids: std::collections::HashSet<String> = obj
        .get("steps")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|s| s.get("step_id").and_then(Value::as_str).map(String::from))
        .collect();
    let base_step_id = raw_step_obj
        .get("step_id")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .unwrap_or("saved-case");
    let mut final_step_id = base_step_id.to_string();
    let mut suffix = 2u32;
    while existing_step_ids.contains(&final_step_id) {
        final_step_id = format!("{base_step_id}-{suffix}");
        suffix += 1;
    }

    // Build a strictly whitelisted step object (NEVER copies raw server report/proof/envelope keys).
    let mut clean_step = Map::new();
    clean_step.insert("step_id".to_string(), Value::String(final_step_id));
    if let Some(ep) = raw_step_obj
        .get("entry_path")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    {
        if is_v1_scenario || top_entry_path.as_deref() != Some(ep) {
            clean_step.insert("entry_path".to_string(), Value::String(ep.to_string()));
        }
    }
    if let Some(op) = raw_step_obj.get("operation").and_then(Value::as_str) {
        clean_step.insert("operation".to_string(), Value::String(op.to_string()));
    }
    if let Some(inp) = raw_step_obj.get("input") {
        clean_step.insert("input".to_string(), inp.clone());
    }
    if let Some(ee) = raw_step_obj.get("expected_error").filter(|v| !v.is_null()) {
        clean_step.insert("expected_error".to_string(), ee.clone());
    }

    let raw_checks = raw_step_obj
        .get("checks")
        .and_then(Value::as_array)
        .ok_or_else(|| "Recorded step is missing checks.".to_string())?;
    let mut clean_checks = Vec::with_capacity(raw_checks.len());
    for raw_chk in raw_checks {
        let mut normalized = raw_chk.clone();
        if local_ids_in_use {
            if let Some(ref fallback_local) = local_first_id {
                if let Some(co) = normalized.as_object_mut() {
                    if co
                        .get("criterion_id")
                        .and_then(Value::as_str)
                        .is_some_and(|id| id.starts_with("ac-sha256-"))
                    {
                        co.insert(
                            "criterion_id".to_string(),
                            Value::String(fallback_local.clone()),
                        );
                    }
                } else if let Some(arr) = normalized.as_array_mut() {
                    if arr
                        .first()
                        .and_then(Value::as_str)
                        .is_some_and(|id| id.starts_with("ac-sha256-"))
                    {
                        arr[0] = Value::String(fallback_local.clone());
                    }
                }
            }
        }
        if is_v1_scenario {
            clean_checks.push(sanitize_v1_check(&normalized)?);
        } else {
            clean_checks.push(check_to_short_tuple(&normalized)?);
        }
    }
    clean_step.insert("checks".to_string(), Value::Array(clean_checks));

    let steps = obj
        .entry("steps".to_string())
        .or_insert_with(|| Value::Array(Vec::new()));
    let Some(arr) = steps.as_array_mut() else {
        return Err(format!("{rel_test_path}: \"steps\" must be an array."));
    };
    arr.push(Value::Object(clean_step));

    let serialized = serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?;
    write_atomic(&full, format!("{serialized}\n").as_bytes())?;
    Ok(format!("Saved case to {rel_test_path}."))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn http_route_query_keys_keep_one_stable_order() {
        let names = ["q", "page", "limit", "sort", "a", "zone", "m", "b"];
        let props: Map<String, Value> = names
            .iter()
            .map(|n| (n.to_string(), serde_json::json!({ "type": "string" })))
            .collect();
        let entry = HttpRouteEntry {
            method: "GET".into(),
            path: "/x".into(),
            entry_path: "prompts/x.prompt.md".into(),
            operation: "get".into(),
            input_schema: serde_json::json!({
                "properties": { "query": { "properties": Value::Object(props) } }
            }),
        };
        let query = names.map(|n| format!("{n}=1")).join("&");
        let input = build_http_route_input(
            &entry,
            &HashMap::new(),
            "/x",
            Some(&query),
            &Map::new(),
            "",
        )
        .unwrap();
        let keys: Vec<&String> = input["query"].as_object().unwrap().keys().collect();
        let mut sorted = keys.clone();
        sorted.sort();
        assert_eq!(keys, sorted);
    }
}
