// Prompt: prompts/cli/code-transports.prompt.md

//! Pure-Rust port of `src/core/code-transports.mjs` (`#3650`, `#3651`, `#3777`):
//! Executes CLI (`shell: false`), stateful HTTP (managed child server or pre-running URL),
//! and stdio MCP (`initialize` with `clientInfo.version = 0.1.57` + `tools/call`) code targets
//! while preserving exact arbitrary-precision integers end-to-end.

use super::binding::CodeBinding;
use super::exact_json::{parse_exact_json, stringify_exact_json, BigInt, ExactValue};
use crate::client::auth::CLIENT_VERSION;
use pdd_infra::subprocess::run_command_with_stdin;
use percent_encoding::{utf8_percent_encode, NON_ALPHANUMERIC};
use reqwest::blocking::Client;
use reqwest::header::{HeaderMap, HeaderName, HeaderValue};
use reqwest::Method;
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use url::Url;

const DEFAULT_CLI_TIMEOUT_MS: u64 = 600_000;
const DEFAULT_HTTP_TIMEOUT_MS: u64 = 30_000;
const DEFAULT_READY_TIMEOUT_MS: u64 = 15_000;
const DEFAULT_MCP_TIMEOUT_MS: u64 = 30_000;
const MAX_OUTPUT_BYTES: usize = 10_485_760;

#[derive(Debug, Clone)]
pub enum TransportOutcome {
    Ok {
        result: ExactValue,
    },
    Error {
        error: ExactValue,
        result: Option<ExactValue>,
    },
    NotRun {
        reason: String,
    },
}

fn has_control_chars(text: &str) -> bool {
    text.chars().any(|c| {
        let code = c as u32;
        code < 0x20 || code == 0x7f
    })
}

pub fn parse_http_route_title(title: Option<&str>) -> Option<(String, String)> {
    let raw = title?.trim();
    let mut parts = raw.split_whitespace();
    let tag = parts.next()?;
    if tag != "HTTP" {
        return None;
    }
    let method = parts.next()?;
    let path = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    if !matches!(
        method,
        "GET" | "HEAD" | "POST" | "PUT" | "PATCH" | "DELETE" | "OPTIONS"
    ) || !path.starts_with('/')
    {
        return None;
    }
    Some((method.to_string(), path.to_string()))
}

pub fn run_cli_step(
    words: &[String],
    input: &ExactValue,
    cwd: &Path,
    extra_env: &BTreeMap<String, String>,
    base_env: &BTreeMap<String, String>,
    timeout_ms: Option<u64>,
) -> TransportOutcome {
    if words.is_empty() {
        return TransportOutcome::NotRun {
            reason: "Command must not be empty.".to_string(),
        };
    }
    let Some(argv_arr) = input.get("argv").and_then(ExactValue::as_array) else {
        return TransportOutcome::NotRun {
            reason: "CLI input is unsupported.".to_string(),
        };
    };
    let mut args: Vec<String> = words[1..].to_vec();
    for item in argv_arr {
        let Some(s) = item.as_str() else {
            return TransportOutcome::NotRun {
                reason: "CLI input is unsupported.".to_string(),
            };
        };
        args.push(s.to_string());
    }
    let stdin = input
        .get("stdin")
        .and_then(ExactValue::as_str)
        .unwrap_or("");
    if base_env.get("PDD_JIT_VERIFY").map(String::as_str) == Some("1") {
        return run_sandboxed_jit_cli_step(
            &words[0],
            &args,
            cwd,
            extra_env,
            base_env,
            stdin.as_bytes(),
            timeout_ms.unwrap_or(DEFAULT_CLI_TIMEOUT_MS),
        );
    }
    let mut merged_env = base_env.clone();
    for (k, v) in extra_env {
        merged_env.insert(k.clone(), v.clone());
    }
    let out = run_command_with_stdin(
        &words[0],
        &args,
        cwd,
        &merged_env,
        Some(stdin.as_bytes()),
        timeout_ms.unwrap_or(DEFAULT_CLI_TIMEOUT_MS),
    );
    if out.timed_out() || out.spawn_error().is_some() || out.exit_code().is_none() {
        let msg = out.spawn_error().map(String::from).unwrap_or_else(|| {
            if out.timed_out() {
                "timed out".to_string()
            } else {
                out.signal()
                    .map(String::from)
                    .unwrap_or_else(|| "unknown reason".to_string())
            }
        });
        return TransportOutcome::NotRun {
            reason: format!("Command did not complete: {msg}"),
        };
    }
    let exit_code = out.exit_code().unwrap_or(-1) as i64;
    TransportOutcome::Ok {
        result: ExactValue::Object(vec![
            (
                "exit_code".to_string(),
                ExactValue::Int(BigInt::from_i64(exit_code)),
            ),
            (
                "stdout".to_string(),
                ExactValue::String(out.stdout().to_string()),
            ),
            (
                "stderr".to_string(),
                ExactValue::String(out.stderr().to_string()),
            ),
        ]),
    }
}

fn jit_verify_repo_root(base_env: &BTreeMap<String, String>) -> Option<std::path::PathBuf> {
    base_env
        .get("PDD_JIT_VERIFY_REPO_ROOT")
        .filter(|s| !s.is_empty())
        .map(std::path::PathBuf::from)
}

fn run_sandboxed_jit_cli_step(
    program: &str,
    args: &[String],
    cwd: &Path,
    extra_env: &BTreeMap<String, String>,
    base_env: &BTreeMap<String, String>,
    stdin_bytes: &[u8],
    timeout_ms: u64,
) -> TransportOutcome {
    let Ok(scratch) = tempfile::Builder::new().prefix("pdd-jit-cli-").tempdir() else {
        return TransportOutcome::NotRun {
            reason: "Failed to allocate verification scratch directory.".to_string(),
        };
    };
    let mut target_env: Vec<(String, String)> = extra_env
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    if let Some(td) = base_env.get("CARGO_TARGET_DIR") {
        target_env.push(("CARGO_TARGET_DIR".to_string(), td.clone()));
    }
    let limit = crate::code_jit::sandbox::resolve_verify_code_sandbox(
        cwd,
        scratch.path(),
        program,
        dirs::home_dir().as_deref(),
        jit_verify_repo_root(base_env).as_deref(),
        crate::code_jit::sandbox::NetworkPolicy::DenyAll,
        target_env,
    );
    let mut cmd = match crate::code_jit::sandbox::prepare_builder_command(program, args, &limit) {
        Ok(c) => c,
        Err(e) => {
            return TransportOutcome::NotRun {
                reason: format!("Command did not complete: {e}"),
            };
        }
    };
    cmd.current_dir(cwd)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            return TransportOutcome::NotRun {
                reason: format!("Command did not complete: {e}"),
            };
        }
    };
    if let Some(mut sin) = child.stdin.take() {
        let bytes = stdin_bytes.to_vec();
        thread::spawn(move || {
            let _ = sin.write_all(&bytes);
        });
    }
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let (out_tx, out_rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(1);
    let (err_tx, err_rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(1);
    thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut p) = stdout_pipe {
            let mut chunk = [0u8; 8192];
            while let Ok(n) = p.read(&mut chunk) {
                if n == 0 || buf.len() >= MAX_OUTPUT_BYTES {
                    break;
                }
                let take = n.min(MAX_OUTPUT_BYTES - buf.len());
                buf.extend_from_slice(&chunk[..take]);
            }
        }
        let _ = out_tx.send(buf);
    });
    thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut p) = stderr_pipe {
            let mut chunk = [0u8; 8192];
            while let Ok(n) = p.read(&mut chunk) {
                if n == 0 || buf.len() >= MAX_OUTPUT_BYTES {
                    break;
                }
                let take = n.min(MAX_OUTPUT_BYTES - buf.len());
                buf.extend_from_slice(&chunk[..take]);
            }
        }
        let _ = err_tx.send(buf);
    });
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if Instant::now() >= deadline {
                    #[cfg(unix)]
                    unsafe {
                        let pgid = child.id() as libc::pid_t;
                        if pgid > 1 {
                            libc::kill(-pgid, libc::SIGKILL);
                        }
                    }
                    let _ = child.kill();
                    let _ = child.wait();
                    return TransportOutcome::NotRun {
                        reason: "Command did not complete: timed out".to_string(),
                    };
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return TransportOutcome::NotRun {
                    reason: format!("Command did not complete: {e}"),
                };
            }
        }
    };
    #[cfg(unix)]
    unsafe {
        let pgid = child.id() as libc::pid_t;
        if pgid > 1 {
            libc::kill(-pgid, libc::SIGKILL);
        }
    }
    let rem = deadline
        .saturating_duration_since(Instant::now())
        .min(Duration::from_millis(250));
    let stdout_bytes = out_rx.recv_timeout(rem).unwrap_or_default();
    let stderr_bytes = err_rx.recv_timeout(rem).unwrap_or_default();
    let Some(code) = status.code() else {
        return TransportOutcome::NotRun {
            reason: "Command did not complete: terminated by signal".to_string(),
        };
    };
    TransportOutcome::Ok {
        result: ExactValue::Object(vec![
            (
                "exit_code".to_string(),
                ExactValue::Int(BigInt::from_i64(code as i64)),
            ),
            (
                "stdout".to_string(),
                ExactValue::String(String::from_utf8_lossy(&stdout_bytes).into_owned()),
            ),
            (
                "stderr".to_string(),
                ExactValue::String(String::from_utf8_lossy(&stderr_bytes).into_owned()),
            ),
        ]),
    }
}

pub struct BuiltHttpRequest {
    pub method: String,
    pub url: String,
    pub headers: BTreeMap<String, String>,
    pub body: Option<String>,
}

fn exact_scalar_to_string(v: &ExactValue) -> String {
    match v {
        ExactValue::String(s) => s.clone(),
        ExactValue::Int(bi) => bi.to_decimal_string(),
        ExactValue::Bool(b) => b.to_string(),
        ExactValue::Null => "null".to_string(),
        ExactValue::Float(f) => format!("{f}"),
        other => stringify_exact_json(other),
    }
}

pub fn build_http_request(
    input: &ExactValue,
    entry: Option<&Map<String, Value>>,
    base_url: &str,
    default_headers: &BTreeMap<String, String>,
) -> Result<BuiltHttpRequest, String> {
    if !input.is_object() {
        return Err("HTTP step input must be an object.".to_string());
    }
    let route = entry
        .and_then(|e| e.get("input_schema"))
        .and_then(|s| s.get("title"))
        .and_then(Value::as_str)
        .and_then(|t| parse_http_route_title(Some(t)));

    let raw_method = if let Some(mv) = input.get("method") {
        mv.as_str().map(String::from)
    } else if let Some((ref m, _)) = route {
        Some(m.clone())
    } else if input.get("path").and_then(ExactValue::as_str).is_some() {
        Some("GET".to_string())
    } else {
        None
    };
    let Some(m) = raw_method else {
        return Err("Unsupported HTTP method \"null\".".to_string());
    };
    let method = m.to_ascii_uppercase();
    if !matches!(
        method.as_str(),
        "GET" | "HEAD" | "POST" | "PUT" | "PATCH" | "DELETE" | "OPTIONS"
    ) {
        return Err(format!("Unsupported HTTP method \"{m}\"."));
    }

    let raw_path = input
        .get("path")
        .and_then(ExactValue::as_str)
        .map(String::from)
        .or_else(|| route.map(|(_, p)| p));
    let Some(mut path) = raw_path else {
        return Err("HTTP input requires a request path starting with \"/\".".to_string());
    };
    if !path.starts_with('/') || path.chars().any(char::is_whitespace) || has_control_chars(&path) {
        return Err("HTTP input requires a request path starting with \"/\".".to_string());
    }

    let param_source = input
        .get("params")
        .filter(|v| v.is_object())
        .unwrap_or(input);
    let mut substituted = String::with_capacity(path.len());
    let chars: Vec<char> = path.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == ':' && chars.get(i + 1).is_some_and(|c| c.is_ascii_alphabetic()) {
            let mut j = i + 1;
            while j < chars.len() && (chars[j].is_ascii_alphanumeric() || chars[j] == '_') {
                j += 1;
            }
            let name: String = chars[i + 1..j].iter().collect();
            let Some(val) = param_source
                .get(&name)
                .filter(|v| !matches!(v, ExactValue::Null))
            else {
                return Err(format!("HTTP input is missing route parameter \"{name}\"."));
            };
            let s = exact_scalar_to_string(val);
            let encoded = utf8_percent_encode(&s, NON_ALPHANUMERIC).to_string();
            substituted.push_str(&encoded);
            i = j;
        } else {
            substituted.push(chars[i]);
            i += 1;
        }
    }
    path = substituted;

    let mut url = Url::parse(&format!("{base_url}{path}"))
        .map_err(|_| format!("Invalid HTTP request URL for path \"{path}\"."))?;

    if let Some(q) = input.get("query") {
        let Some(entries) = q.as_object() else {
            return Err("HTTP input.query must be a plain object.".to_string());
        };
        let mut qp = url.query_pairs_mut();
        for (k, val) in entries {
            if matches!(val, ExactValue::Null) {
                continue;
            }
            if let Some(arr) = val.as_array() {
                for item in arr {
                    qp.append_pair(k, &exact_scalar_to_string(item));
                }
            } else {
                qp.append_pair(k, &exact_scalar_to_string(val));
            }
        }
        drop(qp);
    }

    let mut headers = BTreeMap::new();
    for (k, v) in default_headers {
        headers.insert(k.to_ascii_lowercase(), v.clone());
    }
    if let Some(hdrs) = input.get("headers") {
        let Some(entries) = hdrs.as_object() else {
            return Err("HTTP input.headers must be a plain object.".to_string());
        };
        for (k, v) in entries {
            if k.is_empty() || has_control_chars(k) {
                return Err(format!("Invalid HTTP header name \"{k}\"."));
            }
            let Some(vs) = v.as_str().filter(|s| !has_control_chars(s)) else {
                return Err(format!("Invalid HTTP header value for \"{k}\"."));
            };
            headers.insert(k.to_ascii_lowercase(), vs.to_string());
        }
    }

    let mut body = None;
    if let Some(b) = input.get("body") {
        if let Some(s) = b.as_str() {
            body = Some(s.to_string());
            headers
                .entry("content-type".to_string())
                .or_insert_with(|| "text/plain; charset=utf-8".to_string());
        } else {
            body = Some(stringify_exact_json(b));
            headers
                .entry("content-type".to_string())
                .or_insert_with(|| "application/json; charset=utf-8".to_string());
        }
    }

    Ok(BuiltHttpRequest {
        method,
        url: url.to_string(),
        headers,
        body,
    })
}

fn allocate_loopback_port() -> Result<u16, String> {
    let listener = TcpListener::bind("127.0.0.1:0")
        .map_err(|e| format!("Could not reserve HTTP port: {e}"))?;
    let port = listener
        .local_addr()
        .map_err(|e| format!("Could not read reserved port: {e}"))?
        .port();
    drop(listener);
    Ok(port)
}

fn stop_child(child: &mut Child) {
    if child.try_wait().ok().flatten().is_some() {
        return;
    }
    #[cfg(unix)]
    unsafe {
        libc::kill(child.id() as libc::pid_t, libc::SIGTERM);
    }
    let deadline = Instant::now() + Duration::from_secs(2);
    while Instant::now() < deadline {
        if child.try_wait().ok().flatten().is_some() {
            return;
        }
        thread::sleep(Duration::from_millis(25));
    }
    let _ = child.kill();
    let _ = child.wait();
}

fn is_json_content_type(ct: &str) -> bool {
    let lower = ct.to_ascii_lowercase();
    lower.contains("application/json") || lower.contains("+json")
}

fn send_http_request(
    client: &Client,
    req: &BuiltHttpRequest,
    timeout_ms: u64,
) -> Result<ExactValue, String> {
    let method =
        Method::from_bytes(req.method.as_bytes()).map_err(|e| format!("Bad HTTP method: {e}"))?;
    let mut hmap = HeaderMap::new();
    for (k, v) in &req.headers {
        let name = HeaderName::from_bytes(k.as_bytes())
            .map_err(|_| format!("Invalid HTTP header name \"{k}\"."))?;
        let val = HeaderValue::from_str(v)
            .map_err(|_| format!("Invalid HTTP header value for \"{k}\"."))?;
        hmap.insert(name, val);
    }
    let mut builder = client
        .request(method, &req.url)
        .headers(hmap)
        .timeout(Duration::from_millis(timeout_ms));
    if let Some(ref b) = req.body {
        builder = builder.body(b.clone());
    }
    let mut resp = builder
        .send()
        .map_err(|e| format!("HTTP request failed: {e}"))?;
    let status = resp.status().as_u16() as i64;
    let mut res_headers_map: BTreeMap<String, String> = BTreeMap::new();
    for (k, v) in resp.headers() {
        let key = k.as_str().to_ascii_lowercase();
        let val = v.to_str().unwrap_or("").to_string();
        res_headers_map
            .entry(key)
            .and_modify(|prev| {
                prev.push_str(", ");
                prev.push_str(&val);
            })
            .or_insert(val);
    }
    let mut buf = Vec::new();
    let mut limited = (&mut resp).take((MAX_OUTPUT_BYTES + 1) as u64);
    limited
        .read_to_end(&mut buf)
        .map_err(|e| format!("HTTP response read failed: {e}"))?;
    if buf.len() > MAX_OUTPUT_BYTES {
        return Err("HTTP response body exceeded 10 MiB cap.".to_string());
    }
    let raw_text = String::from_utf8_lossy(&buf).into_owned();
    let ct = res_headers_map
        .get("content-type")
        .map(String::as_str)
        .unwrap_or("");
    let parsed_body = if is_json_content_type(ct) {
        if raw_text.trim().is_empty() {
            ExactValue::Null
        } else {
            parse_exact_json(&raw_text).unwrap_or_else(|_| ExactValue::String(raw_text.clone()))
        }
    } else {
        ExactValue::String(raw_text)
    };
    let header_entries: Vec<(String, ExactValue)> = res_headers_map
        .into_iter()
        .map(|(k, v)| (k, ExactValue::String(v)))
        .collect();
    Ok(ExactValue::Object(vec![
        (
            "status".to_string(),
            ExactValue::Int(BigInt::from_i64(status)),
        ),
        ("headers".to_string(), ExactValue::Object(header_entries)),
        ("body".to_string(), parsed_body),
    ]))
}

pub struct HttpSession {
    base_url: String,
    default_headers: BTreeMap<String, String>,
    timeout_ms: u64,
    client: Client,
    child: Option<Child>,
}

impl HttpSession {
    pub fn start(
        binding: &CodeBinding,
        cwd: &Path,
        base_env: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        let client = Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .build()
            .map_err(|e| format!("HTTP client init failed: {e}"))?;
        let mut child: Option<Child> = None;
        let stderr_tail = Arc::new(Mutex::new(String::new()));
        let mut port_opt: Option<u16> = None;
        let base_url = if let Some(ref cmd_words) = binding.command {
            let port = allocate_loopback_port()?;
            port_opt = Some(port);
            let argv: Vec<String> = cmd_words
                .iter()
                .map(|w| {
                    w.replace("{port}", &port.to_string())
                        .replace("{PORT}", &port.to_string())
                })
                .collect();
            let _jit_scratch: Option<tempfile::TempDir>;
            let mut cmd = if base_env.get("PDD_JIT_VERIFY").map(String::as_str) == Some("1") {
                let scratch = tempfile::Builder::new()
                    .prefix("pdd-jit-http-")
                    .tempdir()
                    .map_err(|e| format!("HTTP sandbox scratch failed: {e}"))?;
                let mut target_env: Vec<(String, String)> = binding
                    .env
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                target_env.push(("PORT".to_string(), port.to_string()));
                target_env.push(("HOST".to_string(), "127.0.0.1".to_string()));
                let limit = crate::code_jit::sandbox::resolve_verify_code_sandbox(
                    cwd,
                    scratch.path(),
                    &argv[0],
                    dirs::home_dir().as_deref(),
                    jit_verify_repo_root(base_env).as_deref(),
                    crate::code_jit::sandbox::NetworkPolicy::LoopbackTcpPort(port),
                    target_env,
                );
                let mut c =
                    crate::code_jit::sandbox::prepare_builder_command(&argv[0], &argv[1..], &limit)
                        .map_err(|e| format!("HTTP server sandbox failed: {e}"))?;
                c.current_dir(cwd)
                    .stdin(Stdio::null())
                    .stdout(Stdio::null())
                    .stderr(Stdio::piped());
                _jit_scratch = Some(scratch);
                c
            } else {
                _jit_scratch = None;
                let mut c = Command::new(&argv[0]);
                c.args(&argv[1..])
                    .current_dir(cwd)
                    .env_clear()
                    .envs(base_env)
                    .envs(&binding.env)
                    .env("PORT", port.to_string())
                    .env("HOST", "127.0.0.1")
                    .stdin(Stdio::null())
                    .stdout(Stdio::null())
                    .stderr(Stdio::piped());
                c
            };
            let mut spawned = cmd
                .spawn()
                .map_err(|e| format!("HTTP server failed to start: {e}"))?;
            if let Some(mut se) = spawned.stderr.take() {
                let tail_ref = Arc::clone(&stderr_tail);
                thread::spawn(move || {
                    let mut buf = [0u8; 1024];
                    while let Ok(n) = se.read(&mut buf) {
                        if n == 0 {
                            break;
                        }
                        if let Ok(mut g) = tail_ref.lock() {
                            g.push_str(&String::from_utf8_lossy(&buf[..n]));
                            if g.len() > 4096 {
                                let keep = g.len() - 4096;
                                g.drain(..keep);
                            }
                        }
                    }
                });
            }
            child = Some(spawned);
            format!("http://127.0.0.1:{port}")
        } else {
            binding
                .url
                .clone()
                .ok_or_else(|| "HTTP target requires command or url.".to_string())?
        };

        // Wait for server readiness if managed child or explicit ready path.
        if child.is_some() || binding.ready.is_some() {
            let timeout = binding.ready_timeout_ms.unwrap_or(if child.is_some() {
                DEFAULT_READY_TIMEOUT_MS
            } else {
                5_000
            });
            let deadline = Instant::now() + Duration::from_millis(timeout);
            let mut ready = false;
            while Instant::now() < deadline {
                if let Some(ref mut ch) = child {
                    if let Ok(Some(st)) = ch.try_wait() {
                        let tail_note = stderr_tail
                            .lock()
                            .ok()
                            .and_then(|s| s.trim().lines().last().map(|l| format!(" stderr: {l}")))
                            .unwrap_or_default();
                        return Err(format!(
                            "HTTP server exited before becoming ready (exit {}).{tail_note}",
                            st.code()
                                .map(|c| c.to_string())
                                .unwrap_or_else(|| "signal".to_string())
                        ));
                    }
                }
                if let Some(ref ready_path) = binding.ready {
                    let probe_req = BuiltHttpRequest {
                        method: "GET".to_string(),
                        url: format!("{base_url}{ready_path}"),
                        headers: BTreeMap::new(),
                        body: None,
                    };
                    if let Ok(res) = send_http_request(&client, &probe_req, 2_000) {
                        let status = res
                            .get("status")
                            .and_then(ExactValue::as_exact_bigint)
                            .and_then(|b| b.to_decimal_string().parse::<u16>().ok())
                            .unwrap_or(0);
                        if (200..400).contains(&status) {
                            ready = true;
                            break;
                        }
                    }
                } else if let Some(port) = port_opt {
                    if TcpStream::connect_timeout(
                        &format!("127.0.0.1:{port}").parse().expect("loopback"),
                        Duration::from_millis(300),
                    )
                    .is_ok()
                    {
                        ready = true;
                        break;
                    }
                }
                thread::sleep(Duration::from_millis(50));
            }
            if !ready {
                if let Some(ref mut ch) = child {
                    stop_child(ch);
                }
                let tail_note = stderr_tail
                    .lock()
                    .ok()
                    .and_then(|s| s.trim().lines().last().map(|l| format!(" stderr: {l}")))
                    .unwrap_or_default();
                return Err(format!(
                    "HTTP server did not become ready within {timeout}ms.{tail_note}"
                ));
            }
        }

        Ok(Self {
            base_url,
            default_headers: binding.headers.clone(),
            timeout_ms: binding.timeout_ms.unwrap_or(DEFAULT_HTTP_TIMEOUT_MS),
            client,
            child,
        })
    }

    pub fn invoke(
        &self,
        step_input: &ExactValue,
        has_expected_error: bool,
        entry: Option<&Map<String, Value>>,
    ) -> TransportOutcome {
        let req = match build_http_request(step_input, entry, &self.base_url, &self.default_headers)
        {
            Ok(r) => r,
            Err(reason) => return TransportOutcome::NotRun { reason },
        };
        let res = match send_http_request(&self.client, &req, self.timeout_ms) {
            Ok(v) => v,
            Err(reason) => return TransportOutcome::NotRun { reason },
        };
        let status = res
            .get("status")
            .and_then(ExactValue::as_exact_bigint)
            .and_then(|b| b.to_decimal_string().parse::<i64>().ok())
            .unwrap_or(0);
        if has_expected_error && status >= 400 {
            let body = res.get("body");
            let err_val = body
                .and_then(|b| b.get("error").filter(|e| e.is_object()).cloned())
                .or_else(|| {
                    body.filter(|b| {
                        b.is_object() && b.get("code").and_then(ExactValue::as_str).is_some()
                    })
                    .cloned()
                })
                .unwrap_or_else(|| {
                    let msg = body
                        .and_then(ExactValue::as_str)
                        .map(String::from)
                        .unwrap_or_else(|| format!("HTTP {status}"));
                    ExactValue::Object(vec![
                        ("code".to_string(), ExactValue::String(status.to_string())),
                        ("message".to_string(), ExactValue::String(msg)),
                        (
                            "status".to_string(),
                            ExactValue::Int(BigInt::from_i64(status)),
                        ),
                    ])
                });
            return TransportOutcome::Error {
                error: err_val,
                result: Some(res),
            };
        }
        TransportOutcome::Ok { result: res }
    }

    pub fn close(&mut self) {
        if let Some(ref mut ch) = self.child {
            stop_child(ch);
        }
    }
}

impl Drop for HttpSession {
    fn drop(&mut self) {
        self.close();
    }
}

pub struct McpSession {
    child: Child,
    stdin: ChildStdin,
    rx: std::sync::mpsc::Receiver<ExactValue>,
    next_id: u64,
    tool: Option<String>,
    timeout_ms: u64,
}

impl McpSession {
    pub fn start(
        binding: &CodeBinding,
        cwd: &Path,
        base_env: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        let words = binding
            .command
            .as_ref()
            .filter(|w| !w.is_empty())
            .ok_or_else(|| "MCP target requires command.".to_string())?;
        let _jit_scratch: Option<tempfile::TempDir>;
        let mut cmd = if base_env.get("PDD_JIT_VERIFY").map(String::as_str) == Some("1") {
            let scratch = tempfile::Builder::new()
                .prefix("pdd-jit-mcp-")
                .tempdir()
                .map_err(|e| format!("MCP sandbox scratch failed: {e}"))?;
            let target_env: Vec<(String, String)> = binding
                .env
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            let limit = crate::code_jit::sandbox::resolve_verify_code_sandbox(
                cwd,
                scratch.path(),
                &words[0],
                dirs::home_dir().as_deref(),
                jit_verify_repo_root(base_env).as_deref(),
                crate::code_jit::sandbox::NetworkPolicy::DenyAll,
                target_env,
            );
            let mut c =
                crate::code_jit::sandbox::prepare_builder_command(&words[0], &words[1..], &limit)
                    .map_err(|e| format!("MCP server sandbox failed: {e}"))?;
            c.current_dir(cwd)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            _jit_scratch = Some(scratch);
            c
        } else {
            _jit_scratch = None;
            let mut c = Command::new(&words[0]);
            c.args(&words[1..])
                .current_dir(cwd)
                .env_clear()
                .envs(base_env)
                .envs(&binding.env)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            c
        };
        let mut child = cmd
            .spawn()
            .map_err(|e| format!("MCP server failed to start: {e}"))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "MCP server stdin unavailable.".to_string())?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "MCP server stdout unavailable.".to_string())?;
        let stderr_tail = Arc::new(Mutex::new(String::new()));
        if let Some(mut se) = child.stderr.take() {
            let tail_ref = Arc::clone(&stderr_tail);
            thread::spawn(move || {
                let mut buf = [0u8; 1024];
                while let Ok(n) = se.read(&mut buf) {
                    if n == 0 {
                        break;
                    }
                    if let Ok(mut g) = tail_ref.lock() {
                        g.push_str(&String::from_utf8_lossy(&buf[..n]));
                        if g.len() > 4096 {
                            let keep = g.len() - 4096;
                            g.drain(..keep);
                        }
                    }
                }
            });
        }
        let (tx, rx) = std::sync::mpsc::channel::<ExactValue>();
        thread::spawn(move || {
            let reader = BufReader::new(stdout);
            for line_res in reader.lines() {
                let Ok(line) = line_res else {
                    break;
                };
                let trimmed = line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                if let Ok(msg) = parse_exact_json(trimmed) {
                    if msg.is_object() && msg.get("id").is_some() && tx.send(msg).is_err() {
                        break;
                    }
                }
            }
        });

        let timeout_ms = binding.timeout_ms.unwrap_or(DEFAULT_MCP_TIMEOUT_MS);
        let mut sess = Self {
            child,
            stdin,
            rx,
            next_id: 1,
            tool: binding.tool.clone(),
            timeout_ms,
        };

        let init_params = ExactValue::Object(vec![
            (
                "protocolVersion".to_string(),
                ExactValue::String("2025-03-26".to_string()),
            ),
            ("capabilities".to_string(), ExactValue::Object(Vec::new())),
            (
                "clientInfo".to_string(),
                ExactValue::Object(vec![
                    ("name".to_string(), ExactValue::String("pdd".to_string())),
                    (
                        "version".to_string(),
                        ExactValue::String(CLIENT_VERSION.to_string()),
                    ),
                ]),
            ),
        ]);
        let init_reply = match sess.request(
            "initialize",
            init_params,
            timeout_ms.min(DEFAULT_READY_TIMEOUT_MS),
        ) {
            Ok(r) => r,
            Err(err) => {
                let tail_note = stderr_tail
                    .lock()
                    .ok()
                    .and_then(|s| s.trim().lines().last().map(|l| format!(" stderr: {l}")))
                    .unwrap_or_default();
                sess.close();
                return Err(format!("MCP initialize did not complete: {err}{tail_note}"));
            }
        };
        if let Some(err_obj) = init_reply.get("error") {
            let msg = err_obj
                .get("message")
                .and_then(ExactValue::as_str)
                .map(String::from)
                .unwrap_or_else(|| stringify_exact_json(err_obj));
            sess.close();
            return Err(format!("MCP initialize failed: {msg}"));
        }
        let notif = ExactValue::Object(vec![
            ("jsonrpc".to_string(), ExactValue::String("2.0".to_string())),
            (
                "method".to_string(),
                ExactValue::String("notifications/initialized".to_string()),
            ),
        ]);
        let _ = writeln!(sess.stdin, "{}", stringify_exact_json(&notif));
        let _ = sess.stdin.flush();
        Ok(sess)
    }

    fn request(
        &mut self,
        method: &str,
        params: ExactValue,
        timeout_ms: u64,
    ) -> Result<ExactValue, String> {
        let id = self.next_id;
        self.next_id += 1;
        let frame = ExactValue::Object(vec![
            ("jsonrpc".to_string(), ExactValue::String("2.0".to_string())),
            ("id".to_string(), ExactValue::Int(BigInt::from_u64(id))),
            ("method".to_string(), ExactValue::String(method.to_string())),
            ("params".to_string(), params),
        ]);
        writeln!(self.stdin, "{}", stringify_exact_json(&frame))
            .and_then(|_| self.stdin.flush())
            .map_err(|e| format!("MCP write failed: {e}"))?;
        let deadline = Instant::now() + Duration::from_millis(timeout_ms);
        loop {
            let rem = deadline.saturating_duration_since(Instant::now());
            if rem.is_zero() {
                return Err(format!("MCP {method} timed out after {timeout_ms}ms."));
            }
            match self.rx.recv_timeout(rem) {
                Ok(msg) => {
                    let msg_id = msg
                        .get("id")
                        .and_then(ExactValue::as_exact_bigint)
                        .and_then(|b| b.to_decimal_string().parse::<u64>().ok());
                    if msg_id == Some(id) {
                        return Ok(msg);
                    }
                }
                Err(_) => return Err(format!("MCP {method} timed out after {timeout_ms}ms.")),
            }
        }
    }

    pub fn invoke(
        &mut self,
        step_operation: &str,
        step_input: &ExactValue,
        has_expected_error: bool,
    ) -> TransportOutcome {
        if !step_input.is_object() {
            return TransportOutcome::NotRun {
                reason: "MCP step input must be an object.".to_string(),
            };
        }
        let mut tool_name = self
            .tool
            .clone()
            .unwrap_or_else(|| step_operation.to_string());
        let mut tool_args = step_input.clone();
        if let Some(args_obj) = step_input.get("arguments").filter(|v| v.is_object()) {
            if let Some(t) = step_input
                .get("tool")
                .or_else(|| step_input.get("name"))
                .and_then(ExactValue::as_str)
            {
                tool_name = t.to_string();
                tool_args = args_obj.clone();
            }
        }
        if tool_name.is_empty() {
            return TransportOutcome::NotRun {
                reason: "MCP step requires a tool name.".to_string(),
            };
        }
        let params = ExactValue::Object(vec![
            ("name".to_string(), ExactValue::String(tool_name)),
            ("arguments".to_string(), tool_args),
        ]);
        let response = match self.request("tools/call", params, self.timeout_ms) {
            Ok(r) => r,
            Err(e) => {
                return TransportOutcome::NotRun {
                    reason: format!("MCP tools/call did not complete: {e}"),
                }
            }
        };
        if let Some(err_obj) = response.get("error") {
            let code = err_obj
                .get("code")
                .map(exact_scalar_to_string)
                .unwrap_or_else(|| "mcp-error".to_string());
            let message = err_obj
                .get("message")
                .and_then(ExactValue::as_str)
                .unwrap_or("MCP error")
                .to_string();
            let mut entries = vec![
                ("code".to_string(), ExactValue::String(code)),
                ("message".to_string(), ExactValue::String(message)),
            ];
            if let Some(data) = err_obj.get("data") {
                entries.push(("data".to_string(), data.clone()));
            }
            return TransportOutcome::Error {
                error: ExactValue::Object(entries),
                result: None,
            };
        }
        let result = response.get("result").cloned().unwrap_or(ExactValue::Null);
        if has_expected_error && result.get("isError").and_then(ExactValue::as_bool) == Some(true) {
            let text = result
                .get("content")
                .and_then(ExactValue::as_array)
                .and_then(|arr| arr.first())
                .and_then(|item| item.get("text"))
                .and_then(ExactValue::as_str)
                .unwrap_or("");
            let parsed_err = if !text.is_empty() {
                parse_exact_json(text).ok().filter(|v| {
                    v.is_object() && v.get("code").and_then(ExactValue::as_str).is_some()
                })
            } else {
                None
            };
            let err_val = parsed_err.unwrap_or_else(|| {
                ExactValue::Object(vec![
                    (
                        "code".to_string(),
                        ExactValue::String("mcp-tool-error".to_string()),
                    ),
                    (
                        "message".to_string(),
                        ExactValue::String(if text.is_empty() {
                            "MCP tool returned isError: true".to_string()
                        } else {
                            text.to_string()
                        }),
                    ),
                ])
            });
            return TransportOutcome::Error {
                error: err_val,
                result: Some(result),
            };
        }
        TransportOutcome::Ok { result }
    }

    pub fn close(&mut self) {
        stop_child(&mut self.child);
    }
}

impl Drop for McpSession {
    fn drop(&mut self) {
        self.close();
    }
}
