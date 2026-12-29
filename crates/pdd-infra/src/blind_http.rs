// Prompt: prompts/cli/blind-audit.prompt.md

//! Safe bounded HTTP/JSON-RPC black-box probe transport for `pdd audit --blind`.

use crate::http::is_loopback_host;
use std::io::Read;
use std::time::{Duration, Instant};
use url::Url;

pub const MAX_PROBE_RESPONSE_BYTES: usize = 1024 * 1024;

#[derive(Debug, Clone)]
pub struct HttpProbeOutput {
    pub status_code: Option<u16>,
    pub elapsed_ms: u64,
    pub body: String,
    pub headers_text: String,
    pub ok: bool,
    pub error: Option<String>,
}

/// Validates a black-box probe URL (`https://` or loopback `http://`, no credentials or control chars).
pub fn validate_blind_probe_url(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("Probe URL must not be empty.".to_string());
    }
    if trimmed.chars().any(char::is_control) {
        return Err("Probe URL must not contain control characters.".to_string());
    }
    let parsed = Url::parse(trimmed).map_err(|_| format!("Invalid probe URL \"{trimmed}\"."))?;
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err("Probe URL must not embed credentials.".to_string());
    }
    let host = parsed
        .host_str()
        .filter(|h| !h.is_empty())
        .ok_or_else(|| format!("Probe URL \"{trimmed}\" is missing a host."))?;
    let loopback = is_loopback_host(host);
    if parsed.scheme() != "https" && !(parsed.scheme() == "http" && loopback) {
        return Err(
            "Probe URL must use https:// or loopback http:// (127.0.0.1, localhost, [::1])."
                .to_string(),
        );
    }
    Ok(trimmed.trim_end_matches('/').to_string())
}

/// Sends a single bounded HTTP request for black-box discovery and response scanning.
pub fn send_blind_http_probe(
    method: &str,
    url: &str,
    headers: &[(&str, &str)],
    json_body: Option<&serde_json::Value>,
    timeout_ms: u64,
) -> HttpProbeOutput {
    let start = Instant::now();
    let timeout = Duration::from_millis(timeout_ms.clamp(250, 120_000));
    let client = match reqwest::blocking::Client::builder()
        .timeout(timeout)
        .redirect(reqwest::redirect::Policy::none())
        .build()
    {
        Ok(c) => c,
        Err(e) => {
            return HttpProbeOutput {
                status_code: None,
                elapsed_ms: start.elapsed().as_millis() as u64,
                body: String::new(),
                headers_text: String::new(),
                ok: false,
                error: Some(format!("HTTP client init failed: {e}")),
            };
        }
    };

    let req_method = match method.to_ascii_uppercase().as_str() {
        "GET" => reqwest::Method::GET,
        "POST" => reqwest::Method::POST,
        "DELETE" => reqwest::Method::DELETE,
        "HEAD" => reqwest::Method::HEAD,
        _ => reqwest::Method::GET,
    };
    let mut req = client.request(req_method, url);
    for (k, v) in headers {
        req = req.header(*k, *v);
    }
    if let Some(body) = json_body {
        req = req
            .header("content-type", "application/json")
            .header("accept", "application/json, text/event-stream")
            .body(body.to_string());
    }

    match req.send() {
        Ok(resp) => {
            let status = resp.status().as_u16();
            let mut hdr_lines = Vec::new();
            for (k, v) in resp.headers() {
                if let Ok(vs) = v.to_str() {
                    hdr_lines.push(format!("{}: {}", k.as_str(), vs));
                }
            }
            hdr_lines.sort();
            let headers_text = hdr_lines.join("\n");
            let mut buf = Vec::new();
            let mut limited = resp.take(MAX_PROBE_RESPONSE_BYTES as u64);
            let _ = limited.read_to_end(&mut buf);
            let body = String::from_utf8_lossy(&buf).into_owned();
            let elapsed_ms = start.elapsed().as_millis() as u64;
            HttpProbeOutput {
                status_code: Some(status),
                elapsed_ms,
                body,
                headers_text,
                ok: (200..400).contains(&status),
                error: None,
            }
        }
        Err(e) => HttpProbeOutput {
            status_code: None,
            elapsed_ms: start.elapsed().as_millis() as u64,
            body: String::new(),
            headers_text: String::new(),
            ok: false,
            error: Some(e.to_string()),
        },
    }
}
