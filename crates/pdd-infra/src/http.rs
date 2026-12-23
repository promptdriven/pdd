// Prompt: prompts/cli/login-pool.prompt.md

use std::net::SocketAddr;
use std::time::Duration;

/// Starts a blocking client that leaves redirect responses with the original caller
/// and enables automatic gzip request advertising and transparent decompression.
pub fn no_redirect_client_builder() -> reqwest::blocking::ClientBuilder {
    reqwest::blocking::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .gzip(true)
}

/// Response returned by `forward_pinned_http_request`.
#[derive(Debug, Clone)]
pub struct PinnedHttpResponse {
    pub status: u16,
    pub reason: String,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

/// Forward one HTTP/HTTPS request strictly to an already-validated `resolved_addr`
/// with redirects disabled (`Policy::none()`) and real `rustls` certificate verification
/// on `https` URLs. Never performs a second DNS lookup (eliminating DNS rebinding TOCTOU).
#[allow(clippy::too_many_arguments)]
pub fn forward_pinned_http_request(
    scheme: &str,
    host: &str,
    port: u16,
    resolved_addr: SocketAddr,
    method: &str,
    path: &str,
    headers: &[(String, String)],
    body: &[u8],
    timeout_ms: u64,
) -> Result<PinnedHttpResponse, String> {
    let client = no_redirect_client_builder()
        .no_gzip()
        .no_proxy()
        .resolve(host, resolved_addr)
        .timeout(Duration::from_millis(timeout_ms))
        .build()
        .map_err(|e| format!("Failed to build HTTP client: {e}"))?;

    let req_method = reqwest::Method::from_bytes(method.as_bytes())
        .map_err(|e| format!("Invalid HTTP method: {e}"))?;

    let authority = if (scheme == "https" && port == 443) || (scheme == "http" && port == 80) {
        host.to_string()
    } else {
        format!("{host}:{port}")
    };
    let clean_path = if path.starts_with('/') {
        path.to_string()
    } else {
        format!("/{path}")
    };
    let url = format!("{scheme}://{authority}{clean_path}");

    let mut req = client.request(req_method, &url);
    for (k, v) in headers {
        if k.eq_ignore_ascii_case("host") {
            continue;
        }
        req = req.header(k.as_str(), v.as_str());
    }
    if !body.is_empty() {
        req = req.body(body.to_vec());
    }

    let resp = req
        .send()
        .map_err(|e| format!("Upstream request failed: {e}"))?;
    let status = resp.status();
    let status_code = status.as_u16();
    let reason = status.canonical_reason().unwrap_or("OK").to_string();
    let mut out_headers = Vec::new();
    for (k, v) in resp.headers() {
        if let Ok(val) = v.to_str() {
            out_headers.push((k.as_str().to_string(), val.to_string()));
        }
    }
    let resp_body = resp
        .bytes()
        .map_err(|e| format!("Failed to read upstream body: {e}"))?
        .to_vec();

    Ok(PinnedHttpResponse {
        status: status_code,
        reason,
        headers: out_headers,
        body: resp_body,
    })
}
