// Prompt: prompts/cli/login-pool.prompt.md

//! PDD Cloud Accounts HTTP client, token/endpoint resolution, and machine identity.

use super::classify::normalize_usage_percent_int;
use crate::core::types::{now_epoch_ms, CloudAccountsError};
use pdd_infra::http::{
    collect_structured_transport_signals, diagnose_io_error, diagnose_reqwest_error,
    strip_wrapper_urls, validate_cloud_accounts_endpoint, walk_error_chain,
};
pub use pdd_infra::http::{
    diagnose_cloud_transport_error, CloudTransportDiagnosis, CloudTransportErrorKind,
};
use pdd_infra::redact::{
    known_secret_values, redact_secrets, remember_secret, remember_secrets_from_json,
};
use pdd_infra::subprocess::{lookup_env_var, run_direct_command};
use percent_encoding::{utf8_percent_encode, AsciiSet, NON_ALPHANUMERIC};

const URI_COMPONENT_SET: &AsciiSet = &NON_ALPHANUMERIC
    .remove(b'-')
    .remove(b'_')
    .remove(b'.')
    .remove(b'!')
    .remove(b'~')
    .remove(b'*')
    .remove(b'\'')
    .remove(b'(')
    .remove(b')');
use flate2::read::MultiGzDecoder;
use reqwest::header::CONTENT_ENCODING;
use reqwest::Method;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{self, Read};
use std::path::Path;
use std::sync::{Mutex, OnceLock};
use std::time::Duration;

pub const DEFAULT_CLOUD_URL: &str = "https://accounts.promptdriven.ai";
pub const MAX_CLOUD_RESPONSE_BYTES: usize = 4 * 1024 * 1024;

fn non_blank_env<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    lookup_env_var(env, key)
}

/// Resolves the raw trimmed Cloud Accounts base URL using blank-safe precedence:
/// `PDD_ACCOUNTS_URL`, else `PDD_CLOUD_URL`, else `DEFAULT_CLOUD_URL`.
pub fn resolve_cloud_accounts_raw_url(env: &BTreeMap<String, String>) -> String {
    non_blank_env(env, "PDD_ACCOUNTS_URL")
        .or_else(|| non_blank_env(env, "PDD_CLOUD_URL"))
        .unwrap_or(DEFAULT_CLOUD_URL)
        .to_string()
}

pub fn resolve_cloud_accounts_endpoint(
    env: &BTreeMap<String, String>,
) -> Result<String, CloudAccountsError> {
    let raw = resolve_cloud_accounts_raw_url(env);
    validate_cloud_accounts_endpoint(&raw)
        .map(|ep| ep.request_url)
        .map_err(|reason| {
            CloudAccountsError::new(
                format!("Invalid Cloud Accounts URL ({reason})."),
                "invalid_endpoint",
            )
        })
}

fn system_hostname() -> String {
    #[cfg(unix)]
    {
        let mut buf = [0 as libc::c_char; 256];
        let rc = unsafe { libc::gethostname(buf.as_mut_ptr(), buf.len()) };
        if rc == 0 {
            buf[buf.len() - 1] = 0;
            if let Ok(s) = unsafe { std::ffi::CStr::from_ptr(buf.as_ptr()) }.to_str() {
                if !s.is_empty() {
                    return s.to_string();
                }
            }
        }
    }
    #[cfg(not(unix))]
    {
        if let Ok(name) = std::env::var("COMPUTERNAME").or_else(|_| std::env::var("HOSTNAME")) {
            if !name.trim().is_empty() {
                return name.trim().to_string();
            }
        }
    }
    "local".to_string()
}

pub struct MachineIdentity {
    machine_id: String,
    machine_label: String,
}

impl MachineIdentity {
    pub(in crate::cloud) fn machine_id(&self) -> &str {
        &self.machine_id
    }

    pub fn machine_label(&self) -> &str {
        &self.machine_label
    }
}

pub fn resolve_machine_identity(
    env: &BTreeMap<String, String>,
    hostname_override: Option<&str>,
) -> MachineIdentity {
    let raw_host = hostname_override
        .map(String::from)
        .unwrap_or_else(system_hostname);
    let clean = |value: &str| -> String {
        let s: String = value
            .chars()
            .map(|c| {
                let code = c as u32;
                if (0x21..=0x7e).contains(&code) {
                    c
                } else {
                    '-'
                }
            })
            .take(80)
            .collect();
        if s.is_empty() {
            "local".to_string()
        } else {
            s
        }
    };
    let id_src = env
        .get("PDD_MACHINE_ID")
        .filter(|s| !s.is_empty())
        .map(String::as_str)
        .unwrap_or(&raw_host);
    let label_src = env
        .get("PDD_MACHINE_LABEL")
        .filter(|s| !s.is_empty())
        .map(String::as_str)
        .unwrap_or(&raw_host);
    MachineIdentity {
        machine_id: clean(id_src),
        machine_label: clean(label_src),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::cloud) enum CloudTokenSource {
    EnvVar(&'static str),
    Override,
    GhAuth,
}

pub(in crate::cloud) struct ResolvedCloudToken {
    pub token: String,
    pub source: CloudTokenSource,
    pub from_cache: bool,
}

type GhTokenCacheKey = (String, String, String, String, String);

fn gh_token_cache() -> &'static Mutex<BTreeMap<GhTokenCacheKey, String>> {
    static CACHE: OnceLock<Mutex<BTreeMap<GhTokenCacheKey, String>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(BTreeMap::new()))
}

fn gh_token_cache_key(env: &BTreeMap<String, String>) -> GhTokenCacheKey {
    let get = |k: &str| env.get(k).cloned().unwrap_or_default();
    (
        get("PATH"),
        get("HOME"),
        get("XDG_CONFIG_HOME"),
        get("GH_CONFIG_DIR"),
        get("GH_HOST"),
    )
}

fn read_cached_gh_auth_token(env: &BTreeMap<String, String>) -> Option<String> {
    let key = gh_token_cache_key(env);
    gh_token_cache()
        .lock()
        .ok()
        .and_then(|guard| guard.get(&key).cloned())
}

fn store_cached_gh_auth_token(env: &BTreeMap<String, String>, token: &str) {
    let key = gh_token_cache_key(env);
    if let Ok(mut guard) = gh_token_cache().lock() {
        guard.insert(key, token.to_string());
    }
}

pub(in crate::cloud) fn invalidate_cached_gh_auth_token(env: &BTreeMap<String, String>) {
    let key = gh_token_cache_key(env);
    if let Ok(mut guard) = gh_token_cache().lock() {
        guard.remove(&key);
    }
}

fn fetch_fresh_gh_auth_token(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> Option<String> {
    let args = vec!["auth".to_string(), "token".to_string()];
    let mut gh_env = env.clone();
    crate::core::types::remove_herdr_pane_env(&mut gh_env);
    let res = run_direct_command("gh", &args, cwd, &gh_env, timeout_ms.min(10_000));
    if res.spawn_error().is_none() && res.exit_code() == Some(0) {
        let tok = res.stdout().trim();
        if !tok.is_empty() {
            remember_secret(tok);
            return Some(tok.to_string());
        }
    }
    None
}

fn format_unauthorized_hint(source: CloudTokenSource) -> String {
    match source {
        CloudTokenSource::GhAuth => {
            "Your gh auth token was rejected (401). Run: gh auth refresh -h github.com (or gh auth login)."
                .to_string()
        }
        CloudTokenSource::EnvVar(var_name) => format!(
            "Token from {var_name} was rejected (401). Update or unset {var_name}, or run: gh auth login."
        ),
        CloudTokenSource::Override => {
            "The supplied token was rejected (401). Check your token or run: gh auth login."
                .to_string()
        }
    }
}

pub(in crate::cloud) fn resolve_cloud_accounts_token(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
    token_override: Option<&str>,
) -> Result<ResolvedCloudToken, CloudAccountsError> {
    for key in [
        "PDD_TOKEN",
        "PDD_ACCOUNTS_TOKEN",
        "GH_TOKEN",
        "GITHUB_TOKEN",
    ] {
        if let Some(val) = env.get(key).map(|s| s.trim()).filter(|s| !s.is_empty()) {
            remember_secret(val);
            return Ok(ResolvedCloudToken {
                token: val.to_string(),
                source: CloudTokenSource::EnvVar(key),
                from_cache: false,
            });
        }
    }
    if let Some(tok) = token_override.map(str::trim).filter(|s| !s.is_empty()) {
        remember_secret(tok);
        return Ok(ResolvedCloudToken {
            token: tok.to_string(),
            source: CloudTokenSource::Override,
            from_cache: false,
        });
    }
    if let Some(cached) = read_cached_gh_auth_token(env) {
        remember_secret(&cached);
        return Ok(ResolvedCloudToken {
            token: cached,
            source: CloudTokenSource::GhAuth,
            from_cache: true,
        });
    }
    if let Some(tok) = fetch_fresh_gh_auth_token(cwd, env, timeout_ms) {
        store_cached_gh_auth_token(env, &tok);
        return Ok(ResolvedCloudToken {
            token: tok,
            source: CloudTokenSource::GhAuth,
            from_cache: false,
        });
    }
    Err(CloudAccountsError::new(
        "Sign in with gh auth login or set PDD_TOKEN before using Cloud Accounts.",
        "missing_auth_token",
    ))
}

pub(crate) fn remember_agy_bundle_secrets(bundle: &Value) {
    let mut view = bundle.clone();
    if let Some(fields) = view.as_object_mut() {
        fields.remove("id_token_email");
        if let Some(token) = fields.get_mut("token").and_then(Value::as_object_mut) {
            token.remove("token_type");
        }
    }
    remember_secrets_from_json(&view);
}

fn remember_lease_secrets(payload: &Value) {
    remember_secrets_from_json(payload);
    if let Some(lease) = payload.get("lease").and_then(Value::as_object) {
        for key in [
            "claude_oauth_token",
            "codex_gateway_token",
            "agy_gateway_token",
            "gateway_bearer_token",
        ] {
            if let Some(s) = lease.get(key).and_then(Value::as_str) {
                if !s.is_empty() {
                    remember_secret(s);
                }
            }
        }
        if let Some(tokens) = lease
            .get("codex_auth_json")
            .and_then(|v| v.get("tokens"))
            .and_then(Value::as_object)
        {
            for val in tokens.values() {
                if let Some(s) = val.as_str() {
                    if s.len() >= 8 {
                        remember_secret(s);
                    }
                }
            }
        }
    }
}

fn extract_cloud_error_info(
    parsed: Option<&Value>,
    status: u16,
) -> (String, String, Option<Value>) {
    let Some(obj) = parsed.and_then(Value::as_object) else {
        return (
            format!("http_{status}"),
            format!("HTTP {status}"),
            parsed.cloned(),
        );
    };
    let detail = obj.get("detail");
    let mut code = String::new();
    let mut message = String::new();

    if let Some(d_obj) = detail.and_then(Value::as_object) {
        if let Some(c) = d_obj
            .get("error")
            .and_then(|e| e.get("code").and_then(Value::as_str).or_else(|| e.as_str()))
            .or_else(|| d_obj.get("code").and_then(Value::as_str))
        {
            code = c.to_string();
        }
        if let Some(m) = d_obj.get("message").and_then(Value::as_str).or_else(|| {
            d_obj.get("error").and_then(|e| {
                e.get("message")
                    .and_then(Value::as_str)
                    .or_else(|| e.as_str())
            })
        }) {
            message = m.to_string();
        }
    } else if let Some(d_str) = detail.and_then(Value::as_str).map(str::trim) {
        if !d_str.is_empty() {
            message = d_str.to_string();
        }
    } else if let Some(d_arr) = detail.and_then(Value::as_array) {
        let msgs: Vec<&str> = d_arr
            .iter()
            .filter_map(|item| item.get("msg").and_then(Value::as_str))
            .filter(|s| !s.is_empty())
            .collect();
        if !msgs.is_empty() {
            code = "validation_error".to_string();
            message = msgs.join("; ");
        }
    }

    if code.is_empty() {
        if let Some(c) = obj
            .get("error")
            .and_then(|e| e.get("code").and_then(Value::as_str).or_else(|| e.as_str()))
            .or_else(|| obj.get("code").and_then(Value::as_str))
        {
            code = c.to_string();
        }
    }
    if message.is_empty() {
        if let Some(m) = obj
            .get("error")
            .and_then(|e| e.get("message").and_then(Value::as_str))
            .or_else(|| obj.get("message").and_then(Value::as_str))
            .or_else(|| obj.get("error").and_then(Value::as_str))
        {
            message = m.to_string();
        }
    }

    let merged_payload = if let Some(d_obj) = detail.and_then(Value::as_object) {
        let mut merged = obj.clone();
        for (k, v) in d_obj {
            merged.insert(k.clone(), v.clone());
        }
        Some(Value::Object(merged))
    } else {
        parsed.cloned()
    };

    (
        if code.is_empty() {
            format!("http_{status}")
        } else {
            code
        },
        if message.is_empty() {
            format!("HTTP {status}")
        } else {
            message
        },
        merged_payload,
    )
}

/// One retry rule for idempotent calls (see `prompts/cli/login-pool.prompt.md`);
/// `test/fixtures/cloud-retry-cases.json` holds the cases shared with the JS client.
/// `failure` is `Some("timeout")` or `Some("network")` when no HTTP reply arrived.
pub fn should_retry_cloud_failure(
    method: &str,
    path: &str,
    status: Option<u16>,
    body: Option<&Value>,
    failure: Option<&str>,
) -> bool {
    let is_read = method.eq_ignore_ascii_case("GET");
    let pathname = path.split('?').next().unwrap_or(path);
    // A repeated lease issues a new lease, so retry it only when the server says it issued none.
    if !is_read && !(method.eq_ignore_ascii_case("POST") && pathname == "/v1/accounts/lease") {
        return false;
    }
    match (failure, status) {
        (Some("timeout") | Some("network"), _) => is_read,
        (_, Some(503)) => true,
        (_, Some(500)) => body.is_some_and(|b| {
            b.get("retryable") == Some(&Value::Bool(true))
                || b.pointer("/detail/retryable") == Some(&Value::Bool(true))
        }),
        (_, Some(502 | 504)) => is_read,
        _ => false,
    }
}

/// Wait before a retry: none after a timeout, else `Retry-After` seconds (capped at 2 s,
/// 250 ms when missing or not a number) plus `jitter_ms`.
pub fn cloud_retry_delay_ms(
    retry_after: Option<&str>,
    failure: Option<&str>,
    jitter_ms: u64,
) -> u64 {
    if failure == Some("timeout") {
        return 0;
    }
    let base = retry_after
        .map(str::trim)
        .filter(|t| !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()))
        .map_or(250, |t| {
            t.parse::<u64>()
                .map_or(2_000, |secs| secs.saturating_mul(1_000).min(2_000))
        });
    base + jitter_ms
}

fn random_jitter_ms() -> u64 {
    use std::hash::{BuildHasher, Hasher};
    let mut hasher = std::collections::hash_map::RandomState::new().build_hasher();
    hasher.write_u128(now_epoch_ms() as u128);
    hasher.finish() % 251
}

pub struct CloudRequestOptions<'a> {
    pub body: Option<&'a Value>,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub timeout_ms: i64,
    pub max_retries: Option<usize>,
    pub deadline_ms: Option<i64>,
}

pub fn cloud_accounts_request(
    method: &str,
    path: &str,
    opts: &CloudRequestOptions<'_>,
) -> Result<Value, CloudAccountsError> {
    cloud_accounts_request_with_status_and_headers(method, path, opts, &[]).map(|(_, body)| body)
}

pub fn cloud_accounts_request_with_headers(
    method: &str,
    path: &str,
    opts: &CloudRequestOptions<'_>,
    extra_headers: &[(&str, &str)],
) -> Result<Value, CloudAccountsError> {
    cloud_accounts_request_with_status_and_headers(method, path, opts, extra_headers)
        .map(|(_, body)| body)
}

enum BoundedReadError {
    TooLarge,
    Io(io::Error),
}

enum CloudBodyReadError {
    TooLarge,
    GzipDecode(String),
    Decode(String),
    Transport(io::Error),
}

fn read_bounded_bytes<R: Read>(
    reader: &mut R,
    max_bytes: usize,
) -> Result<Vec<u8>, BoundedReadError> {
    let limit = max_bytes.saturating_add(1);
    let mut out = Vec::new();
    let mut chunk = [0u8; 16 * 1024];
    loop {
        let remaining = limit.saturating_sub(out.len());
        if remaining == 0 {
            return Err(BoundedReadError::TooLarge);
        }
        let to_read = chunk.len().min(remaining);
        match reader.read(&mut chunk[..to_read]) {
            Ok(0) => return Ok(out),
            Ok(n) => {
                out.extend_from_slice(&chunk[..n]);
                if out.len() > max_bytes {
                    return Err(BoundedReadError::TooLarge);
                }
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(BoundedReadError::Io(err)),
        }
    }
}

struct TransportCaptureReader<'a, R> {
    inner: &'a mut R,
    transport_error: &'a mut Option<io::Error>,
}

impl<R: Read> Read for TransportCaptureReader<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self.inner.read(buf) {
            Ok(n) => Ok(n),
            Err(err) if err.kind() == io::ErrorKind::Interrupted => Err(err),
            Err(err) => {
                let kind = err.kind();
                let msg = err.to_string();
                if self.transport_error.is_none() {
                    *self.transport_error = Some(err);
                }
                Err(io::Error::new(kind, msg))
            }
        }
    }
}

fn is_timeout_io_error(err: &io::Error, request_url: &str) -> bool {
    if err.kind() == io::ErrorKind::TimedOut || collect_structured_transport_signals(err).is_timeout
    {
        return true;
    }
    let mut found = false;
    walk_error_chain(err, |e| {
        if found {
            return;
        }
        let stripped = strip_wrapper_urls(&e.to_string(), request_url);
        let lower = stripped.to_ascii_lowercase();
        if lower.contains("timed out")
            || lower.contains("timeout")
            || lower.contains("deadline has elapsed")
        {
            found = true;
        }
    });
    found
}

fn is_decode_io_error(err: &io::Error, request_url: &str) -> bool {
    let mut has_transport_cause = matches!(
        err.kind(),
        io::ErrorKind::ConnectionReset
            | io::ErrorKind::ConnectionAborted
            | io::ErrorKind::BrokenPipe
            | io::ErrorKind::TimedOut
    );
    let mut found_decode = matches!(
        err.kind(),
        io::ErrorKind::InvalidData | io::ErrorKind::UnexpectedEof
    );
    walk_error_chain(err, |e| {
        if e.downcast_ref::<hyper::Error>().is_some() {
            has_transport_cause = true;
        }
        if let Some(io_e) = e.downcast_ref::<io::Error>() {
            if matches!(
                io_e.kind(),
                io::ErrorKind::ConnectionReset
                    | io::ErrorKind::ConnectionAborted
                    | io::ErrorKind::BrokenPipe
                    | io::ErrorKind::TimedOut
            ) {
                has_transport_cause = true;
            }
            if matches!(
                io_e.kind(),
                io::ErrorKind::InvalidData | io::ErrorKind::UnexpectedEof
            ) {
                found_decode = true;
            }
        }
        if let Some(req_err) = e.downcast_ref::<reqwest::Error>() {
            if req_err.is_decode() {
                found_decode = true;
            }
        }
        let stripped = strip_wrapper_urls(&e.to_string(), request_url);
        let lower = stripped.to_ascii_lowercase();
        if lower.contains("incomplete message")
            || lower.contains("connection closed before message completed")
            || lower.contains("end of file before message length reached")
        {
            has_transport_cause = true;
        }
        if lower.contains("gzip")
            || lower.contains("deflate")
            || lower.contains("corrupt")
            || lower.contains("invalid header")
            || lower.contains("decompress")
            || lower.contains("unexpected end of file")
        {
            found_decode = true;
        }
    });
    found_decode && !has_transport_cause
}

fn read_bounded_cloud_response_text(
    resp: &mut reqwest::blocking::Response,
    request_url: &str,
) -> Result<String, CloudBodyReadError> {
    let manual_gzip = resp
        .headers()
        .get(CONTENT_ENCODING)
        .and_then(|v| v.to_str().ok())
        .map(|v| v.trim().to_ascii_lowercase())
        .is_some_and(|enc| enc == "gzip" || enc == "x-gzip");

    let mut captured_transport: Option<io::Error> = None;
    let raw_bytes = if manual_gzip {
        let capture = TransportCaptureReader {
            inner: resp,
            transport_error: &mut captured_transport,
        };
        let mut decoder = MultiGzDecoder::new(capture);
        read_bounded_bytes(&mut decoder, MAX_CLOUD_RESPONSE_BYTES)
    } else {
        read_bounded_bytes(resp, MAX_CLOUD_RESPONSE_BYTES)
    };

    let bytes = match raw_bytes {
        Ok(b) => b,
        Err(BoundedReadError::TooLarge) => return Err(CloudBodyReadError::TooLarge),
        Err(BoundedReadError::Io(err)) => {
            if let Some(transport_err) = captured_transport {
                return Err(CloudBodyReadError::Transport(transport_err));
            }
            if is_timeout_io_error(&err, request_url) {
                return Err(CloudBodyReadError::Transport(err));
            }
            if manual_gzip {
                return Err(CloudBodyReadError::GzipDecode(err.to_string()));
            }
            if is_decode_io_error(&err, request_url) {
                return Err(CloudBodyReadError::GzipDecode(err.to_string()));
            }
            return Err(CloudBodyReadError::Transport(err));
        }
    };

    String::from_utf8(bytes).map_err(|err| CloudBodyReadError::Decode(err.to_string()))
}

pub(crate) fn cloud_accounts_request_with_status(
    method: &str,
    path: &str,
    opts: &CloudRequestOptions<'_>,
) -> Result<(u16, Value), CloudAccountsError> {
    cloud_accounts_request_with_status_and_headers(method, path, opts, &[])
}

fn cloud_accounts_request_with_status_and_headers(
    method: &str,
    path: &str,
    opts: &CloudRequestOptions<'_>,
    extra_headers: &[(&str, &str)],
) -> Result<(u16, Value), CloudAccountsError> {
    let upper_method = method.to_ascii_uppercase();
    let normalized_path = if path.starts_with('/') {
        path.to_string()
    } else {
        format!("/{path}")
    };
    let pathname_only = normalized_path
        .split('?')
        .next()
        .unwrap_or(&normalized_path);
    let is_idempotent_retryable =
        upper_method == "GET" || (upper_method == "POST" && pathname_only == "/v1/accounts/lease");
    let retries = opts
        .max_retries
        .unwrap_or(if is_idempotent_retryable { 1 } else { 0 })
        .min(1);

    let total_limit = if opts.timeout_ms > 0 {
        opts.timeout_ms
    } else {
        20_000
    };
    let effective_deadline = opts
        .deadline_ms
        .unwrap_or_else(|| now_epoch_ms() + total_limit);

    let base_url = resolve_cloud_accounts_endpoint(opts.env)?;
    let env_secrets = known_secret_values(opts.env, &[]);
    let token_budget = effective_deadline - now_epoch_ms();
    if token_budget <= 0 {
        let diag = diagnose_cloud_transport_error(&base_url, &[], true, &env_secrets);
        return Err(CloudAccountsError::from_transport_diagnosis(diag));
    }
    let mut resolved_token =
        resolve_cloud_accounts_token(opts.cwd, opts.env, (token_budget as u64).min(10_000), None)?;
    let mut refreshed_gh_token_once = false;
    let identity = resolve_machine_identity(opts.env, None);

    if let Some(body) = opts.body {
        // The imported agy account email can also be the public account label.
        if normalized_path == "/v1/accounts" && body["provider"] == "agy" {
            remember_agy_bundle_secrets(&body["bundle"]);
        } else {
            remember_secrets_from_json(body);
        }
    }
    let serialized_body = opts
        .body
        .map(serde_json::to_string)
        .transpose()
        .map_err(|e| CloudAccountsError::new(format!("Serialize error: {e}"), "serialize_error"))?;

    let req_method = Method::from_bytes(upper_method.as_bytes()).map_err(|_| {
        CloudAccountsError::new(
            format!("Invalid HTTP method: {upper_method}"),
            "invalid_method",
        )
    })?;
    let full_url = format!("{base_url}{normalized_path}");
    let client = pdd_infra::http::shared_cloud_client().map_err(|e| {
        CloudAccountsError::new(format!("HTTP client error: {e}"), "fetch_unavailable")
    })?;

    let timeout_retryable =
        should_retry_cloud_failure(&upper_method, &normalized_path, None, None, Some("timeout"));
    let mut attempt = 0usize;
    while attempt <= retries {
        let mut req_secrets = env_secrets.clone();
        if !resolved_token.token.is_empty() {
            req_secrets.push(resolved_token.token.clone());
        }
        let remaining_ms = effective_deadline - now_epoch_ms();
        if remaining_ms <= 0 {
            let diag = diagnose_cloud_transport_error(&full_url, &[], true, &req_secrets);
            return Err(CloudAccountsError::from_transport_diagnosis(diag));
        }
        const MIN_RETRY_REMAINING_MS: i64 = 1_000;
        // Reserve time for a second attempt only when a timeout would be retried (GET) AND
        // splitting 65% still leaves at least MIN_RETRY_REMAINING_MS (1,000 ms) for attempt 2.
        let attempt_limit = if attempt < retries && timeout_retryable {
            let split = ((remaining_ms as f64) * 0.65).ceil().max(1.0) as i64;
            if remaining_ms - split >= MIN_RETRY_REMAINING_MS {
                split as u64
            } else {
                remaining_ms.max(1) as u64
            }
        } else {
            remaining_ms.max(1) as u64
        };

        let mut req = client
            .request(req_method.clone(), &full_url)
            .timeout(Duration::from_millis(attempt_limit))
            .header("Authorization", format!("Bearer {}", resolved_token.token))
            .header("X-PDD-Machine-Id", identity.machine_id())
            .header("Accept", "application/json");
        for (hdr_name, hdr_val) in extra_headers {
            req = req.header(*hdr_name, *hdr_val);
        }
        if let Some(ref payload) = serialized_body {
            req = req
                .header("Content-Type", "application/json")
                .body(payload.clone());
        }

        let (status, body, retry_after, failure, error) = match req.send() {
            Ok(mut resp) => {
                let status = resp.status().as_u16();
                if resp.status().is_redirection() {
                    return Err(CloudAccountsError::new(
                        format!("Cloud Accounts {upper_method} {path} failed (HTTP {status})"),
                        "http_error",
                    )
                    .with_status(status));
                }
                let ok = resp.status().is_success();
                let retry_after = resp
                    .headers()
                    .get("retry-after")
                    .and_then(|v| v.to_str().ok())
                    .map(str::to_string);
                match read_bounded_cloud_response_text(&mut resp, &full_url) {
                    Err(CloudBodyReadError::TooLarge) => {
                        return Err(CloudAccountsError::new(
                            "Cloud Accounts response exceeded 4 MiB decoded limit.",
                            "response_too_large",
                        ));
                    }
                    Err(CloudBodyReadError::GzipDecode(detail)) => {
                        let safe_detail = redact_secrets(&detail, &req_secrets);
                        return Err(CloudAccountsError::new(
                            format!(
                                "Cloud Accounts gzip response could not be decoded: {safe_detail}"
                            ),
                            "decode_error",
                        ));
                    }
                    Err(CloudBodyReadError::Decode(detail)) => {
                        let safe_detail = redact_secrets(&detail, &req_secrets);
                        return Err(CloudAccountsError::new(
                            format!("Cloud Accounts response could not be decoded: {safe_detail}"),
                            "decode_error",
                        ));
                    }
                    Err(CloudBodyReadError::Transport(io_err)) => {
                        let diag = diagnose_io_error(&full_url, &io_err, &req_secrets);
                        let retryable = diag.retryable;
                        let error = CloudAccountsError::from_transport_diagnosis(diag);
                        if !retryable {
                            return Err(error);
                        }
                        let failure = if error.code() == "timeout" {
                            "timeout"
                        } else {
                            "network"
                        };
                        (None, None, None, Some(failure), error)
                    }
                    Ok(raw_text) => {
                        let detail = raw_text.trim();
                        let credentials_route_404 = status == 404
                            && upper_method == "POST"
                            && pathname_only.ends_with("/credentials");
                        let parsed: Option<Value> = if detail.is_empty() {
                            None
                        } else {
                            serde_json::from_str(&raw_text).ok().or_else(|| {
                                // Older gateways may return a plain-text 404 for the credentials route.
                                (credentials_route_404
                                    && detail.len() <= 256
                                    && !detail.chars().any(char::is_control))
                                .then(|| json!({"detail": detail}))
                            })
                        };
                        if let Some(ref p) = parsed {
                            remember_lease_secrets(p);
                        }
                        if ok {
                            if !detail.is_empty() && parsed.is_none() {
                                return Err(CloudAccountsError::new(
                                    "Cloud Accounts response contained invalid JSON.",
                                    "decode_error",
                                ));
                            }
                            return Ok((status, parsed.unwrap_or_else(|| json!({}))));
                        }
                        if status == 401 && resolved_token.source == CloudTokenSource::GhAuth {
                            invalidate_cached_gh_auth_token(opts.env);
                            if resolved_token.from_cache && !refreshed_gh_token_once {
                                refreshed_gh_token_once = true;
                                let refresh_budget =
                                    (effective_deadline - now_epoch_ms()).max(0) as u64;
                                if refresh_budget > 0 {
                                    if let Some(fresh) = fetch_fresh_gh_auth_token(
                                        opts.cwd,
                                        opts.env,
                                        refresh_budget.min(10_000),
                                    ) {
                                        if fresh != resolved_token.token {
                                            store_cached_gh_auth_token(opts.env, &fresh);
                                            resolved_token = ResolvedCloudToken {
                                                token: fresh,
                                                source: CloudTokenSource::GhAuth,
                                                from_cache: false,
                                            };
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                        let (code, message, payload) =
                            extract_cloud_error_info(parsed.as_ref(), status);
                        let base_message = format!(
                            "Cloud Accounts {upper_method} {path} failed ({status}): {message}"
                        );
                        let local_401_hint = if status == 401 {
                            Some(format_unauthorized_hint(resolved_token.source))
                        } else {
                            None
                        };
                        let full_message = match local_401_hint.as_deref() {
                            Some(hint) => {
                                format!("{}\n{hint}", redact_secrets(&base_message, &[]))
                            }
                            None => base_message,
                        };
                        let mut error = CloudAccountsError::new(full_message, code)
                            .with_status(status)
                            // Flattening detail can hide conflicting top-level error fields.
                            .with_payload(if credentials_route_404 {
                                parsed.clone()
                            } else {
                                payload
                            });
                        if let Some(hint) = local_401_hint {
                            error = error.with_local_hint(hint);
                        }
                        (Some(status), parsed, retry_after, None, error)
                    }
                }
            }
            Err(err) => {
                let diag = diagnose_reqwest_error(&full_url, &err, &req_secrets);
                let retryable = diag.retryable;
                let error = CloudAccountsError::from_transport_diagnosis(diag);
                if !retryable {
                    return Err(error);
                }
                let failure = if error.code() == "timeout" {
                    "timeout"
                } else {
                    "network"
                };
                (None, None, None, Some(failure), error)
            }
        };
        if attempt >= retries
            || !should_retry_cloud_failure(
                &upper_method,
                &normalized_path,
                status,
                body.as_ref(),
                failure,
            )
        {
            return Err(error);
        }
        let wait_ms = cloud_retry_delay_ms(retry_after.as_deref(), failure, random_jitter_ms());
        // Skip retrying when less than 1,000 ms of the overall deadline remains after any wait.
        if effective_deadline - now_epoch_ms() - (wait_ms as i64) < 1_000 {
            return Err(error);
        }
        if wait_ms > 0 {
            std::thread::sleep(Duration::from_millis(wait_ms));
        }
        attempt += 1;
    }
    let mut final_secrets = env_secrets;
    if !resolved_token.token.is_empty() {
        final_secrets.push(resolved_token.token);
    }
    let diag = diagnose_cloud_transport_error(&full_url, &[], true, &final_secrets);
    Err(CloudAccountsError::from_transport_diagnosis(diag))
}

pub fn encode_path_segment(value: &str) -> String {
    utf8_percent_encode(value, URI_COMPONENT_SET).to_string()
}

pub fn list_cloud_accounts(
    refresh: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: i64,
    max_retries: Option<usize>,
) -> Result<Value, CloudAccountsError> {
    let path = if refresh {
        "/v1/accounts?refresh=true"
    } else {
        "/v1/accounts"
    };
    cloud_accounts_request(
        "GET",
        path,
        &CloudRequestOptions {
            body: None,
            cwd,
            env,
            timeout_ms,
            max_retries,
            deadline_ms: None,
        },
    )
}

pub fn get_cloud_account(
    account_id: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Value, CloudAccountsError> {
    cloud_accounts_request(
        "GET",
        &format!("/v1/accounts/{}", encode_path_segment(account_id)),
        &CloudRequestOptions {
            body: None,
            cwd,
            env,
            timeout_ms: 20_000,
            max_retries: None,
            deadline_ms: None,
        },
    )
}

pub fn set_cloud_account_interpreter(
    account_id: &str,
    enabled: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Value, CloudAccountsError> {
    cloud_accounts_request(
        "POST",
        &format!(
            "/v1/accounts/{}/interpreter",
            encode_path_segment(account_id)
        ),
        &CloudRequestOptions {
            body: Some(&json!({"enabled": enabled})),
            cwd,
            env,
            timeout_ms: 20_000,
            max_retries: None,
            deadline_ms: None,
        },
    )
}

pub fn report_cloud_account_usage(
    account_id: &str,
    report: &Value,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: i64,
) -> Result<Option<Value>, CloudAccountsError> {
    if account_id.is_empty() {
        return Ok(None);
    }
    let body = json!({
        "five_hour_used_percent": normalize_usage_percent_int(report.get("five_hour_used_percent").and_then(Value::as_f64)),
        "five_hour_reset_at": report.get("five_hour_reset_at").and_then(Value::as_str),
        "weekly_used_percent": normalize_usage_percent_int(report.get("weekly_used_percent").and_then(Value::as_f64)),
        "weekly_reset_at": report.get("weekly_reset_at").and_then(Value::as_str),
        "limit_reached": report.get("limit_reached").and_then(Value::as_bool) != Some(false),
    });
    let res = cloud_accounts_request(
        "POST",
        &format!(
            "/v1/accounts/{}/usage-report",
            encode_path_segment(account_id)
        ),
        &CloudRequestOptions {
            body: Some(&body),
            cwd,
            env,
            timeout_ms,
            max_retries: None,
            deadline_ms: None,
        },
    )?;
    Ok(Some(res))
}

pub fn release_cloud_lease(
    lease_id: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: i64,
) -> Result<Option<Value>, CloudAccountsError> {
    let trimmed = lease_id.trim();
    if trimmed.is_empty() {
        return Ok(None);
    }
    let res = cloud_accounts_request(
        "POST",
        &format!(
            "/v1/accounts/leases/{}/release",
            encode_path_segment(trimmed)
        ),
        &CloudRequestOptions {
            body: None,
            cwd,
            env,
            timeout_ms,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )?;
    Ok(Some(res))
}

pub fn heartbeat_cloud_lease(
    lease_id: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: i64,
) -> Result<Option<Value>, CloudAccountsError> {
    let trimmed = lease_id.trim();
    if trimmed.is_empty() {
        return Ok(None);
    }
    let res = cloud_accounts_request(
        "POST",
        &format!(
            "/v1/accounts/leases/{}/heartbeat",
            encode_path_segment(trimmed)
        ),
        &CloudRequestOptions {
            body: None,
            cwd,
            env,
            timeout_ms,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )?;
    Ok(Some(res))
}

pub fn reset_cloud_account_usage(
    account_id: &str,
    credit_id: Option<&str>,
    idempotency_key: Option<&str>,
    dry_run: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: i64,
) -> Result<Value, CloudAccountsError> {
    reset_cloud_account_usage_with_type(
        account_id,
        credit_id,
        None,
        idempotency_key,
        dry_run,
        cwd,
        env,
        timeout_ms,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn reset_cloud_account_usage_with_type(
    account_id: &str,
    credit_id: Option<&str>,
    reset_type: Option<&str>,
    idempotency_key: Option<&str>,
    dry_run: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: i64,
) -> Result<Value, CloudAccountsError> {
    let trimmed = account_id.trim();
    if trimmed.is_empty() {
        return Err(CloudAccountsError::new(
            "Account ID is required to reset usage limits.",
            "invalid_argument",
        ));
    }
    let mut body_map = serde_json::Map::new();
    body_map.insert("dry_run".to_string(), Value::Bool(dry_run));
    if let Some(cid) = credit_id.map(str::trim).filter(|s| !s.is_empty()) {
        body_map.insert("credit_id".to_string(), Value::String(cid.to_string()));
    }
    if let Some(rt) = reset_type.map(str::trim).filter(|s| !s.is_empty()) {
        body_map.insert("reset_type".to_string(), Value::String(rt.to_string()));
    }
    if let Some(ikey) = idempotency_key.map(str::trim).filter(|s| !s.is_empty()) {
        body_map.insert(
            "idempotency_key".to_string(),
            Value::String(ikey.to_string()),
        );
    }
    let body = Value::Object(body_map);
    let effective_timeout = if timeout_ms > 0 { timeout_ms } else { 20_000 };
    cloud_accounts_request(
        "POST",
        &format!("/v1/accounts/{}/reset", encode_path_segment(trimmed)),
        &CloudRequestOptions {
            body: Some(&body),
            cwd,
            env,
            timeout_ms: effective_timeout,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )
}

pub fn update_cloud_account_policy(
    account_id: &str,
    patch: &Value,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: i64,
) -> Result<Value, CloudAccountsError> {
    let trimmed = account_id.trim();
    if trimmed.is_empty() {
        return Err(CloudAccountsError::new(
            "Account ID is required to update account policy.",
            "invalid_argument",
        ));
    }
    let effective_timeout = if timeout_ms > 0 { timeout_ms } else { 20_000 };
    cloud_accounts_request(
        "PATCH",
        &format!("/v1/accounts/{}/policy", encode_path_segment(trimmed)),
        &CloudRequestOptions {
            body: Some(patch),
            cwd,
            env,
            timeout_ms: effective_timeout,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )
}
