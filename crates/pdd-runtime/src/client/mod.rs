//! Pure-Rust Prompt Runtime HTTP/SSE client using `reqwest` (rustls), zero Node.

pub mod archive;
pub mod auth;
pub mod clauses;
pub mod contract_refs;
pub mod js_json;
pub mod refusal;
pub mod saved_evidence;
pub mod state;

pub use refusal::{
    extract_validation_field_summary, is_terminal_job_state, parse_sse_stream,
    parse_sse_stream_with_deadlines, parse_sse_stream_with_idle_timeout,
    refusal_job_from_http_reply, SseEvent,
};

use archive::{build_multipart_blobs, build_multipart_request, CapturedFile};
use auth::{authenticate, runtime_origin, RuntimeIdentity};
use pdd_infra::redact::{cause_text, redact_secrets};
use reqwest::blocking::{Client, Response};
use reqwest::header::{HeaderMap, HeaderValue, ACCEPT, AUTHORIZATION, CONTENT_TYPE};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::BufReader;
use std::sync::Mutex;
use std::time::{Duration, Instant};

const DEFAULT_HTTP_TIMEOUT_SECS: u64 = 90;
const SSE_IDLE_TIMEOUT_SECS: u64 = 45;
const VERSION_TOTAL_DEADLINE_SECS: u64 = 10;
pub const HEADER_PDD_FEATURES: &str = "X-PDD-Features";
pub const PRODUCT_PARTS_FEATURE: &str = "product-parts-v1";
const MIN_RETRY_BACKOFF_MS: u64 = 1_000;
const MAX_RETRY_BACKOFF_MS: u64 = 300_000;

/// Adaptive poll interval ramp (`runtime-stream.mjs:10-16`):
/// `250ms` (< 2s) -> `500ms` (< 6s) -> `1000ms` cap, unless an explicit `poll_ms` override is set.
pub fn adaptive_poll_ms(elapsed_ms: u64, explicit_poll_ms: Option<u64>) -> u64 {
    if let Some(ms) = explicit_poll_ms {
        return ms;
    }
    if elapsed_ms < 2_000 {
        250
    } else if elapsed_ms < 6_000 {
        500
    } else {
        1_000
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub struct WaitRunOptions {
    pub deadline: Option<Instant>,
    pub poll_ms: Option<u64>,
    pub use_wait_prefer: bool,
    pub use_sse_events: bool,
}

#[derive(Debug, Clone)]
pub struct HttpReply {
    status: u16,
    content_type: String,
    retry_after_secs: Option<u64>,
    body_text: String,
    json: Option<Value>,
}

impl HttpReply {
    pub fn status(&self) -> u16 {
        self.status
    }

    pub fn content_type(&self) -> &str {
        &self.content_type
    }

    pub fn retry_after_secs(&self) -> Option<u64> {
        self.retry_after_secs
    }

    pub fn body_text(&self) -> &str {
        &self.body_text
    }

    pub fn json(&self) -> Option<&Value> {
        self.json.as_ref()
    }
}

#[derive(Debug, Clone)]
pub struct RuntimeHttpError {
    exit_code: i32,
    code: String,
    message: String,
    retryable: bool,
    retry_after_ms: Option<u64>,
}

impl RuntimeHttpError {
    pub fn new(exit_code: i32, code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            exit_code,
            code: code.into(),
            message: message.into(),
            retryable: false,
            retry_after_ms: None,
        }
    }

    pub fn retryable(
        exit_code: i32,
        code: impl Into<String>,
        message: impl Into<String>,
        retry_after_ms: Option<u64>,
    ) -> Self {
        Self {
            exit_code,
            code: code.into(),
            message: message.into(),
            retryable: true,
            retry_after_ms,
        }
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn is_retryable(&self) -> bool {
        self.retryable
    }

    pub fn retry_after_ms(&self) -> Option<u64> {
        self.retry_after_ms
    }
}

pub struct MultipartJobRequest<'a> {
    pub command: &'a str,
    pub request_id: &'a str,
    pub request_json: &'a Value,
    pub tar_bytes: &'a [u8],
    pub prefer_wait_secs: Option<u64>,
    pub accept_sse: bool,
}

#[derive(Debug, Clone)]
pub struct CapacityInfo {
    pub ok: bool,
    pub maintenance: bool,
    pub maintenance_until: Option<String>,
    pub maintenance_reason: Option<String>,
    pub engine_sha: Option<String>,
    pub features: Vec<String>,
    pub retry_after_secs: Option<u64>,
}

impl CapacityInfo {
    pub fn maintenance_details(&self) -> MaintenanceDetails {
        MaintenanceDetails {
            until: self.maintenance_until.clone(),
            reason: self.maintenance_reason.clone(),
            retry_after_secs: self.retry_after_secs,
        }
    }
}

#[derive(Debug, Clone)]
pub struct MaintenanceDetails {
    pub until: Option<String>,
    pub reason: Option<String>,
    pub retry_after_secs: Option<u64>,
}

impl MaintenanceDetails {
    /// Normalize to `{ "until": ..., "reason": ..., "retry_after": ... }` matching
    /// `@promptdriven/runtime-client@2.0.1` (`normalizeMaintenance` / `maintenanceFromReply`).
    pub fn to_json_value(&self) -> Value {
        let retry_after = self.effective_retry_after_secs();
        let until = self.until.clone().unwrap_or_else(|| {
            (chrono::Utc::now() + chrono::Duration::seconds(retry_after as i64))
                .to_rfc3339_opts(chrono::SecondsFormat::Millis, true)
        });
        serde_json::json!({
            "until": until,
            "reason": self.reason,
            "retry_after": retry_after,
        })
    }

    pub fn effective_retry_after_secs(&self) -> u64 {
        if let Some(secs) = self.retry_after_secs.filter(|&s| s > 0) {
            return secs.min(3600);
        }
        if let Some(until_dt) = self.until.as_deref().and_then(parse_iso_timestamp_utc) {
            let remaining = (until_dt - chrono::Utc::now()).num_seconds();
            if remaining > 0 {
                return (remaining as u64).clamp(5, 3600);
            }
        }
        5
    }
}

pub fn parse_iso_timestamp_utc(raw: &str) -> Option<chrono::DateTime<chrono::Utc>> {
    chrono::DateTime::parse_from_rfc3339(raw.trim())
        .ok()
        .map(|dt| dt.with_timezone(&chrono::Utc))
}

pub fn is_future_iso_timestamp(raw: &str, now: chrono::DateTime<chrono::Utc>) -> bool {
    parse_iso_timestamp_utc(raw).is_some_and(|dt| dt > now)
}

fn json_positive_u64(v: Option<&Value>) -> Option<u64> {
    v.and_then(|val| {
        val.as_u64().or_else(|| {
            val.as_f64()
                .filter(|f| f.is_finite() && *f > 0.0)
                .map(|f| f.ceil() as u64)
        })
    })
    .filter(|&n| n > 0)
}

fn extract_maintenance_fields_from_obj(
    obj: &Map<String, Value>,
    header_retry_after: Option<u64>,
) -> (Option<String>, Option<String>, Option<u64>) {
    let maint_obj = obj.get("maintenance").and_then(Value::as_object);
    let err_details = obj
        .get("error")
        .and_then(|e| e.get("details"))
        .and_then(Value::as_object);

    let until = obj
        .get("maintenance_until")
        .or_else(|| obj.get("until"))
        .or_else(|| maint_obj.and_then(|m| m.get("until")))
        .or_else(|| err_details.and_then(|d| d.get("until")))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| redact_secrets(s, &[]));

    let reason = maint_obj
        .and_then(|m| m.get("reason").or_else(|| m.get("message")))
        .or_else(|| err_details.and_then(|d| d.get("reason").or_else(|| d.get("message"))))
        .or_else(|| obj.get("reason"))
        .or_else(|| obj.get("message"))
        .or_else(|| obj.get("error").and_then(|e| e.get("message")))
        .and_then(Value::as_str)
        .map(|s| redact_secrets(s, &[]).trim().to_string())
        .filter(|s| !s.is_empty());

    let body_retry = json_positive_u64(maint_obj.and_then(|m| {
        m.get("retry_after")
            .or_else(|| m.get("retry_after_seconds"))
    }))
    .or_else(|| {
        json_positive_u64(err_details.and_then(|d| {
            d.get("retry_after")
                .or_else(|| d.get("retry_after_seconds"))
        }))
    })
    .or_else(|| {
        json_positive_u64(
            obj.get("retry_after")
                .or_else(|| obj.get("retry_after_seconds")),
        )
    });

    (until, reason, body_retry.or(header_retry_after))
}

/// Detect mid-run `POST /v1/check|lint|try` HTTP 503 maintenance replies matching
/// `@promptdriven/runtime-client@2.0.1` (`judgePost` lines 2573-2581) without risking
/// double-dispatch when execution accounting is uncertain (`job_created: true` or
/// `dispatch: "unknown"`).
pub fn extract_post_maintenance(reply: &HttpReply) -> Option<MaintenanceDetails> {
    if reply.status != 503 {
        return None;
    }
    if reply.json.is_none() {
        if reply.body_text.contains("The runtime opens soon.") {
            return None;
        }
        return Some(MaintenanceDetails {
            until: None,
            reason: non_html_503_reason(&reply.body_text),
            retry_after_secs: reply.retry_after_secs,
        });
    }
    let obj = reply.json()?.as_object()?;
    if obj.get("job_created").and_then(Value::as_bool) == Some(true)
        || obj.get("dispatch").and_then(Value::as_str) == Some("unknown")
    {
        return None;
    }
    let err_obj = obj.get("error").and_then(Value::as_object);
    let err_code = err_obj
        .and_then(|e| e.get("code"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let err_details = err_obj
        .and_then(|e| e.get("details"))
        .and_then(Value::as_object);
    if err_details
        .and_then(|d| d.get("retryable"))
        .and_then(Value::as_bool)
        == Some(false)
    {
        return None;
    }
    let maint_val = obj.get("maintenance");
    let maint_bool = maint_val.and_then(Value::as_bool) == Some(true);
    let maint_obj = maint_val.and_then(Value::as_object);
    let status_maint = obj.get("status").and_then(Value::as_str) == Some("maintenance");
    let (until, reason, retry_after_secs) =
        extract_maintenance_fields_from_obj(obj, reply.retry_after_secs);
    let now = chrono::Utc::now();
    let until_future = until
        .as_deref()
        .is_some_and(|u| is_future_iso_timestamp(u, now));
    let active_obj = maint_obj.is_some_and(|m| {
        m.get("active").and_then(Value::as_bool) == Some(true)
            || m.get("until")
                .and_then(Value::as_str)
                .is_some_and(|u| is_future_iso_timestamp(u, now))
            || (err_code == "maintenance")
            || status_maint
    });
    if err_code == "maintenance" || maint_bool || active_obj || status_maint || until_future {
        return Some(MaintenanceDetails {
            until,
            reason,
            retry_after_secs,
        });
    }
    None
}

fn non_html_503_reason(body: &str) -> Option<String> {
    let trimmed = body.trim();
    if trimmed.is_empty() || trimmed.starts_with('<') {
        return Some("Service temporarily unavailable (HTTP 503)".to_string());
    }
    let first = trimmed.lines().next().unwrap_or("").trim();
    let clean = redact_secrets(first, &[]);
    if clean.is_empty() {
        Some("Service temporarily unavailable (HTTP 503)".to_string())
    } else {
        Some(clean.chars().take(160).collect())
    }
}

/// Parse `GET /v1/capacity` matching `@promptdriven/runtime-client@2.0.1` (`runtime-client.mjs`
/// lines 1929-1939 and 2514-2516):
/// - Real interpreter returns `HTTP 200 {"maintenance": {"until": "<future ISO>", "reason": "...", "retry_after": ...}}`.
/// - Also supports `maintenance: true`, `maintenance.active: true`, JSON 503 maintenance, and non-JSON 503 maintenance.
pub fn parse_capacity_reply(
    reply: &HttpReply,
    login: &str,
    now: chrono::DateTime<chrono::Utc>,
) -> Result<Option<CapacityInfo>, RuntimeHttpError> {
    if reply.status == 404 || reply.status == 405 {
        return Ok(None);
    }
    if let Some(err) = classify_http_access_error(reply.status, reply.json(), login) {
        return Err(err);
    }
    let Some(obj) = reply.json().and_then(Value::as_object) else {
        if reply.status == 503 {
            if reply.body_text.contains("The runtime opens soon.") {
                return Err(RuntimeHttpError::new(
                    5,
                    "blocked",
                    "The runtime opens soon.",
                ));
            }
            return Ok(Some(CapacityInfo {
                ok: false,
                maintenance: true,
                maintenance_until: None,
                maintenance_reason: non_html_503_reason(&reply.body_text),
                engine_sha: None,
                features: Vec::new(),
                retry_after_secs: reply.retry_after_secs,
            }));
        }
        return Ok(None);
    };
    let features = obj
        .get("features")
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .filter_map(Value::as_str)
                .map(String::from)
                .collect()
        })
        .unwrap_or_default();
    let maint_obj = obj.get("maintenance").and_then(Value::as_object);
    let (maintenance_until, maintenance_reason, retry_after_secs) =
        extract_maintenance_fields_from_obj(obj, reply.retry_after_secs);
    let until_is_future = maintenance_until
        .as_deref()
        .is_some_and(|u| is_future_iso_timestamp(u, now));
    let explicit_bool_maint = obj.get("maintenance").and_then(Value::as_bool) == Some(true);
    let explicit_obj_active =
        maint_obj.and_then(|m| m.get("active").and_then(Value::as_bool)) == Some(true);
    let err_code = obj
        .get("error")
        .and_then(|e| e.get("code"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let status_is_maint = obj.get("status").and_then(Value::as_str) == Some("maintenance");
    let status_503_maint = reply.status == 503
        && (err_code == "maintenance"
            || status_is_maint
            || explicit_bool_maint
            || explicit_obj_active
            || maint_obj.is_some()
            || until_is_future
            || err_code.is_empty());
    let maintenance =
        explicit_bool_maint || explicit_obj_active || until_is_future || status_503_maint;
    let ok = if maintenance {
        false
    } else {
        obj.get("ok")
            .and_then(Value::as_bool)
            .unwrap_or(reply.status == 200)
    };
    Ok(Some(CapacityInfo {
        ok,
        maintenance,
        maintenance_until,
        maintenance_reason,
        engine_sha: obj
            .get("engine_sha")
            .and_then(Value::as_str)
            .map(String::from),
        features,
        retry_after_secs,
    }))
}

#[derive(Debug, Clone)]
pub struct HealthStatus {
    pub ok: bool,
    pub origin: String,
    pub authenticated: bool,
    pub login: Option<String>,
    pub engine_sha: Option<String>,
    pub error: Option<String>,
}

pub fn capacity_has_feature(cap: Option<&CapacityInfo>, feature: &str) -> bool {
    cap.is_some_and(|c| c.features.iter().any(|f| f == feature))
}

/// Engine SHA pinned by `@promptdriven/runtime-client@2.0.0` local checks.
pub const ENGINE_SHA: &str = "eae2202a68d00ab762fcbbf1eba0d8607a132a15";

pub fn same_engine_sha(sha: &str) -> bool {
    let trimmed = sha.trim();
    if !(7..=40).contains(&trimmed.len()) || !trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
        return false;
    }
    ENGINE_SHA.starts_with(&trimmed.to_ascii_lowercase())
}

pub fn engine_mismatch_warning(sha: &str) -> Option<String> {
    let trimmed = sha.trim();
    if trimmed.is_empty() || same_engine_sha(trimmed) {
        return None;
    }
    let cleaned: String = trimmed
        .chars()
        .filter(|c| !c.is_control())
        .take(12)
        .collect();
    if cleaned.is_empty() {
        return None;
    }
    Some(format!(
        "Warning: the interpreter engine is {cleaned}, but pdd's local checks copy engine {}. The engine stays the judge.",
        &ENGINE_SHA[..12]
    ))
}

pub fn append_source_provenance(
    req_body: &mut Map<String, Value>,
    cap: Option<&CapacityInfo>,
    captured: &archive::CapturedSource,
) {
    if !capacity_has_feature(cap, "source-provenance") {
        return;
    }
    if let Some(commit) = captured.source_commit() {
        req_body.insert(
            "source_commit".to_string(),
            Value::String(commit.to_string()),
        );
        req_body.insert(
            "source_dirty".to_string(),
            Value::Bool(captured.source_dirty()),
        );
        if captured.source_dirty() {
            req_body.insert(
                "dirty_files".to_string(),
                Value::Array(
                    captured
                        .dirty_files()
                        .iter()
                        .cloned()
                        .map(Value::String)
                        .collect(),
                ),
            );
        }
    }
}

pub fn extract_try_session_id(doc: &Value, fallback_request_id: Option<&str>) -> Option<String> {
    let res = doc.get("result");
    let candidates = [
        res.and_then(|r| r.get("session")).and_then(|s| s.get("id")),
        doc.get("session").and_then(|s| s.get("id")),
        res.and_then(|r| r.get("try_id")),
        doc.get("try_id"),
        res.and_then(|r| r.get("session_id")),
        doc.get("session_id"),
        res.and_then(|r| r.get("id")),
        doc.get("id"),
        doc.get("requestId"),
    ];
    for cand in candidates.into_iter().flatten() {
        if let Some(s) = cand.as_str().map(str::trim).filter(|s| !s.is_empty()) {
            return Some(s.to_string());
        }
    }
    if let Some(fid) = fallback_request_id.filter(|s| !s.is_empty()) {
        if doc.get("state").and_then(Value::as_str) == Some("passed") {
            return Some(fid.to_string());
        }
    }
    None
}

fn job_identity_conflicts(doc: &Value, request_id: &str, expected_command: Option<&str>) -> bool {
    if let Some(rid) = doc.get("requestId").and_then(Value::as_str) {
        if !rid.is_empty() && rid != request_id {
            return true;
        }
    }
    if let Some(id) = doc.get("id").and_then(Value::as_str) {
        if !id.is_empty() && id != request_id && doc.get("requestId").is_some() {
            return true;
        }
    }
    if let Some(exp_cmd) = expected_command {
        if let Some(cmd) = doc.get("command").and_then(Value::as_str) {
            if !cmd.is_empty() && cmd != exp_cmd {
                return true;
            }
        }
    }
    false
}

fn is_valid_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn classify_http_access_error(
    status: u16,
    body: Option<&Value>,
    login: &str,
) -> Option<RuntimeHttpError> {
    let err_obj = body
        .and_then(|v| v.get("error"))
        .and_then(Value::as_object)
        .or_else(|| body.and_then(Value::as_object));
    let code = err_obj
        .and_then(|o| o.get("code"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let server_msg = err_obj
        .and_then(|o| o.get("message"))
        .and_then(Value::as_str)
        .map(|s| redact_secrets(s, &[]))
        .unwrap_or_default();

    if status == 426 || code == "client-too-old" || code == "update-required" {
        let detail = if server_msg.is_empty() {
            "Run `pdd upgrade` to update pdd.".to_string()
        } else {
            server_msg
        };
        return Some(RuntimeHttpError::new(
            5,
            "client-too-old",
            format!("Please update pdd: {detail}"),
        ));
    }
    if code == "not-invited" {
        return Some(RuntimeHttpError::new(
            5,
            "not-invited",
            format!(
                "Your GitHub login {login} is not on the PDD interpreter invite list yet. Ask the PDD team to add you."
            ),
        ));
    }
    if code == "no-cloud-access" || code == "signup-required" {
        let msg = if server_msg.is_empty() {
            "Sign up for PDD Cloud at https://promptdriven.ai/login.".to_string()
        } else {
            server_msg
        };
        return Some(RuntimeHttpError::new(5, code, msg));
    }
    if code == "cloud-check-failed" || code == "access-check-unavailable" {
        return Some(RuntimeHttpError::new(
            5,
            code,
            "PDD Cloud could not confirm your access. Try again in a minute.",
        ));
    }
    if status == 401 {
        return Some(RuntimeHttpError::new(
            5,
            "unauthorized",
            "GitHub sign-in was rejected by the PDD interpreter. Run `gh auth login` and try again.",
        ));
    }
    if status == 403 {
        let msg = if server_msg.is_empty() {
            format!(
                "Your GitHub login {login} does not have access to the PDD interpreter. Visit https://promptdriven.ai/login."
            )
        } else {
            server_msg
        };
        return Some(RuntimeHttpError::new(5, "forbidden", msg));
    }
    None
}

/// Serialize large POST request bodies per `RuntimeClient` so concurrent multi-row uploads do
/// not divide one client uplink across streams (`@promptdriven/runtime-client@1.2.3` PR #164).
pub const LARGE_POST_BYTES: usize = 256 * 1024;

pub struct RuntimeClient {
    origin: String,
    identity: RuntimeIdentity,
    client: Client,
    stream_client: Client,
    uploaded_sources: Mutex<HashSet<String>>,
    source_upload_disabled: Mutex<bool>,
    synced_trees: Mutex<HashMap<String, String>>,
    blob_sync_disabled: Mutex<bool>,
    large_post_lock: Mutex<()>,
}

impl RuntimeClient {
    pub fn from_env(env: &BTreeMap<String, String>) -> Result<Self, RuntimeHttpError> {
        let origin =
            runtime_origin(env).map_err(|msg| RuntimeHttpError::new(2, "invalid-origin", msg))?;
        let identity = authenticate(env)
            .map_err(|e| RuntimeHttpError::new(e.exit_code(), "auth-required", e.message()))?;
        Self::new(
            origin,
            identity,
            Duration::from_secs(DEFAULT_HTTP_TIMEOUT_SECS),
        )
    }

    pub fn new(
        origin: String,
        identity: RuntimeIdentity,
        timeout: Duration,
    ) -> Result<Self, RuntimeHttpError> {
        let client = Client::builder()
            .timeout(timeout)
            .redirect(reqwest::redirect::Policy::none())
            .build()
            .map_err(|e| {
                RuntimeHttpError::new(
                    5,
                    "http-client-init",
                    format!(
                        "Failed to initialize HTTP client: {}",
                        cause_text(&e.to_string(), &[])
                    ),
                )
            })?;
        let stream_client = Client::builder()
            .connect_timeout(Duration::from_secs(30))
            .redirect(reqwest::redirect::Policy::none())
            .build()
            .map_err(|e| {
                RuntimeHttpError::new(
                    5,
                    "http-client-init",
                    format!(
                        "Failed to initialize streaming HTTP client: {}",
                        cause_text(&e.to_string(), &[])
                    ),
                )
            })?;
        Ok(Self {
            origin,
            identity,
            client,
            stream_client,
            uploaded_sources: Mutex::new(HashSet::new()),
            source_upload_disabled: Mutex::new(false),
            synced_trees: Mutex::new(HashMap::new()),
            blob_sync_disabled: Mutex::new(false),
            large_post_lock: Mutex::new(()),
        })
    }

    pub fn origin(&self) -> &str {
        &self.origin
    }

    /// Serialize outgoing POST bodies at or above `LARGE_POST_BYTES` per client (`withLargePostSlot` parity).
    pub fn with_large_post_slot<T, F: FnOnce() -> T>(&self, payload_bytes: usize, work: F) -> T {
        if payload_bytes < LARGE_POST_BYTES {
            return work();
        }
        let _guard = self
            .large_post_lock
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        work()
    }

    pub fn login(&self) -> &str {
        self.identity.login()
    }

    pub fn bearer_token(&self) -> &str {
        self.identity.token()
    }

    pub fn identity(&self) -> &RuntimeIdentity {
        &self.identity
    }

    fn base_headers(&self, accept_sse: bool) -> HeaderMap {
        let mut headers = HeaderMap::new();
        if let Ok(v) = HeaderValue::from_str(&format!("Bearer {}", self.identity.token())) {
            headers.insert(AUTHORIZATION, v);
        }
        let accept = if accept_sse {
            "text/event-stream, application/json"
        } else {
            "application/json"
        };
        if let Ok(v) = HeaderValue::from_str(accept) {
            headers.insert(ACCEPT, v);
        }
        headers
    }

    fn apply_prefer_wait(headers: &mut HeaderMap, prefer_wait_secs: Option<u64>) {
        if let Some(secs) = prefer_wait_secs.filter(|&s| s > 0) {
            let clamped = secs.min(60);
            if let Ok(v) = HeaderValue::from_str(&format!("respond-async, wait={clamped}")) {
                headers.insert("prefer", v);
            }
        }
    }

    fn read_response<F>(resp: Response, on_sse: F) -> Result<HttpReply, RuntimeHttpError>
    where
        F: FnMut(&SseEvent),
    {
        Self::read_response_with_deadline(resp, None, on_sse)
    }

    fn read_response_with_deadline<F>(
        resp: Response,
        overall_deadline: Option<Instant>,
        mut on_sse: F,
    ) -> Result<HttpReply, RuntimeHttpError>
    where
        F: FnMut(&SseEvent),
    {
        let status = resp.status().as_u16();
        let content_type = resp
            .headers()
            .get(CONTENT_TYPE)
            .and_then(|v| v.to_str().ok())
            .unwrap_or("")
            .to_string();
        let retry_after_secs = resp
            .headers()
            .get("retry-after")
            .and_then(|v| v.to_str().ok())
            .and_then(|s| s.trim().parse::<u64>().ok());

        if content_type
            .to_ascii_lowercase()
            .starts_with("text/event-stream")
        {
            let reader = BufReader::new(resp);
            let final_json = parse_sse_stream_with_deadlines(
                reader,
                Duration::from_secs(SSE_IDLE_TIMEOUT_SECS),
                overall_deadline,
                &mut on_sse,
            )
            .map_err(|msg| {
                RuntimeHttpError::retryable(3, "sse-error", msg, Some(MIN_RETRY_BACKOFF_MS))
            })?;
            let body_text = final_json
                .as_ref()
                .and_then(|v| serde_json::to_string(v).ok())
                .unwrap_or_default();
            return Ok(HttpReply {
                status,
                content_type,
                retry_after_secs,
                body_text,
                json: final_json,
            });
        }

        let body_text = resp.text().map_err(|e| {
            RuntimeHttpError::retryable(
                3,
                "transport-read",
                format!(
                    "Failed to read interpreter response: {}",
                    cause_text(&e.to_string(), &[])
                ),
                Some(MIN_RETRY_BACKOFF_MS),
            )
        })?;
        let json = serde_json::from_str::<Value>(&body_text).ok();
        Ok(HttpReply {
            status,
            content_type,
            retry_after_secs,
            body_text,
            json,
        })
    }

    pub fn get_version(&self) -> Result<HttpReply, RuntimeHttpError> {
        self.get_version_with_total_deadline(Duration::from_secs(VERSION_TOTAL_DEADLINE_SECS))
    }

    /// Enforce ONE single wall-clock total deadline across TCP connect + response headers +
    /// full body read (`test/interpreter-version.test.mjs:117`, R-14).
    pub fn get_version_with_total_deadline(
        &self,
        total_timeout: Duration,
    ) -> Result<HttpReply, RuntimeHttpError> {
        self.get_version_with_features(Some(PRODUCT_PARTS_FEATURE), total_timeout)
    }

    /// Fetch `GET /v1/version` advertising optional `X-PDD-Features` capability header
    /// (matching `@promptdriven/runtime-client@2.0.0` `runtime-client.mjs:8197`).
    pub fn get_version_with_features(
        &self,
        features: Option<&str>,
        total_timeout: Duration,
    ) -> Result<HttpReply, RuntimeHttpError> {
        let url = format!("{}/v1/version", self.origin);
        let mut headers = self.base_headers(false);
        if let Some(feat) = features.map(str::trim).filter(|f| !f.is_empty()) {
            if let (Ok(name), Ok(val)) = (
                reqwest::header::HeaderName::from_bytes(HEADER_PDD_FEATURES.as_bytes()),
                HeaderValue::from_str(feat),
            ) {
                headers.insert(name, val);
            }
        }
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let res = Client::builder()
                .redirect(reqwest::redirect::Policy::none())
                .timeout(total_timeout)
                .connect_timeout(total_timeout)
                .build()
                .map_err(|e| {
                    RuntimeHttpError::new(
                        5,
                        "client-build-error",
                        format!("Failed to build HTTP client: {e}"),
                    )
                })
                .and_then(|c| {
                    let resp = c.get(&url).headers(headers).send().map_err(|e| {
                        RuntimeHttpError::retryable(
                            5,
                            "transport-error",
                            format!(
                                "Could not reach interpreter: {}",
                                cause_text(&e.to_string(), &[])
                            ),
                            Some(MIN_RETRY_BACKOFF_MS),
                        )
                    })?;
                    Self::read_response(resp, |_| {})
                });
            let _ = tx.send(res);
        });
        match rx.recv_timeout(total_timeout) {
            Ok(res) => res,
            Err(_) => Err(RuntimeHttpError::retryable(
                5,
                "timeout",
                format!(
                    "Interpreter version check timed out after {}s.",
                    total_timeout.as_secs().max(1)
                ),
                Some(MIN_RETRY_BACKOFF_MS),
            )),
        }
    }

    /// Verify interpreter advertises `product-parts-v1` on `GET /v1/version` before uploading
    /// whole-product Simulator payloads (`runtime-client.mjs:8197-8203`).
    pub fn check_product_parts_support(&self) -> Result<(), (i32, String)> {
        let reply = self
            .get_version_with_features(
                Some(PRODUCT_PARTS_FEATURE),
                Duration::from_secs(VERSION_TOTAL_DEADLINE_SECS),
            )
            .map_err(|e| (5, e.message().to_string()))?;
        if let Some(err) =
            classify_http_access_error(reply.status, reply.json(), self.identity.login())
        {
            return Err((5, err.message().to_string()));
        }
        if reply.status != 200 {
            return Err((
                5,
                format!(
                    "Product support could not be read (HTTP {}). Nothing was uploaded.",
                    reply.status
                ),
            ));
        }
        let supported = reply
            .json()
            .and_then(|v| v.get("features"))
            .and_then(Value::as_array)
            .is_some_and(|arr| {
                arr.iter()
                    .any(|f| f.as_str() == Some(PRODUCT_PARTS_FEATURE))
            });
        if !supported {
            return Err((
                5,
                "This interpreter needs an upgrade for whole-product Simulator support (product-parts-v1). Nothing was uploaded."
                    .to_string(),
            ));
        }
        Ok(())
    }

    pub fn check_capacity(&self) -> Result<Option<CapacityInfo>, RuntimeHttpError> {
        let url = format!("{}/v1/capacity", self.origin);
        let resp = match self
            .client
            .get(&url)
            .headers(self.base_headers(false))
            .send()
        {
            Ok(r) => r,
            Err(_) => return Ok(None),
        };
        let reply = Self::read_response(resp, |_| {})?;
        parse_capacity_reply(&reply, self.identity.login(), chrono::Utc::now())
    }

    pub fn upload_source(&self, sha256_hex: &str, tar_bytes: &[u8]) -> bool {
        if tar_bytes.is_empty() || !is_valid_sha256_hex(sha256_hex) {
            return false;
        }
        if self
            .source_upload_disabled
            .lock()
            .map(|g| *g)
            .unwrap_or(false)
        {
            return false;
        }
        if self
            .uploaded_sources
            .lock()
            .map(|g| g.contains(sha256_hex))
            .unwrap_or(false)
        {
            return true;
        }
        let url = format!("{}/v1/sources", self.origin);
        let mut headers = self.base_headers(false);
        headers.insert(CONTENT_TYPE, HeaderValue::from_static("application/x-tar"));
        if let Ok(v) = HeaderValue::from_str(sha256_hex) {
            headers.insert("x-source-sha256", v);
        }
        let Ok(resp) = self
            .client
            .post(&url)
            .headers(headers)
            .body(tar_bytes.to_vec())
            .send()
        else {
            return false;
        };
        let Ok(reply) = Self::read_response(resp, |_| {}) else {
            return false;
        };
        if reply.status == 200
            && reply
                .json()
                .and_then(|v| v.get("source_sha256"))
                .and_then(Value::as_str)
                == Some(sha256_hex)
        {
            if let Ok(mut g) = self.uploaded_sources.lock() {
                g.insert(sha256_hex.to_string());
            }
            return true;
        }
        if matches!(reply.status, 404 | 405 | 415 | 501) {
            if let Ok(mut g) = self.source_upload_disabled.lock() {
                *g = true;
            }
        }
        false
    }

    pub fn post_multipart_job<F>(
        &self,
        req: &MultipartJobRequest<'_>,
        on_sse: F,
    ) -> Result<HttpReply, RuntimeHttpError>
    where
        F: FnMut(&SseEvent),
    {
        self.post_job_dedup(req, false, true, on_sse)
    }

    /// Synchronize a file tree + missing blobs via `@promptdriven/runtime-client@1.2.2`
    /// `blob-sync-v1` (`POST /v1/trees` + `POST /v1/blobs`).
    pub fn sync_tree(&self, sha256_hex: &str, sources: &[CapturedFile]) -> Option<String> {
        if sources.is_empty() || !is_valid_sha256_hex(sha256_hex) {
            return None;
        }
        if self.blob_sync_disabled.lock().map(|g| *g).unwrap_or(false) {
            return None;
        }
        if let Some(cached) = self
            .synced_trees
            .lock()
            .ok()
            .and_then(|g| g.get(sha256_hex).cloned())
        {
            return Some(cached);
        }

        let mut sorted: Vec<&CapturedFile> = sources.iter().collect();
        sorted.sort_by(|a, b| a.path().cmp(b.path()));
        let mut files_map = Map::new();
        let mut blobs_by_sha: HashMap<String, &[u8]> = HashMap::new();
        for f in sorted {
            let mut meta = Map::new();
            meta.insert("sha256".to_string(), Value::String(f.sha256().to_string()));
            meta.insert("mode".to_string(), Value::String("0600".to_string()));
            meta.insert("bytes".to_string(), Value::Number((f.size() as u64).into()));
            files_map.insert(f.path().to_string(), Value::Object(meta));
            blobs_by_sha
                .entry(f.sha256().to_string())
                .or_insert_with(|| f.bytes());
        }

        let tree_body = serde_json::json!({
            "files": Value::Object(files_map),
            "source_sha256": sha256_hex,
        });
        let trees_url = format!("{}/v1/trees", self.origin);
        let mut headers = self.base_headers(false);
        headers.insert(CONTENT_TYPE, HeaderValue::from_static("application/json"));
        let Ok(resp) = self
            .client
            .post(&trees_url)
            .headers(headers)
            .json(&tree_body)
            .send()
        else {
            return None;
        };
        let Ok(tree_reply) = Self::read_response(resp, |_| {}) else {
            return None;
        };
        if matches!(tree_reply.status, 404 | 405 | 415 | 501) {
            if let Ok(mut g) = self.blob_sync_disabled.lock() {
                *g = true;
            }
            return None;
        }
        let tree_sha = if tree_reply.status == 200 {
            tree_reply
                .json()
                .and_then(|v| v.get("tree_sha256"))
                .and_then(Value::as_str)
                .filter(|s| is_valid_sha256_hex(s))
                .map(String::from)
        } else {
            None
        }?;

        let missing: Vec<String> = tree_reply
            .json()
            .and_then(|v| v.get("missing_blobs"))
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(|v| v.as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default();

        let blobs_url = format!("{}/v1/blobs", self.origin);
        if missing.len() == 1 {
            let digest = &missing[0];
            let buf = *blobs_by_sha.get(digest)?;
            let mut bheaders = self.base_headers(false);
            bheaders.insert(
                CONTENT_TYPE,
                HeaderValue::from_static("application/octet-stream"),
            );
            if let Ok(v) = HeaderValue::from_str(digest) {
                bheaders.insert("x-blob-sha256", v);
            }
            let Ok(bresp) = self
                .client
                .post(&blobs_url)
                .headers(bheaders)
                .body(buf.to_vec())
                .send()
            else {
                return None;
            };
            let Ok(breply) = Self::read_response(bresp, |_| {}) else {
                return None;
            };
            if matches!(breply.status, 404 | 405 | 415 | 501) {
                if let Ok(mut g) = self.blob_sync_disabled.lock() {
                    *g = true;
                }
                return None;
            }
            if breply.status != 200
                || breply
                    .json()
                    .and_then(|v| v.get("sha256"))
                    .and_then(Value::as_str)
                    != Some(digest.as_str())
            {
                return None;
            }
        } else if missing.len() > 1 {
            const MAX_BATCH_BYTES: usize = 8 * 1024 * 1024;
            const MAX_BATCH_COUNT: usize = 512;
            let mut batch: Vec<(&str, &[u8])> = Vec::new();
            let mut batch_bytes = 0usize;
            let flush = |items: &mut Vec<(&str, &[u8])>, bytes_acc: &mut usize| -> bool {
                if items.is_empty() {
                    return true;
                }
                let expected_count = items.len() as u64;
                let (ct, body) = build_multipart_blobs(items);
                items.clear();
                *bytes_acc = 0;
                let mut bheaders = self.base_headers(false);
                if let Ok(v) = HeaderValue::from_str(&ct) {
                    bheaders.insert(CONTENT_TYPE, v);
                }
                let Ok(bresp) = self
                    .client
                    .post(&blobs_url)
                    .headers(bheaders)
                    .body(body)
                    .send()
                else {
                    return false;
                };
                let Ok(breply) = Self::read_response(bresp, |_| {}) else {
                    return false;
                };
                if matches!(breply.status, 404 | 405 | 415 | 501) {
                    if let Ok(mut g) = self.blob_sync_disabled.lock() {
                        *g = true;
                    }
                    return false;
                }
                breply.status == 200
                    && breply
                        .json()
                        .and_then(|v| v.get("count"))
                        .and_then(Value::as_u64)
                        == Some(expected_count)
            };
            for digest in &missing {
                let buf = *blobs_by_sha.get(digest)?;
                if !batch.is_empty()
                    && (batch_bytes + buf.len() > MAX_BATCH_BYTES || batch.len() >= MAX_BATCH_COUNT)
                    && !flush(&mut batch, &mut batch_bytes)
                {
                    return None;
                }
                batch.push((digest.as_str(), buf));
                batch_bytes += buf.len();
            }
            if !flush(&mut batch, &mut batch_bytes) {
                return None;
            }
        }

        if let Ok(mut g) = self.synced_trees.lock() {
            g.insert(sha256_hex.to_string(), tree_sha.clone());
        }
        Some(tree_sha)
    }

    pub fn post_job_dedup<F>(
        &self,
        req: &MultipartJobRequest<'_>,
        dedup: bool,
        inline_first: bool,
        on_sse: F,
    ) -> Result<HttpReply, RuntimeHttpError>
    where
        F: FnMut(&SseEvent),
    {
        self.post_job_synced(req, None, dedup, inline_first, on_sse)
    }

    /// Post a runtime job using `blob-sync-v1` (when `blob_sync_sources` is provided and supported),
    /// falling back cleanly to `source-upload-v1` or inline multipart TAR.
    pub fn post_job_synced<F>(
        &self,
        req: &MultipartJobRequest<'_>,
        blob_sync_sources: Option<&[CapturedFile]>,
        dedup: bool,
        inline_first: bool,
        mut on_sse: F,
    ) -> Result<HttpReply, RuntimeHttpError>
    where
        F: FnMut(&SseEvent),
    {
        if let Some(sources) = blob_sync_sources {
            let blob_disabled = self.blob_sync_disabled.lock().map(|g| *g).unwrap_or(false);
            let sha_opt = req
                .request_json
                .get("source_sha256")
                .and_then(Value::as_str)
                .filter(|s| !sources.is_empty() && is_valid_sha256_hex(s));
            if !blob_disabled {
                if let Some(sha_hex) = sha_opt {
                    let send_via_tree =
                        |tree_sha: &str, cb: &mut F| -> Result<HttpReply, RuntimeHttpError> {
                            let mut body_obj =
                                req.request_json.as_object().cloned().unwrap_or_default();
                            body_obj.insert(
                                "tree_sha256".to_string(),
                                Value::String(tree_sha.to_string()),
                            );
                            let url = format!("{}/v1/{}", self.origin, req.command);
                            let mut headers = self.base_headers(req.accept_sse);
                            headers
                                .insert(CONTENT_TYPE, HeaderValue::from_static("application/json"));
                            Self::apply_prefer_wait(&mut headers, req.prefer_wait_secs);
                            let payload_bytes =
                                serde_json::to_vec(&Value::Object(body_obj)).unwrap_or_default();
                            let resp = self
                                .with_large_post_slot(payload_bytes.len(), || {
                                    self.client
                                        .post(&url)
                                        .headers(headers)
                                        .body(payload_bytes)
                                        .send()
                                })
                                .map_err(|e| {
                                    RuntimeHttpError::retryable(
                                        3,
                                        "transport-error",
                                        format!(
                                            "Connection failed while sending {}: {}",
                                            req.command,
                                            cause_text(&e.to_string(), &[])
                                        ),
                                        Some(MIN_RETRY_BACKOFF_MS),
                                    )
                                })?;
                            let reply = Self::read_response(resp, cb)?;
                            if let Some(err) = classify_http_access_error(
                                reply.status,
                                reply.json(),
                                self.identity.login(),
                            ) {
                                return Err(err);
                            }
                            Ok(reply)
                        };

                    if let Some(first_tree) = self.sync_tree(sha_hex, sources) {
                        let mut reply = send_via_tree(&first_tree, &mut on_sse)?;
                        let extract_code = |r: &HttpReply| -> String {
                            r.json()
                                .and_then(|v| {
                                    v.get("error")
                                        .and_then(|e| e.get("code"))
                                        .or_else(|| v.get("code"))
                                        .and_then(Value::as_str)
                                })
                                .unwrap_or("")
                                .to_string()
                        };
                        let is_safe_fallback = |r: &HttpReply| -> bool {
                            r.json()
                                .and_then(|v| v.get("job_created").and_then(Value::as_bool))
                                != Some(true)
                                && r.json()
                                    .and_then(|v| v.get("dispatch").and_then(Value::as_str))
                                    != Some("unknown")
                        };
                        let mut code = extract_code(&reply);
                        let mut fallback_to_inline = false;
                        if is_safe_fallback(&reply)
                            && matches!(reply.status, 404 | 409 | 422)
                            && code == "source-not-found"
                        {
                            if let Ok(mut g) = self.synced_trees.lock() {
                                g.remove(sha_hex);
                            }
                            if let Some(retry_tree) = self.sync_tree(sha_hex, sources) {
                                reply = send_via_tree(&retry_tree, &mut on_sse)?;
                                code = extract_code(&reply);
                                if is_safe_fallback(&reply)
                                    && matches!(reply.status, 404 | 409 | 422)
                                    && code == "source-not-found"
                                {
                                    if let Ok(mut g) = self.synced_trees.lock() {
                                        g.remove(sha_hex);
                                    }
                                    fallback_to_inline = true;
                                }
                            } else {
                                fallback_to_inline = true;
                            }
                        } else if is_safe_fallback(&reply)
                            && ((reply.status == 415 && code == "unsupported-content-type")
                                || (reply.status == 400
                                    && code == "invalid-request"
                                    && reply
                                        .json()
                                        .and_then(|v| v.get("error"))
                                        .and_then(|e| e.get("details"))
                                        .and_then(|d| d.get("field"))
                                        .and_then(Value::as_str)
                                        == Some("tree_sha256")))
                        {
                            if let Ok(mut g) = self.blob_sync_disabled.lock() {
                                *g = true;
                            }
                            if let Ok(mut g) = self.synced_trees.lock() {
                                g.remove(sha_hex);
                            }
                            fallback_to_inline = true;
                        }
                        if !fallback_to_inline {
                            return Ok(reply);
                        }
                    }
                }
            }
        }
        let sha = req
            .request_json
            .get("source_sha256")
            .and_then(Value::as_str)
            .filter(|s| dedup && !req.tar_bytes.is_empty() && is_valid_sha256_hex(s));
        let disabled = self
            .source_upload_disabled
            .lock()
            .map(|g| *g)
            .unwrap_or(false);
        let already_uploaded = sha
            .and_then(|s| self.uploaded_sources.lock().ok().map(|g| g.contains(s)))
            .unwrap_or(false);

        let try_json_dedup = match sha {
            Some(s) if !disabled => {
                if already_uploaded {
                    true
                } else if inline_first {
                    false
                } else {
                    self.upload_source(s, req.tar_bytes)
                }
            }
            _ => false,
        };

        if try_json_dedup {
            let url = format!("{}/v1/{}", self.origin, req.command);
            let mut headers = self.base_headers(req.accept_sse);
            headers.insert(CONTENT_TYPE, HeaderValue::from_static("application/json"));
            Self::apply_prefer_wait(&mut headers, req.prefer_wait_secs);
            let payload_bytes = serde_json::to_vec(req.request_json).unwrap_or_default();
            let resp = self
                .with_large_post_slot(payload_bytes.len(), || {
                    self.client
                        .post(&url)
                        .headers(headers)
                        .body(payload_bytes)
                        .send()
                })
                .map_err(|e| {
                    RuntimeHttpError::retryable(
                        3,
                        "transport-error",
                        format!(
                            "Connection failed while sending {}: {}",
                            req.command,
                            cause_text(&e.to_string(), &[])
                        ),
                        Some(MIN_RETRY_BACKOFF_MS),
                    )
                })?;
            let reply = Self::read_response(resp, &mut on_sse)?;
            if let Some(err) =
                classify_http_access_error(reply.status, reply.json(), self.identity.login())
            {
                return Err(err);
            }
            let err_code = reply
                .json()
                .and_then(|v| {
                    v.get("error")
                        .and_then(|e| e.get("code"))
                        .or_else(|| v.get("code"))
                        .and_then(Value::as_str)
                })
                .unwrap_or("");
            let safe_fallback = reply
                .json()
                .and_then(|v| v.get("job_created").and_then(Value::as_bool))
                != Some(true)
                && reply
                    .json()
                    .and_then(|v| v.get("dispatch").and_then(Value::as_str))
                    != Some("unknown");
            if safe_fallback
                && matches!(reply.status, 404 | 409 | 422)
                && err_code == "source-not-found"
            {
                if let (Some(s), Ok(mut g)) = (sha, self.uploaded_sources.lock()) {
                    g.remove(s);
                }
            } else if safe_fallback && reply.status == 415 && err_code == "unsupported-content-type"
            {
                if let Ok(mut g) = self.source_upload_disabled.lock() {
                    *g = true;
                }
                if let (Some(s), Ok(mut g)) = (sha, self.uploaded_sources.lock()) {
                    g.remove(s);
                }
            } else {
                return Ok(reply);
            }
        }

        let url = format!("{}/v1/{}", self.origin, req.command);
        let (ct, body) = build_multipart_request(req.request_json, req.tar_bytes);
        let mut headers = self.base_headers(req.accept_sse);
        if let Ok(v) = HeaderValue::from_str(&ct) {
            headers.insert(CONTENT_TYPE, v);
        }
        Self::apply_prefer_wait(&mut headers, req.prefer_wait_secs);
        let body_len = body.len();
        let resp = self
            .with_large_post_slot(body_len, || {
                self.client.post(&url).headers(headers).body(body).send()
            })
            .map_err(|e| {
                RuntimeHttpError::retryable(
                    3,
                    "transport-error",
                    format!(
                        "Connection failed while sending {}: {}",
                        req.command,
                        cause_text(&e.to_string(), &[])
                    ),
                    Some(MIN_RETRY_BACKOFF_MS),
                )
            })?;
        let reply = Self::read_response(resp, on_sse)?;
        if let Some(err) =
            classify_http_access_error(reply.status, reply.json(), self.identity.login())
        {
            return Err(err);
        }
        if let Some(s) = sha {
            if matches!(reply.status, 200 | 202) {
                if let Ok(mut g) = self.uploaded_sources.lock() {
                    g.insert(s.to_string());
                }
            }
        }
        Ok(reply)
    }

    pub fn poll_run<F>(
        &self,
        request_id: &str,
        prefer_wait_secs: Option<u64>,
        accept_sse: bool,
        on_sse: F,
    ) -> Result<HttpReply, RuntimeHttpError>
    where
        F: FnMut(&SseEvent),
    {
        self.poll_run_at(request_id, false, prefer_wait_secs, accept_sse, on_sse)
    }

    pub fn poll_run_at<F>(
        &self,
        request_id: &str,
        use_events_path: bool,
        prefer_wait_secs: Option<u64>,
        accept_sse: bool,
        on_sse: F,
    ) -> Result<HttpReply, RuntimeHttpError>
    where
        F: FnMut(&SseEvent),
    {
        self.poll_run_at_with_deadline(
            request_id,
            use_events_path,
            prefer_wait_secs,
            accept_sse,
            None,
            on_sse,
        )
    }

    pub fn poll_run_at_with_deadline<F>(
        &self,
        request_id: &str,
        use_events_path: bool,
        prefer_wait_secs: Option<u64>,
        accept_sse: bool,
        deadline: Option<Instant>,
        on_sse: F,
    ) -> Result<HttpReply, RuntimeHttpError>
    where
        F: FnMut(&SseEvent),
    {
        let url = if use_events_path {
            format!("{}/v1/runs/{request_id}/events", self.origin)
        } else {
            format!("{}/v1/runs/{request_id}", self.origin)
        };
        let mut headers = self.base_headers(accept_sse);
        Self::apply_prefer_wait(&mut headers, prefer_wait_secs);
        let http_client = if use_events_path {
            &self.stream_client
        } else {
            &self.client
        };
        let resp = http_client.get(&url).headers(headers).send().map_err(|e| {
            RuntimeHttpError::retryable(
                3,
                "transport-error",
                format!(
                    "Failed to read run {request_id}: {}",
                    cause_text(&e.to_string(), &[])
                ),
                Some(MIN_RETRY_BACKOFF_MS),
            )
        })?;
        let reply = Self::read_response_with_deadline(resp, deadline, on_sse)?;
        if let Some(err) =
            classify_http_access_error(reply.status, reply.json(), self.identity.login())
        {
            return Err(err);
        }
        Ok(reply)
    }

    pub fn wait_for_run<F>(
        &self,
        request_id: &str,
        initial: Option<Value>,
        deadline: Option<Instant>,
        poll_ms: Option<u64>,
        on_progress: F,
    ) -> Result<Value, RuntimeHttpError>
    where
        F: FnMut(&str, Option<&Value>),
    {
        self.wait_for_run_checked(
            request_id,
            None,
            initial,
            deadline,
            poll_ms,
            true,
            false,
            on_progress,
        )
    }

    pub fn wait_for_run_reply<F>(
        &self,
        request_id: &str,
        expected_command: &str,
        initial_reply: &HttpReply,
        opts: WaitRunOptions,
        on_progress: F,
    ) -> Result<Value, RuntimeHttpError>
    where
        F: FnMut(&str, Option<&Value>),
    {
        let WaitRunOptions {
            deadline,
            poll_ms,
            use_wait_prefer,
            use_sse_events,
        } = opts;
        let status = initial_reply.status();
        if matches!(status, 400 | 413 | 415 | 422) {
            return Ok(refusal_job_from_http_reply(
                request_id,
                expected_command,
                initial_reply,
            ));
        }
        if status == 429 || status >= 500 {
            let msg = initial_reply
                .json()
                .and_then(|v| {
                    v.get("error")
                        .and_then(|e| e.get("message"))
                        .or_else(|| v.get("message"))
                        .and_then(Value::as_str)
                })
                .map(|s| redact_secrets(s, &[]))
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| format!("Interpreter returned HTTP {status}."));
            let code = initial_reply
                .json()
                .and_then(|v| {
                    v.get("error")
                        .and_then(|e| e.get("code"))
                        .or_else(|| v.get("code"))
                        .and_then(Value::as_str)
                })
                .unwrap_or(if status == 429 {
                    "server-busy"
                } else {
                    "server-error"
                });
            return Err(RuntimeHttpError::new(
                if status == 429 { 5 } else { 3 },
                code,
                msg,
            ));
        }
        if let Some(doc) = initial_reply.json() {
            if doc
                .get("state")
                .and_then(Value::as_str)
                .is_none_or(str::is_empty)
            {
                if doc.get("error").is_some() {
                    return Ok(refusal_job_from_http_reply(
                        request_id,
                        expected_command,
                        initial_reply,
                    ));
                }
                return Err(RuntimeHttpError::new(
                    3,
                    "invalid-run-response",
                    format!("Interpreter answered {expected_command} without a valid job state."),
                ));
            }
            if job_identity_conflicts(doc, request_id, Some(expected_command)) {
                return Err(RuntimeHttpError::new(
                    3,
                    "job-identity-mismatch",
                    "The interpreter answered with another request ID or command.",
                ));
            }
        }
        self.wait_for_run_checked(
            request_id,
            Some(expected_command),
            initial_reply.json().cloned(),
            deadline,
            poll_ms,
            use_wait_prefer,
            use_sse_events,
            on_progress,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn wait_for_run_checked<F>(
        &self,
        request_id: &str,
        expected_command: Option<&str>,
        initial: Option<Value>,
        deadline: Option<Instant>,
        poll_ms: Option<u64>,
        use_wait_prefer: bool,
        mut use_sse_events: bool,
        mut on_progress: F,
    ) -> Result<Value, RuntimeHttpError>
    where
        F: FnMut(&str, Option<&Value>),
    {
        if let Some(doc) = initial {
            if job_identity_conflicts(&doc, request_id, expected_command) {
                return Err(RuntimeHttpError::new(
                    3,
                    "job-identity-mismatch",
                    "The interpreter answered with another request ID or command.",
                ));
            }
            let st = doc.get("state").and_then(Value::as_str).unwrap_or("");
            if !st.is_empty() && is_terminal_job_state(st) {
                return Ok(doc);
            }
            if st.is_empty() && doc.get("error").is_some() {
                let code = doc
                    .get("error")
                    .and_then(|e| e.get("code"))
                    .and_then(Value::as_str)
                    .unwrap_or("request-refused");
                let msg = doc
                    .get("error")
                    .and_then(|e| e.get("message"))
                    .and_then(Value::as_str)
                    .unwrap_or("Interpreter refused request.");
                return Err(RuntimeHttpError::new(4, code, redact_secrets(msg, &[])));
            }
        }

        let poll_started = Instant::now();
        let mut attempt = 0u32;
        loop {
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    return Err(RuntimeHttpError::new(
                        3,
                        "timeout-flag",
                        format!("Timed out waiting for run {request_id}."),
                    ));
                }
            }

            let wait_secs = if use_wait_prefer {
                deadline
                    .map(|dl| {
                        dl.saturating_duration_since(Instant::now())
                            .as_secs()
                            .clamp(1, 25)
                    })
                    .or(Some(25))
            } else {
                None
            };

            let reply_res = self.poll_run_at_with_deadline(
                request_id,
                use_sse_events,
                wait_secs,
                true,
                deadline,
                |ev| {
                    on_progress(
                        &ev.event,
                        serde_json::from_str::<Value>(&ev.data).ok().as_ref(),
                    );
                },
            );

            match reply_res {
                Ok(reply) => {
                    let status = reply.status();
                    if use_sse_events && matches!(status, 404 | 405 | 501) {
                        use_sse_events = false;
                        continue;
                    }
                    if matches!(status, 400 | 413 | 415 | 422) {
                        return Ok(refusal_job_from_http_reply(
                            request_id,
                            expected_command.unwrap_or("check"),
                            &reply,
                        ));
                    }
                    if status == 404 || status == 410 {
                        return Err(RuntimeHttpError::new(
                            3,
                            if status == 410 {
                                "result-expired"
                            } else {
                                "run-not-found"
                            },
                            format!("Run {request_id} returned HTTP {status}."),
                        ));
                    }
                    if status == 429 || status >= 500 {
                        let wait_ms = compute_backoff_ms(reply.retry_after_secs(), attempt);
                        attempt = attempt.saturating_add(1);
                        sleep_until_deadline(Duration::from_millis(wait_ms), deadline);
                        continue;
                    }
                    if let Some(doc) = reply.json().cloned() {
                        if job_identity_conflicts(&doc, request_id, expected_command) {
                            return Err(RuntimeHttpError::new(
                                3,
                                "job-identity-mismatch",
                                "The interpreter answered with another request ID or command.",
                            ));
                        }
                        let st = doc.get("state").and_then(Value::as_str).unwrap_or("");
                        if st.is_empty() {
                            return Err(RuntimeHttpError::new(
                                3,
                                "invalid-run-response",
                                format!("Run {request_id} returned JSON without a job state."),
                            ));
                        }
                        if is_terminal_job_state(st) {
                            return Ok(doc);
                        }
                        on_progress(st, Some(&doc));
                    } else if reply
                        .content_type()
                        .to_ascii_lowercase()
                        .starts_with("text/event-stream")
                    {
                        // SSE stream closed cleanly (e.g. keepalive-only or early EOF) before
                        // emitting a terminal JSON payload; fall back cleanly to polling.
                        if use_sse_events {
                            use_sse_events = false;
                        }
                    } else {
                        return Err(RuntimeHttpError::new(
                            3,
                            "invalid-run-response",
                            format!("Run {request_id} returned HTTP {status} without JSON."),
                        ));
                    }
                    let sleep_ms = reply
                        .retry_after_secs()
                        .map(|s| (s * 1000).clamp(MIN_RETRY_BACKOFF_MS, MAX_RETRY_BACKOFF_MS))
                        .unwrap_or_else(|| {
                            adaptive_poll_ms(poll_started.elapsed().as_millis() as u64, poll_ms)
                        });
                    sleep_until_deadline(Duration::from_millis(sleep_ms), deadline);
                }
                Err(err) if err.is_retryable() => {
                    if use_sse_events {
                        use_sse_events = false;
                    }
                    let wait_ms = err
                        .retry_after_ms()
                        .unwrap_or_else(|| compute_backoff_ms(None, attempt));
                    attempt = attempt.saturating_add(1);
                    sleep_until_deadline(Duration::from_millis(wait_ms), deadline);
                }
                Err(err) => return Err(err),
            }
        }
    }

    pub fn get_reconciliation(&self, request_id: &str) -> Result<HttpReply, RuntimeHttpError> {
        let url = format!("{}/v1/runs/{request_id}/reconciliation", self.origin);
        let resp = self
            .client
            .get(&url)
            .headers(self.base_headers(false))
            .send()
            .map_err(|e| {
                RuntimeHttpError::new(
                    3,
                    "transport-error",
                    format!(
                        "Failed to read reconciliation for {request_id}: {}",
                        cause_text(&e.to_string(), &[])
                    ),
                )
            })?;
        Self::read_response(resp, |_| {})
    }

    pub fn post_json(
        &self,
        path: &str,
        _request_id: Option<&str>,
        payload: &Value,
    ) -> Result<HttpReply, RuntimeHttpError> {
        self.post_json_with_prefer(path, None, payload)
    }

    pub fn post_json_with_prefer(
        &self,
        path: &str,
        prefer_wait_secs: Option<u64>,
        payload: &Value,
    ) -> Result<HttpReply, RuntimeHttpError> {
        let url = format!("{}{path}", self.origin);
        let mut headers = self.base_headers(false);
        headers.insert(CONTENT_TYPE, HeaderValue::from_static("application/json"));
        Self::apply_prefer_wait(&mut headers, prefer_wait_secs);
        let resp = self
            .client
            .post(&url)
            .headers(headers)
            .json(payload)
            .send()
            .map_err(|e| {
                RuntimeHttpError::retryable(
                    3,
                    "transport-error",
                    format!("POST {path} failed: {}", cause_text(&e.to_string(), &[])),
                    Some(MIN_RETRY_BACKOFF_MS),
                )
            })?;
        let reply = Self::read_response(resp, |_| {})?;
        if let Some(err) =
            classify_http_access_error(reply.status, reply.json(), self.identity.login())
        {
            return Err(err);
        }
        Ok(reply)
    }

    pub fn get_json(
        &self,
        path: &str,
        _request_id: Option<&str>,
    ) -> Result<HttpReply, RuntimeHttpError> {
        let url = format!("{}{path}", self.origin);
        let resp = self
            .client
            .get(&url)
            .headers(self.base_headers(false))
            .send()
            .map_err(|e| {
                RuntimeHttpError::retryable(
                    3,
                    "transport-error",
                    format!("GET {path} failed: {}", cause_text(&e.to_string(), &[])),
                    Some(MIN_RETRY_BACKOFF_MS),
                )
            })?;
        let reply = Self::read_response(resp, |_| {})?;
        if let Some(err) =
            classify_http_access_error(reply.status, reply.json(), self.identity.login())
        {
            return Err(err);
        }
        Ok(reply)
    }

    pub fn delete_path(&self, path: &str, request_id: &str) -> Result<HttpReply, RuntimeHttpError> {
        let url = format!("{}{path}", self.origin);
        let mut headers = self.base_headers(false);
        if let Ok(v) = HeaderValue::from_str(request_id) {
            headers.insert("x-request-id", v);
        }
        let resp = self
            .client
            .delete(&url)
            .headers(headers)
            .send()
            .map_err(|e| {
                RuntimeHttpError::retryable(
                    3,
                    "transport-error",
                    format!("DELETE {path} failed: {}", cause_text(&e.to_string(), &[])),
                    Some(MIN_RETRY_BACKOFF_MS),
                )
            })?;
        let reply = Self::read_response(resp, |_| {})?;
        if let Some(err) =
            classify_http_access_error(reply.status, reply.json(), self.identity.login())
        {
            return Err(err);
        }
        Ok(reply)
    }
}

pub fn check_runtime_health(env: &BTreeMap<String, String>) -> HealthStatus {
    let origin = match runtime_origin(env) {
        Ok(o) => o,
        Err(msg) => {
            return HealthStatus {
                ok: false,
                origin: String::new(),
                authenticated: false,
                login: None,
                engine_sha: None,
                error: Some(msg),
            };
        }
    };
    let identity = match authenticate(env) {
        Ok(id) => id,
        Err(err) => {
            return HealthStatus {
                ok: false,
                origin,
                authenticated: false,
                login: None,
                engine_sha: None,
                error: Some(err.message().to_string()),
            };
        }
    };
    let login = Some(identity.login().to_string());
    let client = match RuntimeClient::new(origin.clone(), identity, Duration::from_secs(10)) {
        Ok(c) => c,
        Err(err) => {
            return HealthStatus {
                ok: false,
                origin,
                authenticated: true,
                login,
                engine_sha: None,
                error: Some(err.message().to_string()),
            };
        }
    };
    match client.get_version() {
        Ok(reply) if reply.status() == 200 => {
            let engine_sha = reply
                .json()
                .and_then(|v| v.get("engine_sha"))
                .and_then(Value::as_str)
                .map(String::from);
            HealthStatus {
                ok: true,
                origin,
                authenticated: true,
                login,
                engine_sha,
                error: None,
            }
        }
        Ok(reply) => HealthStatus {
            ok: false,
            origin,
            authenticated: true,
            login,
            engine_sha: None,
            error: Some(format!("Interpreter returned HTTP {}.", reply.status())),
        },
        Err(err) => HealthStatus {
            ok: false,
            origin,
            authenticated: true,
            login,
            engine_sha: None,
            error: Some(redact_secrets(err.message(), &[])),
        },
    }
}

pub fn compute_backoff_ms(retry_after_secs: Option<u64>, attempt: u32) -> u64 {
    if let Some(secs) = retry_after_secs.filter(|&s| s > 0) {
        return (secs * 1000).clamp(MIN_RETRY_BACKOFF_MS, MAX_RETRY_BACKOFF_MS);
    }
    let exp = MIN_RETRY_BACKOFF_MS.saturating_mul(1u64.checked_shl(attempt.min(5)).unwrap_or(32));
    exp.clamp(MIN_RETRY_BACKOFF_MS, MAX_RETRY_BACKOFF_MS)
}

pub fn sleep_until_deadline(duration: Duration, deadline: Option<Instant>) {
    let actual = match deadline {
        Some(dl) => {
            let rem = dl.saturating_duration_since(Instant::now());
            duration.min(rem)
        }
        None => duration,
    };
    if !actual.is_zero() {
        std::thread::sleep(actual);
    }
}

#[cfg(test)]
mod maintenance_tests {
    use super::*;
    use chrono::TimeZone;

    fn make_reply(
        status: u16,
        body: &str,
        json: Option<Value>,
        retry_after_secs: Option<u64>,
    ) -> HttpReply {
        HttpReply {
            status,
            content_type: if json.is_some() {
                "application/json".to_string()
            } else {
                "text/plain".to_string()
            },
            retry_after_secs,
            body_text: body.to_string(),
            json,
        }
    }

    #[test]
    fn parses_real_interpreter_200_future_until_maintenance() {
        let now = chrono::Utc.with_ymd_and_hms(2026, 12, 2, 16, 0, 0).unwrap();
        let body = serde_json::json!({
            "maintenance": {
                "until": "2026-12-02T16:30:00Z",
                "reason": "Deploying interpreter update",
                "retry_after": 30
            },
            "features": ["lazy-interfaces", "blob-sync-v1"],
            "engine_sha": "abcdef123456"
        });
        let reply = make_reply(200, "", Some(body), None);
        let cap = parse_capacity_reply(&reply, "tester", now)
            .expect("ok")
            .expect("some");
        assert!(cap.maintenance);
        assert!(!cap.ok);
        assert_eq!(
            cap.maintenance_until.as_deref(),
            Some("2026-12-02T16:30:00Z")
        );
        assert_eq!(
            cap.maintenance_reason.as_deref(),
            Some("Deploying interpreter update")
        );
        assert_eq!(cap.retry_after_secs, Some(30));
    }

    #[test]
    fn ignores_past_until_maintenance_on_200() {
        let now = chrono::Utc.with_ymd_and_hms(2026, 12, 2, 16, 0, 0).unwrap();
        let body = serde_json::json!({
            "maintenance": {
                "until": "2026-12-02T15:00:00Z",
                "reason": "Completed deploy"
            },
            "features": ["lazy-interfaces"]
        });
        let reply = make_reply(200, "", Some(body), None);
        let cap = parse_capacity_reply(&reply, "tester", now)
            .expect("ok")
            .expect("some");
        assert!(!cap.maintenance);
        assert!(cap.ok);
    }

    #[test]
    fn detects_non_json_503_as_maintenance_and_gate_text_as_blocked() {
        let now = chrono::Utc.with_ymd_and_hms(2026, 12, 2, 16, 0, 0).unwrap();
        let reply = make_reply(503, "Upstream maintenance in progress", None, Some(15));
        let cap = parse_capacity_reply(&reply, "tester", now)
            .expect("ok")
            .expect("some");
        assert!(cap.maintenance);
        assert!(!cap.ok);
        assert_eq!(cap.retry_after_secs, Some(15));
        assert_eq!(
            cap.maintenance_reason.as_deref(),
            Some("Upstream maintenance in progress")
        );

        let gate = make_reply(503, "The runtime opens soon.", None, None);
        let err = parse_capacity_reply(&gate, "tester", now).unwrap_err();
        assert_eq!(err.exit_code(), 5);
        assert_eq!(err.message(), "The runtime opens soon.");
    }

    #[test]
    fn extract_post_maintenance_handles_503_and_respects_job_created_guard() {
        let safe = make_reply(
            503,
            "",
            Some(serde_json::json!({
                "state": "refused",
                "dispatch": "not_started",
                "job_created": false,
                "error": {
                    "code": "maintenance",
                    "message": "Deploying",
                    "details": {
                        "until": "2099-01-01T00:00:00Z",
                        "reason": "Mid-run deploy",
                        "retry_after": 25
                    }
                }
            })),
            None,
        );
        let details = extract_post_maintenance(&safe).expect("maintenance");
        assert_eq!(details.reason.as_deref(), Some("Mid-run deploy"));
        assert_eq!(details.retry_after_secs, Some(25));

        let unsafe_started = make_reply(
            503,
            "",
            Some(serde_json::json!({
                "job_created": true,
                "error": { "code": "maintenance" }
            })),
            None,
        );
        assert!(extract_post_maintenance(&unsafe_started).is_none());
    }
}
