// Prompt: prompts/cli/pdd-codex.prompt.md

//! Per-session loopback HTTP/1.1 + WebSocket proxy, per-account disk catalog cache,
//! singleflight deduplication, conditional `If-None-Match` -> `304` revalidation,
//! and explicit `PDD_CODEX_ANALYTICS` configuration resolution for `pdd codex`.

use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
use crate::core::toml_codec::parse_codex_toml_quiet;
use crate::core::types::now_epoch_ms;
use crate::wrappers::session::{metadata_uid, read_safe_json_regular_file};
use bytes::Bytes;
use flate2::read::GzDecoder;
use futures_util::StreamExt;
use http_body_util::{combinators::UnsyncBoxBody, BodyDataStream, BodyExt, Full, StreamBody};
use hyper::body::{Body, Frame, Incoming};
use hyper::header::{
    HeaderName, HeaderValue, ACCEPT_ENCODING, AUTHORIZATION, CONNECTION, CONTENT_ENCODING,
    CONTENT_LENGTH, HOST, IF_NONE_MATCH, UPGRADE,
};
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{HeaderMap, Method, Request, Response, StatusCode};
use hyper_util::rt::{TokioIo, TokioTimer};
use pdd_infra::fs_safe::{
    assert_safe_private_dir, current_uid, resolve_pdd_state_base, unlink_quiet,
    write_atomic_private,
};
use pdd_infra::redact::{redact_secrets, remember_secret};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::convert::Infallible;
use std::fs;
use std::io::{self, Read, Write};
use std::net::Ipv4Addr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock};
use std::thread;
use std::time::{Duration, Instant};
use tokio::net::TcpListener;
use tokio::sync::{oneshot, Notify};
use url::Url;
use uuid::Uuid;

pub const MODELS_FRESH_TTL_S: i64 = 300;
pub const PLUGINS_FRESH_TTL_S: i64 = 120;
pub const MAX_ETAG_REVALIDATE_AGE_S: i64 = 86_400;
pub const MAX_CACHE_ENTRY_BYTES: usize = 2 * 1024 * 1024;
pub const MAX_CACHE_ENTRIES: usize = 32;
pub const MAX_CACHE_TOTAL_BYTES: usize = 16 * 1024 * 1024;
const CACHE_EPOCHS_FILE: &str = "epochs.json";
const PROXY_PREFIX_ROOT: &str = "/__pdd_cx/";
const UPSTREAM_CONNECT_TIMEOUT: Duration = Duration::from_secs(15);
const ACCEPT_WARNING_INTERVAL: Duration = Duration::from_secs(5);
const MAX_JSON_INSPECT_DEPTH: usize = 64;

const ANALYTICS_SKIP_GLOBAL_VALUE_FLAGS: &[&str] = &[
    "-m",
    "--model",
    "-C",
    "--cd",
    "-p",
    "--profile",
    "-s",
    "--sandbox",
    "-i",
    "--image",
    "-a",
    "--ask-for-approval",
    "--add-dir",
    "--env",
    "--color",
    "--enable",
    "--disable",
    "--remote",
    "--remote-auth-token-env",
    "--local-provider",
];

type ProxyBody = UnsyncBoxBody<Bytes, reqwest::Error>;

// ---------------------------------------------------------------------------
// Pure prompt-contract decision operations
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CachedCatalogMeta {
    pub cache_key: String,
    #[serde(default)]
    pub etag: Option<String>,
    pub fetched_at_unix_s: i64,
    #[serde(default)]
    pub stale: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlanCodexCatalogRequestInput {
    pub method: String,
    pub path: String,
    #[serde(default)]
    pub query: Option<String>,
    #[serde(default)]
    pub account_id: Option<String>,
    #[serde(default)]
    pub plan_type: Option<String>,
    pub owner_solo_mode: bool,
    pub gateway_origin: String,
    #[serde(default)]
    pub client_version: Option<String>,
    #[serde(default)]
    pub openai_beta: Option<String>,
    pub proxy_nonce_valid: bool,
    pub bearer_grant_valid: bool,
    pub host_is_loopback: bool,
    pub has_origin_header: bool,
    pub lease_valid: bool,
    pub cache_enabled: bool,
    #[serde(default)]
    pub has_request_body: bool,
    #[serde(default)]
    pub has_upgrade_header: bool,
    #[serde(default)]
    pub has_disallowed_request_headers: bool,
    #[serde(default)]
    pub client_if_none_match: Option<String>,
    #[serde(default)]
    pub force_revalidate: bool,
    #[serde(default)]
    pub in_flight_match: bool,
    pub now_unix_s: i64,
    #[serde(default)]
    pub cached_entry: Option<CachedCatalogMeta>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlanCodexCatalogRequestOutput {
    pub action: String,
    pub http_status: Option<u16>,
    pub canonical_path: Option<String>,
    pub cache_eligible: bool,
    pub cache_key: Option<String>,
    pub upstream_if_none_match: Option<String>,
    pub purge_plugins_cache: bool,
}

impl PlanCodexCatalogRequestOutput {
    fn reject_unauthenticated() -> Self {
        Self {
            action: "reject_unauthenticated".to_string(),
            http_status: Some(403),
            canonical_path: None,
            cache_eligible: false,
            cache_key: None,
            upstream_if_none_match: None,
            purge_plugins_cache: false,
        }
    }

    fn passthrough(purge_plugins_cache: bool) -> Self {
        Self {
            action: "passthrough".to_string(),
            http_status: None,
            canonical_path: None,
            cache_eligible: false,
            cache_key: None,
            upstream_if_none_match: None,
            purge_plugins_cache,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ApplyCodexCatalogResponseInput {
    pub upstream_status: u16,
    pub cache_eligible: bool,
    pub has_cached_entry: bool,
    #[serde(default)]
    pub client_sent_if_none_match: bool,
    #[serde(default)]
    pub client_if_none_match_matches_cached: bool,
    #[serde(default)]
    pub is_streaming: bool,
    #[serde(default)]
    pub is_json_content_type: bool,
    #[serde(default)]
    pub body_bytes: Option<i64>,
    #[serde(default)]
    pub has_error_field: bool,
    #[serde(default)]
    pub has_valid_shape: bool,
    #[serde(default)]
    pub has_signed_download_urls: bool,
    #[serde(default)]
    pub has_secret_content: bool,
    #[serde(default)]
    pub upstream_x_models_etag: Option<String>,
    #[serde(default)]
    pub cached_models_etag: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ApplyCodexCatalogResponseOutput {
    pub client_status: u16,
    pub serve_cached_body: bool,
    pub store_cache: bool,
    pub refresh_cached_at: bool,
    pub purge_account_cache: bool,
    pub mark_models_stale: bool,
    pub reject_reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolveCodexAnalyticsFlagOutput {
    pub cli_override: Option<String>,
    pub effective_source: String,
    pub analytics_disabled: bool,
}

fn contains_ascii_control(s: &str) -> bool {
    s.bytes().any(|b| b < 0x20 || b == 0x7f)
}

fn contains_pipe_or_control(s: &str) -> bool {
    s.bytes().any(|b| b == b'|' || b < 0x20 || b == 0x7f)
}

fn decode_percent_strict(raw: &str) -> Option<String> {
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return None;
            }
            let hi = (bytes[i + 1] as char).to_digit(16)?;
            let lo = (bytes[i + 2] as char).to_digit(16)?;
            out.push(((hi << 4) | lo) as u8);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

fn normalize_codex_gateway_path(raw_path: &str) -> Option<String> {
    if raw_path.is_empty() || contains_ascii_control(raw_path) || raw_path.contains("//") {
        return None;
    }
    // Validate percent-escapes strictly and reject dot segments or control chars before/after decode.
    let decoded = decode_percent_strict(raw_path)?;
    if contains_ascii_control(&decoded) || decoded.contains("//") || decoded.contains('\\') {
        return None;
    }
    for check in [raw_path, decoded.as_str()] {
        for seg in check.split('/') {
            if seg == "." || seg == ".." {
                return None;
            }
        }
    }
    let mut p = raw_path;
    // Strip leading `/v1/codex-gateway/lse_[^/]+/backend-api`, `/v1/codex-gateway/backend-api`,
    // `/v1/accounts/codex-gateway/lse_[^/]+/backend-api`, `/v1/accounts/codex-gateway/backend-api`,
    // or `/backend-api`.
    for base_prefix in ["/v1/codex-gateway/", "/v1/accounts/codex-gateway/"] {
        if let Some(rest) = p.strip_prefix(base_prefix) {
            if let Some(after_lse) = rest.strip_prefix("lse_") {
                if let Some((seg, tail)) = after_lse.split_once('/') {
                    if !seg.is_empty() {
                        if let Some(after_api) = tail.strip_prefix("backend-api") {
                            if after_api.is_empty() || after_api.starts_with('/') {
                                p = after_api;
                                break;
                            }
                        }
                    }
                }
            } else if let Some(after_api) = rest.strip_prefix("backend-api") {
                if after_api.is_empty() || after_api.starts_with('/') {
                    p = after_api;
                    break;
                }
            }
        }
    }
    if let Some(after_api) = p.strip_prefix("/backend-api") {
        if after_api.is_empty() || after_api.starts_with('/') {
            p = after_api;
        }
    }
    let trimmed = p.trim_end_matches('/');
    if trimmed.is_empty() {
        Some("/".to_string())
    } else if trimmed.starts_with('/') {
        Some(trimmed.to_string())
    } else {
        Some(format!("/{trimmed}"))
    }
}

fn canonical_catalog_path(normalized_path: &str) -> Option<(&'static str, i64)> {
    match normalized_path {
        "/codex/models" | "/models" | "/v1/models" => Some(("/codex/models", MODELS_FRESH_TTL_S)),
        "/ps/plugins/installed" => Some(("/ps/plugins/installed", PLUGINS_FRESH_TTL_S)),
        _ => None,
    }
}

pub fn normalize_etag_opaque(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let without_weak = trimmed
        .strip_prefix("W/")
        .or_else(|| trimmed.strip_prefix("w/"))
        .unwrap_or(trimmed)
        .trim();
    let unquoted = without_weak
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(without_weak);
    if unquoted.is_empty() {
        None
    } else {
        Some(unquoted.to_string())
    }
}

fn split_etag_list(raw: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut in_quotes = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (idx, ch) in raw.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_quotes {
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_quotes = !in_quotes;
        } else if ch == ',' && !in_quotes {
            parts.push(raw[start..idx].trim());
            start = idx + 1;
        }
    }
    parts.push(raw[start..].trim());
    parts.into_iter().filter(|s| !s.is_empty()).collect()
}

pub fn if_none_match_weak_matches(
    client_if_none_match: Option<&str>,
    cached_etag: Option<&str>,
) -> bool {
    let Some(header) = client_if_none_match
        .map(str::trim)
        .filter(|s| !s.is_empty())
    else {
        return false;
    };
    if header == "*" {
        return true;
    }
    let Some(cached_opaque) = cached_etag.and_then(normalize_etag_opaque) else {
        return false;
    };
    split_etag_list(header).into_iter().any(|tag| {
        tag == "*" || normalize_etag_opaque(tag).as_deref() == Some(cached_opaque.as_str())
    })
}

pub fn plan_codex_catalog_request(
    input: &PlanCodexCatalogRequestInput,
) -> PlanCodexCatalogRequestOutput {
    // 1. Local authentication and anti-rebinding check.
    if !input.proxy_nonce_valid
        || !input.bearer_grant_valid
        || !input.host_is_loopback
        || input.has_origin_header
    {
        return PlanCodexCatalogRequestOutput::reject_unauthenticated();
    }

    // 2. Method & path normalization.
    let method = input.method.trim().to_ascii_uppercase();
    let Some(normalized_path) = normalize_codex_gateway_path(&input.path) else {
        return PlanCodexCatalogRequestOutput::passthrough(false);
    };

    // 3. Plugin mutation invalidation.
    if matches!(method.as_str(), "POST" | "PUT" | "PATCH" | "DELETE")
        && (normalized_path == "/ps/plugins" || normalized_path.starts_with("/ps/plugins/"))
    {
        return PlanCodexCatalogRequestOutput::passthrough(true);
    }

    let Some((canonical_path, fresh_ttl_s)) = canonical_catalog_path(&normalized_path) else {
        return PlanCodexCatalogRequestOutput::passthrough(false);
    };

    // 4. Cache eligibility.
    if !input.cache_enabled
        || !input.lease_valid
        || method != "GET"
        || input.has_request_body
        || input.has_upgrade_header
        || input.has_disallowed_request_headers
    {
        return PlanCodexCatalogRequestOutput::passthrough(false);
    }

    let Some(account_id) = input
        .account_id
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    else {
        return PlanCodexCatalogRequestOutput::passthrough(false);
    };
    let gateway_origin = input
        .gateway_origin
        .trim()
        .to_ascii_lowercase()
        .trim_end_matches('/')
        .to_string();
    if gateway_origin.is_empty() {
        return PlanCodexCatalogRequestOutput::passthrough(false);
    }
    let plan_type = input
        .plan_type
        .as_deref()
        .map(str::trim)
        .unwrap_or("")
        .to_ascii_lowercase();

    // Parse & strictly decode query string.
    let mut query_pairs: Vec<String> = Vec::new();
    let mut query_client_version: Option<String> = None;
    if let Some(raw_q) = input.query.as_deref() {
        let stripped = raw_q.strip_prefix('?').unwrap_or(raw_q);
        for seg in stripped.split('&') {
            if seg.is_empty() {
                continue;
            }
            let (raw_k, raw_v) = match seg.split_once('=') {
                Some((k, v)) => (k, v),
                None => (seg, ""),
            };
            let Some(k) = decode_percent_strict(raw_k) else {
                return PlanCodexCatalogRequestOutput::passthrough(false);
            };
            let Some(v) = decode_percent_strict(raw_v) else {
                return PlanCodexCatalogRequestOutput::passthrough(false);
            };
            let k_trim = k.trim();
            let v_trim = v.trim();
            if contains_pipe_or_control(k_trim) || contains_pipe_or_control(v_trim) {
                return PlanCodexCatalogRequestOutput::passthrough(false);
            }
            if canonical_path == "/ps/plugins/installed"
                && k_trim.eq_ignore_ascii_case("includedownloadurls")
            {
                let v_lower = v_trim.to_ascii_lowercase();
                if !matches!(v_lower.as_str(), "false" | "0") {
                    return PlanCodexCatalogRequestOutput::passthrough(false);
                }
            }
            if k_trim == "client_version" && !v_trim.is_empty() && query_client_version.is_none() {
                query_client_version = Some(v_trim.to_string());
            }
            if !k_trim.is_empty() {
                query_pairs.push(format!("{k_trim}={v_trim}"));
            }
        }
    }

    let client_version = input
        .client_version
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
        .or(query_client_version)
        .unwrap_or_default();
    let openai_beta = input
        .openai_beta
        .as_deref()
        .map(str::trim)
        .unwrap_or("")
        .to_string();

    if contains_pipe_or_control(account_id)
        || contains_pipe_or_control(&plan_type)
        || contains_pipe_or_control(&gateway_origin)
        || contains_pipe_or_control(&client_version)
        || contains_pipe_or_control(&openai_beta)
    {
        return PlanCodexCatalogRequestOutput::passthrough(false);
    }

    // 5. Build isolation cache key.
    query_pairs.sort();
    let sorted_query = query_pairs.join("&");
    let mode = if input.owner_solo_mode {
        "solo"
    } else {
        "shared"
    };
    let cache_key = format!(
        "{account_id}|{plan_type}|{mode}|{gateway_origin}|{canonical_path}|{sorted_query}|{client_version}|{openai_beta}"
    );

    // 6. Inspect cached_entry and in_flight_match.
    let matching_entry = input
        .cached_entry
        .as_ref()
        .filter(|entry| entry.cache_key == cache_key);

    if let Some(entry) = matching_entry {
        let age_s = input.now_unix_s.saturating_sub(entry.fetched_at_unix_s);
        if !entry.stale && !input.force_revalidate && (0..fresh_ttl_s).contains(&age_s) {
            if if_none_match_weak_matches(
                input.client_if_none_match.as_deref(),
                entry.etag.as_deref(),
            ) {
                return PlanCodexCatalogRequestOutput {
                    action: "serve_fresh_304".to_string(),
                    http_status: Some(304),
                    canonical_path: Some(canonical_path.to_string()),
                    cache_eligible: true,
                    cache_key: Some(cache_key),
                    upstream_if_none_match: None,
                    purge_plugins_cache: false,
                };
            }
            return PlanCodexCatalogRequestOutput {
                action: "serve_fresh_cache".to_string(),
                http_status: Some(200),
                canonical_path: Some(canonical_path.to_string()),
                cache_eligible: true,
                cache_key: Some(cache_key),
                upstream_if_none_match: None,
                purge_plugins_cache: false,
            };
        }
    }

    if input.in_flight_match {
        return PlanCodexCatalogRequestOutput {
            action: "coalesce_in_flight".to_string(),
            http_status: None,
            canonical_path: Some(canonical_path.to_string()),
            cache_eligible: true,
            cache_key: Some(cache_key),
            upstream_if_none_match: None,
            purge_plugins_cache: false,
        };
    }

    if let Some(entry) = matching_entry {
        let age_s = input.now_unix_s.saturating_sub(entry.fetched_at_unix_s);
        if (0..MAX_ETAG_REVALIDATE_AGE_S).contains(&age_s) {
            if let Some(etag) = entry
                .etag
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                return PlanCodexCatalogRequestOutput {
                    action: "revalidate_if_none_match".to_string(),
                    http_status: None,
                    canonical_path: Some(canonical_path.to_string()),
                    cache_eligible: true,
                    cache_key: Some(cache_key),
                    upstream_if_none_match: Some(etag.to_string()),
                    purge_plugins_cache: false,
                };
            }
        }
    }

    PlanCodexCatalogRequestOutput {
        action: "fetch_origin".to_string(),
        http_status: None,
        canonical_path: Some(canonical_path.to_string()),
        cache_eligible: true,
        cache_key: Some(cache_key),
        upstream_if_none_match: None,
        purge_plugins_cache: false,
    }
}

pub fn apply_codex_catalog_response(
    input: &ApplyCodexCatalogResponseInput,
) -> ApplyCodexCatalogResponseOutput {
    let (
        client_status,
        serve_cached_body,
        store_cache,
        refresh_cached_at,
        purge_account_cache,
        reject_reason,
    ) = if matches!(input.upstream_status, 401 | 403) {
        (
            input.upstream_status,
            false,
            false,
            false,
            true,
            Some("auth_invalidated".to_string()),
        )
    } else if input.upstream_status == 304
        && input.cache_eligible
        && input.has_cached_entry
        && input.client_sent_if_none_match
        && input.client_if_none_match_matches_cached
    {
        (304, false, false, true, false, None)
    } else if input.upstream_status == 304 && input.cache_eligible && input.has_cached_entry {
        (200, true, false, true, false, None)
    } else if !input.cache_eligible {
        (input.upstream_status, false, false, false, false, None)
    } else if input.upstream_status != 200 {
        (
            input.upstream_status,
            false,
            false,
            false,
            false,
            Some("uncacheable_status".to_string()),
        )
    } else if input.is_streaming {
        (
            200,
            false,
            false,
            false,
            false,
            Some("streaming_response".to_string()),
        )
    } else if !input.is_json_content_type {
        (
            200,
            false,
            false,
            false,
            false,
            Some("non_json_content_type".to_string()),
        )
    } else if !input
        .body_bytes
        .is_some_and(|n| n > 0 && (n as usize) <= MAX_CACHE_ENTRY_BYTES)
    {
        (
            200,
            false,
            false,
            false,
            false,
            Some("body_size_out_of_bounds".to_string()),
        )
    } else if input.has_error_field || !input.has_valid_shape {
        (
            200,
            false,
            false,
            false,
            false,
            Some("invalid_payload_shape".to_string()),
        )
    } else if input.has_signed_download_urls {
        (
            200,
            false,
            false,
            false,
            false,
            Some("signed_download_urls".to_string()),
        )
    } else if input.has_secret_content {
        (
            200,
            false,
            false,
            false,
            false,
            Some("secret_content_detected".to_string()),
        )
    } else {
        (200, false, true, false, false, None)
    };

    let mark_models_stale = !store_cache
        && !purge_account_cache
        && (200..300).contains(&input.upstream_status)
        && match (
            input
                .upstream_x_models_etag
                .as_deref()
                .and_then(normalize_etag_opaque),
            input
                .cached_models_etag
                .as_deref()
                .and_then(normalize_etag_opaque),
        ) {
            (Some(up), Some(cached)) => up != cached,
            _ => false,
        };

    ApplyCodexCatalogResponseOutput {
        client_status,
        serve_cached_body,
        store_cache,
        refresh_cached_at,
        purge_account_cache,
        mark_models_stale,
        reject_reason,
    }
}

fn parse_cli_analytics_enabled_expr(expr: &str) -> Option<bool> {
    let parsed = parse_codex_toml_quiet(Some(expr))?;
    parsed
        .get("analytics")
        .and_then(Value::as_object)
        .and_then(|t| t.get("enabled"))
        .and_then(Value::as_bool)
}

pub fn resolve_codex_analytics_flag(
    codex_args: &[String],
    env_analytics: Option<&str>,
    config_analytics_enabled: Option<bool>,
) -> ResolveCodexAnalyticsFlagOutput {
    // 1. User CLI override before `--`.
    let mut cli_last: Option<bool> = None;
    let mut i = 0usize;
    while i < codex_args.len() {
        let token = codex_args[i].as_str();
        if token == "--" {
            break;
        }
        if matches!(token, "-c" | "--config") {
            if let Some(expr) = codex_args.get(i + 1) {
                if let Some(v) = parse_cli_analytics_enabled_expr(expr) {
                    cli_last = Some(v);
                }
            }
            i += 2;
            continue;
        }
        if let Some(expr) = token
            .strip_prefix("-c=")
            .or_else(|| token.strip_prefix("--config="))
        {
            if let Some(v) = parse_cli_analytics_enabled_expr(expr) {
                cli_last = Some(v);
            }
            i += 1;
            continue;
        }
        if ANALYTICS_SKIP_GLOBAL_VALUE_FLAGS.contains(&token) {
            if codex_args.get(i + 1).is_some_and(|next| next == "--") {
                break;
            }
            i += 2;
            continue;
        }
        i += 1;
    }

    if let Some(v) = cli_last {
        return ResolveCodexAnalyticsFlagOutput {
            cli_override: None,
            effective_source: "cli".to_string(),
            analytics_disabled: !v,
        };
    }

    // 2. Explicit environment override (`PDD_CODEX_ANALYTICS`).
    if let Some(raw) = env_analytics {
        match raw.trim().to_ascii_lowercase().as_str() {
            "0" | "false" | "off" => {
                return ResolveCodexAnalyticsFlagOutput {
                    cli_override: Some("analytics.enabled=false".to_string()),
                    effective_source: "env".to_string(),
                    analytics_disabled: true,
                };
            }
            "1" | "true" | "on" => {
                return ResolveCodexAnalyticsFlagOutput {
                    cli_override: Some("analytics.enabled=true".to_string()),
                    effective_source: "env".to_string(),
                    analytics_disabled: false,
                };
            }
            _ => {}
        }
    }

    // 3. Effective user/project Codex configuration.
    if let Some(enabled) = config_analytics_enabled {
        return ResolveCodexAnalyticsFlagOutput {
            cli_override: None,
            effective_source: "config".to_string(),
            analytics_disabled: !enabled,
        };
    }

    // 4. Native default untouched.
    ResolveCodexAnalyticsFlagOutput {
        cli_override: None,
        effective_source: "native_default".to_string(),
        analytics_disabled: false,
    }
}

pub fn is_codex_catalog_cache_enabled(env: &BTreeMap<String, String>) -> bool {
    let Some(raw) = env.get("PDD_CODEX_CATALOG_CACHE") else {
        return true;
    };
    !matches!(
        raw.trim().to_ascii_lowercase().as_str(),
        "0" | "false" | "off"
    )
}

pub fn ensure_loopback_no_proxy(env: &mut BTreeMap<String, String>) {
    let merge_entries = |existing: Option<&str>| -> String {
        let mut entries: Vec<String> = Vec::new();
        let mut has_127 = false;
        let mut has_localhost = false;
        if let Some(raw) = existing {
            for part in raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                let lower = part.to_ascii_lowercase();
                if lower == "127.0.0.1" {
                    has_127 = true;
                } else if lower == "localhost" {
                    has_localhost = true;
                }
                if !entries.iter().any(|e| e.eq_ignore_ascii_case(part)) {
                    entries.push(part.to_string());
                }
            }
        }
        if !has_127 {
            entries.push("127.0.0.1".to_string());
        }
        if !has_localhost {
            entries.push("localhost".to_string());
        }
        entries.join(",")
    };
    let upper = merge_entries(env.get("NO_PROXY").map(String::as_str));
    let lower = merge_entries(env.get("no_proxy").map(String::as_str));
    env.insert("NO_PROXY".to_string(), upper);
    env.insert("no_proxy".to_string(), lower);
}

// ---------------------------------------------------------------------------
// Response safety predicates
// ---------------------------------------------------------------------------

pub fn is_json_content_type(content_type: Option<&str>) -> bool {
    let Some(raw) = content_type else {
        return false;
    };
    let media = raw
        .split(';')
        .next()
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    if media == "application/problem+json" {
        return false;
    }
    media == "application/json" || (media.starts_with("application/") && media.ends_with("+json"))
}

fn is_streaming_content_type(content_type: Option<&str>) -> bool {
    let Some(raw) = content_type else {
        return false;
    };
    let media = raw
        .split(';')
        .next()
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    matches!(
        media.as_str(),
        "text/event-stream" | "application/x-ndjson" | "application/ndjson"
    )
}

pub fn has_error_field(root: &Value) -> bool {
    root.as_object()
        .and_then(|o| o.get("error"))
        .is_some_and(|v| !v.is_null())
}

pub fn has_valid_catalog_shape(canonical_path: &str, root: &Value) -> bool {
    match canonical_path {
        "/codex/models" => {
            let Some(obj) = root.as_object() else {
                return false;
            };
            for field in ["models", "data"] {
                if let Some(Value::Array(arr)) = obj.get(field) {
                    if !arr.is_empty() && arr.iter().all(Value::is_object) {
                        return true;
                    }
                }
            }
            false
        }
        "/ps/plugins/installed" => match root {
            Value::Array(arr) => arr.iter().all(Value::is_object),
            Value::Object(obj) => {
                let mut found_list = false;
                for field in ["plugins", "installed", "items", "data"] {
                    if let Some(val) = obj.get(field) {
                        if val.is_null() {
                            continue;
                        }
                        let Some(arr) = val.as_array() else {
                            return false;
                        };
                        if !arr.iter().all(Value::is_object) {
                            return false;
                        }
                        found_list = true;
                    }
                }
                found_list
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_signed_download_url_key(key: &str) -> bool {
    matches!(
        key.to_ascii_lowercase().as_str(),
        "download_url"
            | "downloadurl"
            | "signed_url"
            | "signedurl"
            | "presigned_url"
            | "presignedurl"
    )
}

fn string_contains_signed_url_marker(s: &str) -> bool {
    let lower = s.to_ascii_lowercase();
    if !(lower.contains("http://") || lower.contains("https://") || lower.contains("://")) {
        return false;
    }
    for marker in [
        "x-amz-signature",
        "x-amz-algorithm",
        "x-amz-credential",
        "x-amz-security-token",
        "x-goog-signature",
        "x-goog-algorithm",
    ] {
        if lower.contains(marker) {
            return true;
        }
    }
    for param in [
        "policy=",
        "key-pair-id=",
        "signature=",
        "expires=",
        "sig=",
        "se=",
        "sv=",
        "sp=",
        "st=",
        "sr=",
    ] {
        if lower.contains(&format!("?{param}")) || lower.contains(&format!("&{param}")) {
            return true;
        }
    }
    false
}

pub fn has_signed_download_urls(root: &Value) -> bool {
    fn walk(val: &Value, depth: usize) -> bool {
        if depth > MAX_JSON_INSPECT_DEPTH {
            return true;
        }
        match val {
            Value::Object(map) => {
                for (k, v) in map {
                    if is_signed_download_url_key(k)
                        && v.as_str().is_some_and(|s| !s.trim().is_empty())
                    {
                        return true;
                    }
                    if walk(v, depth + 1) {
                        return true;
                    }
                }
                false
            }
            Value::Array(items) => items.iter().any(|item| walk(item, depth + 1)),
            Value::String(s) => string_contains_signed_url_marker(s),
            _ => false,
        }
    }
    walk(root, 0)
}

fn is_credential_json_key(key: &str) -> bool {
    matches!(
        key.to_ascii_lowercase().as_str(),
        "access_token"
            | "refresh_token"
            | "id_token"
            | "session_token"
            | "api_key"
            | "private_key"
            | "authorization"
            | "cookie"
            | "set-cookie"
            | "password"
            | "secret"
            | "credentials"
    )
}

fn string_matches_anchored_secret(s: &str) -> bool {
    static SECRET_RE: OnceLock<Regex> = OnceLock::new();
    let re = SECRET_RE.get_or_init(|| {
        Regex::new(
            r"(?i)\bpddg_[A-Za-z0-9._-]{8,}|\bsk-(?:proj-|live-|test-)?[A-Za-z0-9_-]{20,}|\bgh[pousr]_[A-Za-z0-9_]{20,}|\bBearer\s+[A-Za-z0-9._~+/=-]{20,}",
        )
        .expect("secret regex")
    });
    re.is_match(s)
}

pub fn has_secret_content(root: &Value, stored_headers: &[(String, String)]) -> bool {
    if stored_headers
        .iter()
        .any(|(k, v)| is_credential_json_key(k) || string_matches_anchored_secret(v))
    {
        return true;
    }
    fn walk(val: &Value, depth: usize) -> bool {
        if depth > MAX_JSON_INSPECT_DEPTH {
            return true;
        }
        match val {
            Value::Object(map) => {
                for (k, v) in map {
                    if is_credential_json_key(k) {
                        return true;
                    }
                    if walk(v, depth + 1) {
                        return true;
                    }
                }
                false
            }
            Value::Array(items) => items.iter().any(|item| walk(item, depth + 1)),
            Value::String(s) => string_matches_anchored_secret(s),
            _ => false,
        }
    }
    walk(root, 0)
}

// ---------------------------------------------------------------------------
// Per-account disk cache store (`<stateDir>/codex-cache/`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
struct DiskCacheEntry {
    cache_key: String,
    account_id: String,
    canonical_path: String,
    #[serde(default)]
    etag: Option<String>,
    #[serde(default)]
    x_models_etag: Option<String>,
    #[serde(default)]
    last_modified: Option<String>,
    content_type: String,
    fetched_at_unix_s: i64,
    last_accessed_unix_s: i64,
    #[serde(default)]
    stale: bool,
    body_utf8: String,
}

impl DiskCacheEntry {
    fn to_meta(&self) -> CachedCatalogMeta {
        CachedCatalogMeta {
            cache_key: self.cache_key.clone(),
            etag: self.etag.clone(),
            fetched_at_unix_s: self.fetched_at_unix_s,
            stale: self.stale,
        }
    }

    fn safe_headers(&self) -> Vec<(String, String)> {
        let mut hdrs = vec![("content-type".to_string(), self.content_type.clone())];
        if let Some(ref etag) = self.etag {
            hdrs.push(("etag".to_string(), etag.clone()));
        }
        if let Some(ref xme) = self.x_models_etag {
            hdrs.push(("x-models-etag".to_string(), xme.clone()));
        }
        if let Some(ref lm) = self.last_modified {
            hdrs.push(("last-modified".to_string(), lm.clone()));
        }
        hdrs
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
struct EpochSnapshot {
    all: u64,
    account: u64,
    plugins: u64,
}

pub fn codex_cache_dir_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_pdd_state_base(env).join("codex-cache")
}

fn cache_entry_filename(cache_key: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(cache_key.as_bytes());
    format!("{:x}.json", hasher.finalize())
}

fn with_cache_lock<T, F>(cache_dir: &Path, f: F) -> Option<T>
where
    F: FnOnce() -> T,
{
    let opts = DirectoryLockOptions::standard("lock", "lock_timeout", "PDD Codex cache");
    with_directory_lock(cache_dir, &opts, || Ok(f())).ok()
}

fn read_epochs_unlocked(cache_dir: &Path) -> Map<String, Value> {
    read_safe_json_regular_file(&cache_dir.join(CACHE_EPOCHS_FILE), Some(current_uid()))
        .unwrap_or_default()
}

fn write_epochs_unlocked(cache_dir: &Path, map: &Map<String, Value>) {
    let path = cache_dir.join(CACHE_EPOCHS_FILE);
    if fs::symlink_metadata(&path).is_ok_and(|m| m.file_type().is_symlink()) {
        return;
    }
    let body = Value::Object(map.clone()).to_string();
    let _ = write_atomic_private(&path, body.as_bytes(), 0o700, 0o600);
}

fn read_epoch_snapshot_unlocked(cache_dir: &Path, account_id: &str) -> EpochSnapshot {
    let epochs = read_epochs_unlocked(cache_dir);
    let get_u64 = |k: &str| epochs.get(k).and_then(Value::as_u64).unwrap_or(0);
    EpochSnapshot {
        all: get_u64("__all__"),
        account: get_u64(&format!("acc:{account_id}")),
        plugins: get_u64(&format!("plugins:{account_id}")),
    }
}

fn read_cache_entry_file(path: &Path) -> Option<DiskCacheEntry> {
    let uid = current_uid();
    let meta = fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return None;
    }
    if metadata_uid(&meta) != uid {
        return None;
    }
    let raw = fs::read_to_string(path).ok()?;
    serde_json::from_str::<DiskCacheEntry>(&raw).ok()
}

fn enforce_cache_lru_unlocked(cache_dir: &Path) {
    let Ok(entries) = fs::read_dir(cache_dir) else {
        return;
    };
    let mut files: Vec<(PathBuf, i64, u64)> = Vec::new();
    let mut total_bytes: u64 = 0;
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
            continue;
        }
        let path = ent.path();
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            continue;
        }
        let len = meta.len();
        total_bytes = total_bytes.saturating_add(len);
        let accessed = read_cache_entry_file(&path)
            .map(|e| e.last_accessed_unix_s)
            .unwrap_or(0);
        files.push((path, accessed, len));
    }
    if files.len() <= MAX_CACHE_ENTRIES && total_bytes <= MAX_CACHE_TOTAL_BYTES as u64 {
        return;
    }
    files.sort_by_key(|(_, accessed, _)| *accessed);
    let mut remaining_count = files.len();
    for (path, _, len) in files {
        if remaining_count <= MAX_CACHE_ENTRIES && total_bytes <= MAX_CACHE_TOTAL_BYTES as u64 {
            break;
        }
        if fs::remove_file(&path).is_ok() {
            remaining_count = remaining_count.saturating_sub(1);
            total_bytes = total_bytes.saturating_sub(len);
        }
    }
}

fn is_existing_safe_cache_dir(cache_dir: &Path) -> bool {
    match fs::symlink_metadata(cache_dir) {
        Ok(_) => {
            assert_safe_private_dir(cache_dir, true, Some(current_uid()), "PDD Codex cache").is_ok()
        }
        Err(_) => false,
    }
}

pub fn purge_codex_catalog_cache_for_account(env: &BTreeMap<String, String>, account_id: &str) {
    let trimmed = account_id.trim();
    if trimmed.is_empty() {
        return;
    }
    let cache_dir = codex_cache_dir_path(env);
    if !is_existing_safe_cache_dir(&cache_dir) {
        return;
    }
    purge_account_in_dir(&cache_dir, trimmed);
}

pub fn purge_all_codex_catalog_cache(env: &BTreeMap<String, String>) {
    let cache_dir = codex_cache_dir_path(env);
    if !is_existing_safe_cache_dir(&cache_dir) {
        return;
    }
    purge_all_in_dir(&cache_dir);
}

fn purge_account_in_dir(cache_dir: &Path, account_id: &str) {
    let _ = with_cache_lock(cache_dir, || {
        let mut epochs = read_epochs_unlocked(cache_dir);
        let key = format!("acc:{account_id}");
        let next = epochs.get(&key).and_then(Value::as_u64).unwrap_or(0) + 1;
        epochs.insert(key, json!(next));
        write_epochs_unlocked(cache_dir, &epochs);

        if let Ok(entries) = fs::read_dir(cache_dir) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                    continue;
                }
                let path = ent.path();
                if let Some(entry) = read_cache_entry_file(&path) {
                    if entry.account_id == account_id {
                        unlink_quiet(&path);
                    }
                }
            }
        }
    });
}

fn purge_plugins_in_dir(cache_dir: &Path, account_id: &str) {
    let _ = with_cache_lock(cache_dir, || {
        let mut epochs = read_epochs_unlocked(cache_dir);
        let key = format!("plugins:{account_id}");
        let next = epochs.get(&key).and_then(Value::as_u64).unwrap_or(0) + 1;
        epochs.insert(key, json!(next));
        write_epochs_unlocked(cache_dir, &epochs);

        if let Ok(entries) = fs::read_dir(cache_dir) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                    continue;
                }
                let path = ent.path();
                if let Some(entry) = read_cache_entry_file(&path) {
                    if entry.account_id == account_id
                        && entry.canonical_path == "/ps/plugins/installed"
                    {
                        unlink_quiet(&path);
                    }
                }
            }
        }
    });
}

fn purge_all_in_dir(cache_dir: &Path) {
    let _ = with_cache_lock(cache_dir, || {
        let mut epochs = read_epochs_unlocked(cache_dir);
        let next = epochs.get("__all__").and_then(Value::as_u64).unwrap_or(0) + 1;
        epochs.insert("__all__".to_string(), json!(next));
        write_epochs_unlocked(cache_dir, &epochs);

        if let Ok(entries) = fs::read_dir(cache_dir) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                    continue;
                }
                let path = ent.path();
                if fs::symlink_metadata(&path)
                    .is_ok_and(|m| !m.file_type().is_symlink() && m.file_type().is_file())
                {
                    unlink_quiet(&path);
                }
            }
        }
    });
}

fn mark_models_stale_in_dir(cache_dir: &Path, account_id: &str) {
    let _ = with_cache_lock(cache_dir, || {
        if let Ok(entries) = fs::read_dir(cache_dir) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                    continue;
                }
                let path = ent.path();
                if let Some(mut entry) = read_cache_entry_file(&path) {
                    if entry.account_id == account_id && entry.canonical_path == "/codex/models" {
                        entry.stale = true;
                        if let Ok(txt) = serde_json::to_string(&entry) {
                            let _ = write_atomic_private(&path, txt.as_bytes(), 0o700, 0o600);
                        }
                    }
                }
            }
        }
    });
}

fn read_entry_and_epoch(
    cache_dir: &Path,
    account_id: &str,
    cache_key: &str,
) -> (Option<DiskCacheEntry>, EpochSnapshot) {
    with_cache_lock(cache_dir, || {
        let epoch = read_epoch_snapshot_unlocked(cache_dir, account_id);
        let path = cache_dir.join(cache_entry_filename(cache_key));
        let entry = read_cache_entry_file(&path).filter(|e| e.cache_key == cache_key);
        (entry, epoch)
    })
    .unwrap_or((None, EpochSnapshot::default()))
}

fn touch_entry_accessed(cache_dir: &Path, cache_key: &str, now_unix_s: i64) {
    let _ = with_cache_lock(cache_dir, || {
        let path = cache_dir.join(cache_entry_filename(cache_key));
        if let Some(mut entry) = read_cache_entry_file(&path) {
            if entry.cache_key == cache_key {
                entry.last_accessed_unix_s = now_unix_s;
                if let Ok(txt) = serde_json::to_string(&entry) {
                    let _ = write_atomic_private(&path, txt.as_bytes(), 0o700, 0o600);
                }
            }
        }
    });
}

fn store_entry_if_epoch_unchanged(
    cache_dir: &Path,
    entry: &DiskCacheEntry,
    expected_epoch: EpochSnapshot,
) -> bool {
    with_cache_lock(cache_dir, || {
        let current = read_epoch_snapshot_unlocked(cache_dir, &entry.account_id);
        if current.all != expected_epoch.all || current.account != expected_epoch.account {
            return false;
        }
        if entry.canonical_path == "/ps/plugins/installed"
            && current.plugins != expected_epoch.plugins
        {
            return false;
        }
        let path = cache_dir.join(cache_entry_filename(&entry.cache_key));
        if fs::symlink_metadata(&path).is_ok_and(|m| m.file_type().is_symlink()) {
            return false;
        }
        let Ok(txt) = serde_json::to_string(entry) else {
            return false;
        };
        if write_atomic_private(&path, txt.as_bytes(), 0o700, 0o600).is_ok() {
            enforce_cache_lru_unlocked(cache_dir);
            true
        } else {
            false
        }
    })
    .unwrap_or(false)
}

#[allow(clippy::too_many_arguments)]
fn refresh_entry_on_304_if_epoch_unchanged(
    cache_dir: &Path,
    account_id: &str,
    canonical_path: &str,
    cache_key: &str,
    expected_epoch: EpochSnapshot,
    now_unix_s: i64,
    new_etag: Option<&str>,
    new_x_models_etag: Option<&str>,
    new_last_modified: Option<&str>,
) -> Option<DiskCacheEntry> {
    with_cache_lock(cache_dir, || {
        let current = read_epoch_snapshot_unlocked(cache_dir, account_id);
        if current.all != expected_epoch.all || current.account != expected_epoch.account {
            return None;
        }
        if canonical_path == "/ps/plugins/installed" && current.plugins != expected_epoch.plugins {
            return None;
        }
        let path = cache_dir.join(cache_entry_filename(cache_key));
        let mut entry = read_cache_entry_file(&path)?;
        if entry.cache_key != cache_key {
            return None;
        }
        entry.stale = false;
        entry.fetched_at_unix_s = now_unix_s;
        entry.last_accessed_unix_s = now_unix_s;
        if let Some(etag) = new_etag.map(str::trim).filter(|s| !s.is_empty()) {
            entry.etag = Some(etag.to_string());
        }
        if let Some(xme) = new_x_models_etag.map(str::trim).filter(|s| !s.is_empty()) {
            entry.x_models_etag = Some(xme.to_string());
        }
        if let Some(lm) = new_last_modified.map(str::trim).filter(|s| !s.is_empty()) {
            entry.last_modified = Some(lm.to_string());
        }
        if let Ok(txt) = serde_json::to_string(&entry) {
            let _ = write_atomic_private(&path, txt.as_bytes(), 0o700, 0o600);
        }
        Some(entry)
    })
    .flatten()
}

// ---------------------------------------------------------------------------
// Loopback proxy server (`CodexCatalogProxy`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct CodexCatalogProxyConfig {
    pub upstream_backend_api_url: String,
    pub lease_id: Option<String>,
    pub account_id: Option<String>,
    pub plan_type: Option<String>,
    pub owner_solo_mode: bool,
    pub grant_token: String,
    pub runtime_dir: Option<PathBuf>,
    pub env: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Default)]
struct UpstreamProxyEnv {
    https_proxy: Option<Url>,
    http_proxy: Option<Url>,
    no_proxy: String,
}

impl UpstreamProxyEnv {
    fn from_env(env: &BTreeMap<String, String>) -> Self {
        let parse_var = |keys: &[&str]| -> Option<Url> {
            keys.iter()
                .find_map(|k| env.get(*k).map(|v| v.trim()).filter(|v| !v.is_empty()))
                .and_then(|raw| Url::parse(raw).ok())
                .filter(|u| matches!(u.scheme(), "http" | "https") && u.host_str().is_some())
        };
        let https_proxy = parse_var(&["HTTPS_PROXY", "https_proxy", "ALL_PROXY", "all_proxy"]);
        let http_proxy = parse_var(&["HTTP_PROXY", "http_proxy", "ALL_PROXY", "all_proxy"]);
        let mut no_proxy_parts = Vec::new();
        for (k, v) in env {
            if k.eq_ignore_ascii_case("no_proxy") {
                for entry in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    no_proxy_parts.push(entry.to_string());
                }
            }
        }
        Self {
            https_proxy,
            http_proxy,
            no_proxy: no_proxy_parts.join(","),
        }
    }

    fn proxy_for_url(&self, url: &Url) -> Option<Url> {
        let host = url.host_str()?;
        if is_loopback_host(host) || host_matches_no_proxy(host, &self.no_proxy) {
            return None;
        }
        match url.scheme() {
            "https" => self.https_proxy.clone(),
            "http" => self.http_proxy.clone(),
            _ => None,
        }
    }

    fn apply_to_builder(&self, builder: reqwest::ClientBuilder) -> reqwest::ClientBuilder {
        if self.https_proxy.is_none() && self.http_proxy.is_none() {
            return builder.no_proxy();
        }
        let cfg = self.clone();
        builder
            .no_proxy()
            .proxy(reqwest::Proxy::custom(move |url| cfg.proxy_for_url(url)))
    }
}

fn is_loopback_host(host: &str) -> bool {
    matches!(
        host.trim_matches(['[', ']']).to_ascii_lowercase().as_str(),
        "localhost" | "127.0.0.1" | "::1"
    )
}

fn host_matches_no_proxy(host: &str, no_proxy: &str) -> bool {
    let target = host
        .trim_matches(['[', ']'])
        .trim_end_matches('.')
        .to_ascii_lowercase();
    no_proxy
        .split(',')
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .any(|entry| {
            if entry == "*" {
                return true;
            }
            let host_part = match entry.rsplit_once(':') {
                Some((h, p))
                    if !h.contains(':')
                        && !h.starts_with('[')
                        && !p.is_empty()
                        && p.chars().all(|c| c.is_ascii_digit()) =>
                {
                    h
                }
                _ => entry,
            };
            let stripped = host_part
                .to_ascii_lowercase()
                .trim_start_matches('*')
                .trim_start_matches('.')
                .trim_end_matches('.')
                .to_string();
            !stripped.is_empty()
                && (target == stripped
                    || (target.len() > stripped.len()
                        && target.ends_with(&stripped)
                        && target.as_bytes()[target.len() - stripped.len() - 1] == b'.'))
        })
}

#[derive(Clone)]
enum LeaderOutcome {
    SharedSafe200 {
        body: Bytes,
        headers: Vec<(String, String)>,
        etag: Option<String>,
    },
    AuthFailed {
        status: StatusCode,
        body: Bytes,
        headers: Vec<(String, String)>,
    },
    ForwardDirectly,
}

struct InFlightSlot {
    notify: Notify,
    outcome: Mutex<Option<LeaderOutcome>>,
}

impl InFlightSlot {
    fn new() -> Self {
        Self {
            notify: Notify::new(),
            outcome: Mutex::new(None),
        }
    }

    fn finish(&self, outcome: LeaderOutcome) {
        if let Ok(mut guard) = self.outcome.lock() {
            if guard.is_none() {
                *guard = Some(outcome);
            }
        }
        self.notify.notify_waiters();
    }

    async fn wait(&self) -> LeaderOutcome {
        loop {
            let notified = self.notify.notified();
            if let Ok(guard) = self.outcome.lock() {
                if let Some(ref outcome) = *guard {
                    return outcome.clone();
                }
            }
            notified.await;
        }
    }
}

struct LeaderGuard {
    map: Arc<Mutex<HashMap<String, Arc<InFlightSlot>>>>,
    key: String,
    slot: Arc<InFlightSlot>,
    completed: bool,
}

impl LeaderGuard {
    fn complete(mut self, outcome: LeaderOutcome) {
        self.completed = true;
        if let Ok(mut map) = self.map.lock() {
            map.remove(&self.key);
        }
        self.slot.finish(outcome);
    }
}

impl Drop for LeaderGuard {
    fn drop(&mut self) {
        if !self.completed {
            if let Ok(mut map) = self.map.lock() {
                map.remove(&self.key);
            }
            self.slot.finish(LeaderOutcome::ForwardDirectly);
        }
    }
}

struct ProxyState {
    upstream: reqwest::Client,
    upstream_ws: reqwest::Client,
    upstream_gateway_root: String,
    upstream_origin: String,
    expected_host: String,
    nonce: String,
    lease_id: Option<String>,
    account_id: Option<String>,
    plan_type: Option<String>,
    owner_solo_mode: bool,
    initial_grant: String,
    current_grant: RwLock<String>,
    lease_valid: AtomicBool,
    runtime_dir: Option<PathBuf>,
    cache_dir: Option<PathBuf>,
    cached_models_etag: RwLock<Option<String>>,
    in_flight: Arc<Mutex<HashMap<String, Arc<InFlightSlot>>>>,
    uid: u32,
}

pub struct CodexCatalogProxy {
    local_backend_api_url: String,
    state: Arc<ProxyState>,
    shutdown: Option<oneshot::Sender<()>>,
    thread: Option<thread::JoinHandle<()>>,
}

impl CodexCatalogProxy {
    pub fn start(cfg: CodexCatalogProxyConfig, stderr: &mut impl Write) -> io::Result<Self> {
        let trimmed_backend = cfg.upstream_backend_api_url.trim().trim_end_matches('/');
        let parsed_backend = Url::parse(trimmed_backend).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidInput, format!("invalid url: {e}"))
        })?;
        let upstream_origin = parsed_backend
            .origin()
            .ascii_serialization()
            .trim_end_matches('/')
            .to_ascii_lowercase();

        let has_backend_api_suffix = trimmed_backend.len() >= "/backend-api".len()
            && trimmed_backend[trimmed_backend.len() - "/backend-api".len()..]
                .eq_ignore_ascii_case("/backend-api");
        let upstream_gateway_root = if has_backend_api_suffix {
            trimmed_backend[..trimmed_backend.len() - "/backend-api".len()].to_string()
        } else {
            trimmed_backend.to_string()
        };

        let uid = current_uid();
        let candidate_cache_dir = codex_cache_dir_path(&cfg.env);
        let cache_dir =
            match assert_safe_private_dir(&candidate_cache_dir, true, Some(uid), "PDD Codex cache")
            {
                Ok(safe_dir) => Some(safe_dir),
                Err(err) => {
                    let _ = writeln!(
                        stderr,
                        "pdd-codex: disabling catalog cache ({})",
                        redact_secrets(&err, &[])
                    );
                    None
                }
            };

        let proxy_env = UpstreamProxyEnv::from_env(&cfg.env);
        let upstream = proxy_env
            .apply_to_builder(
                reqwest::Client::builder()
                    .no_gzip()
                    .no_brotli()
                    .no_deflate()
                    .redirect(reqwest::redirect::Policy::none())
                    .connect_timeout(UPSTREAM_CONNECT_TIMEOUT),
            )
            .build()
            .map_err(io::Error::other)?;
        let upstream_ws = proxy_env
            .apply_to_builder(
                reqwest::Client::builder()
                    .http1_only()
                    .no_gzip()
                    .no_brotli()
                    .no_deflate()
                    .redirect(reqwest::redirect::Policy::none())
                    .connect_timeout(UPSTREAM_CONNECT_TIMEOUT),
            )
            .build()
            .map_err(io::Error::other)?;

        let std_listener = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0))?;
        std_listener.set_nonblocking(true)?;
        let addr = std_listener.local_addr()?;

        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?;
        let listener = {
            let _entered = runtime.enter();
            TcpListener::from_std(std_listener)?
        };

        let nonce = format!("{}{}", Uuid::new_v4().simple(), Uuid::new_v4().simple());
        remember_secret(&nonce);
        remember_secret(&cfg.grant_token);

        let local_backend_api_url = if has_backend_api_suffix {
            format!(
                "http://127.0.0.1:{}{PROXY_PREFIX_ROOT}{nonce}/backend-api",
                addr.port()
            )
        } else {
            format!("http://127.0.0.1:{}{PROXY_PREFIX_ROOT}{nonce}", addr.port())
        };

        let initial_models_etag = cache_dir.as_ref().and_then(|dir| {
            cfg.account_id
                .as_deref()
                .and_then(|aid| find_cached_models_etag(dir, aid))
        });

        let state = Arc::new(ProxyState {
            upstream,
            upstream_ws,
            upstream_gateway_root,
            upstream_origin,
            expected_host: format!("127.0.0.1:{}", addr.port()),
            nonce,
            lease_id: cfg.lease_id,
            account_id: cfg.account_id,
            plan_type: cfg.plan_type,
            owner_solo_mode: cfg.owner_solo_mode,
            initial_grant: cfg.grant_token.clone(),
            current_grant: RwLock::new(cfg.grant_token),
            lease_valid: AtomicBool::new(true),
            runtime_dir: cfg.runtime_dir,
            cache_dir,
            cached_models_etag: RwLock::new(initial_models_etag),
            in_flight: Arc::new(Mutex::new(HashMap::new())),
            uid,
        });

        let (shutdown, mut stop) = oneshot::channel();
        let state_bg = Arc::clone(&state);
        let thread = thread::Builder::new()
            .name("pdd-codex-proxy".into())
            .spawn(move || {
                runtime.block_on(async {
                    let mut next_accept_warning = Instant::now();
                    loop {
                        let result = tokio::select! {
                            _ = &mut stop => break,
                            result = listener.accept() => result,
                        };
                        let socket = match result {
                            Ok((socket, _)) => socket,
                            Err(err) => {
                                if Instant::now() >= next_accept_warning {
                                    let _ = writeln!(
                                        io::stderr().lock(),
                                        "pdd-codex: proxy accept failed: {err}"
                                    );
                                    next_accept_warning = Instant::now() + ACCEPT_WARNING_INTERVAL;
                                }
                                tokio::time::sleep(Duration::from_millis(100)).await;
                                continue;
                            }
                        };
                        let state = Arc::clone(&state_bg);
                        tokio::spawn(async move {
                            let _ = http1::Builder::new()
                                .timer(TokioTimer::new())
                                .serve_connection(
                                    TokioIo::new(socket),
                                    service_fn(move |req| {
                                        let state = Arc::clone(&state);
                                        async move {
                                            Ok::<_, Infallible>(state.handle_request(req).await)
                                        }
                                    }),
                                )
                                .with_upgrades()
                                .await;
                        });
                    }
                });
            })?;

        Ok(Self {
            local_backend_api_url,
            state,
            shutdown: Some(shutdown),
            thread: Some(thread),
        })
    }

    pub fn local_backend_api_url(&self) -> &str {
        &self.local_backend_api_url
    }

    pub fn invalidate_lease_hook(&self) -> Arc<dyn Fn() + Send + Sync> {
        let state = Arc::clone(&self.state);
        Arc::new(move || {
            state.invalidate_and_purge_sync();
        })
    }
}

impl Drop for CodexCatalogProxy {
    fn drop(&mut self) {
        if let Some(stop) = self.shutdown.take() {
            let _ = stop.send(());
        }
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

fn find_cached_models_etag(cache_dir: &Path, account_id: &str) -> Option<String> {
    with_cache_lock(cache_dir, || {
        let entries = fs::read_dir(cache_dir).ok()?;
        let mut best: Option<(i64, String)> = None;
        for ent in entries.flatten() {
            let name = ent.file_name().to_string_lossy().into_owned();
            if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                continue;
            }
            if let Some(entry) = read_cache_entry_file(&ent.path()) {
                if entry.account_id == account_id && entry.canonical_path == "/codex/models" {
                    let tag = entry.x_models_etag.or(entry.etag);
                    if let Some(t) = tag {
                        if best
                            .as_ref()
                            .is_none_or(|(ts, _)| entry.fetched_at_unix_s >= *ts)
                        {
                            best = Some((entry.fetched_at_unix_s, t));
                        }
                    }
                }
            }
        }
        best.map(|(_, t)| t)
    })
    .flatten()
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn empty_response(status: StatusCode) -> Response<ProxyBody> {
    let mut resp = Response::new(
        Full::new(Bytes::new())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *resp.status_mut() = status;
    resp
}

fn bytes_response(
    status: StatusCode,
    headers: &[(String, String)],
    body: Bytes,
) -> Response<ProxyBody> {
    let mut resp = Response::new(
        Full::new(body.clone())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *resp.status_mut() = status;
    let map = resp.headers_mut();
    for (k, v) in headers {
        if let (Ok(name), Ok(val)) = (
            HeaderName::from_bytes(k.as_bytes()),
            HeaderValue::from_str(v),
        ) {
            map.insert(name, val);
        }
    }
    if status != StatusCode::NOT_MODIFIED && status != StatusCode::NO_CONTENT {
        if let Ok(cl) = HeaderValue::from_str(&body.len().to_string()) {
            map.insert(CONTENT_LENGTH, cl);
        }
    }
    resp
}

fn filtered_hop_by_hop_headers(source: &HeaderMap, preserve_upgrade: bool) -> HeaderMap {
    let mut headers = source.clone();
    if !preserve_upgrade {
        for value in source.get_all(CONNECTION) {
            if let Ok(text) = value.to_str() {
                for name in text.split(',') {
                    headers.remove(name.trim());
                }
            }
        }
        for name in [
            "connection",
            "keep-alive",
            "proxy-connection",
            "proxy-authenticate",
            "proxy-authorization",
            "te",
            "trailer",
            "transfer-encoding",
            "upgrade",
        ] {
            headers.remove(name);
        }
    } else {
        for name in [
            "keep-alive",
            "proxy-connection",
            "proxy-authenticate",
            "proxy-authorization",
            "te",
            "trailer",
            "transfer-encoding",
        ] {
            headers.remove(name);
        }
    }
    headers
}

fn extract_incoming_grant(headers: &HeaderMap) -> Option<String> {
    let auth_values: Vec<&HeaderValue> = headers.get_all(AUTHORIZATION).iter().collect();
    if !auth_values.is_empty() {
        if auth_values.len() > 1 {
            return None;
        }
        let raw = auth_values[0].to_str().ok()?;
        let mut parts = raw.split_whitespace();
        let scheme = parts.next()?;
        let token = parts.next()?;
        if parts.next().is_some() || !scheme.eq_ignore_ascii_case("bearer") {
            return None;
        }
        return Some(token.to_string());
    }
    let legacy_values: Vec<&HeaderValue> = headers.get_all("x-pdd-gateway-grant").iter().collect();
    if legacy_values.len() == 1 {
        let tok = legacy_values[0].to_str().ok()?.trim();
        if !tok.is_empty() {
            return Some(tok.to_string());
        }
    }
    None
}

fn has_exact_loopback_host(headers: &HeaderMap, expected_host: &str) -> bool {
    let values: Vec<&HeaderValue> = headers.get_all(HOST).iter().collect();
    if values.len() != 1 {
        return false;
    }
    values[0]
        .to_str()
        .ok()
        .is_some_and(|v| v.eq_ignore_ascii_case(expected_host))
}

fn has_upgrade_header(headers: &HeaderMap) -> bool {
    if headers.contains_key(UPGRADE) {
        return true;
    }
    headers.get_all(CONNECTION).iter().any(|v| {
        v.to_str().ok().is_some_and(|s| {
            s.split(',')
                .any(|tok| tok.trim().eq_ignore_ascii_case("upgrade"))
        })
    })
}

fn has_disallowed_cache_headers(headers: &HeaderMap) -> bool {
    for name in headers.keys() {
        let lower = name.as_str().to_ascii_lowercase();
        if matches!(lower.as_str(), "range" | "cookie" | "transfer-encoding") {
            return true;
        }
        if lower.starts_with("if-") && lower != "if-none-match" {
            return true;
        }
    }
    false
}

fn header_str(headers: &HeaderMap, name: &str) -> Option<String> {
    headers
        .get(name)
        .and_then(|v| v.to_str().ok())
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
}

fn is_private_0600_regular_file(path: &Path, uid: u32) -> bool {
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return false;
    }
    if metadata_uid(&meta) != uid {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if (meta.permissions().mode() & 0o777) != 0o600 {
            return false;
        }
    }
    true
}

impl ProxyState {
    fn invalidate_and_purge_sync(&self) {
        self.lease_valid.store(false, Ordering::SeqCst);
        if let (Some(ref cache_dir), Some(ref account_id)) = (&self.cache_dir, &self.account_id) {
            purge_account_in_dir(cache_dir, account_id);
        }
    }

    async fn invalidate_and_purge_async(self: &Arc<Self>) {
        self.lease_valid.store(false, Ordering::SeqCst);
        if let (Some(cache_dir), Some(account_id)) =
            (self.cache_dir.clone(), self.account_id.clone())
        {
            let _ = tokio::task::spawn_blocking(move || {
                purge_account_in_dir(&cache_dir, &account_id);
            })
            .await;
        }
    }

    async fn purge_plugins_async(self: &Arc<Self>) {
        if let (Some(cache_dir), Some(account_id)) =
            (self.cache_dir.clone(), self.account_id.clone())
        {
            let _ = tokio::task::spawn_blocking(move || {
                purge_plugins_in_dir(&cache_dir, &account_id);
            })
            .await;
        }
    }

    async fn mark_models_stale_async(self: &Arc<Self>) {
        if let (Some(cache_dir), Some(account_id)) =
            (self.cache_dir.clone(), self.account_id.clone())
        {
            let _ = tokio::task::spawn_blocking(move || {
                mark_models_stale_in_dir(&cache_dir, &account_id);
            })
            .await;
        }
    }

    fn verify_and_strip_nonce<'a>(&self, req_path: &'a str) -> Option<&'a str> {
        let rest = req_path.strip_prefix(PROXY_PREFIX_ROOT)?;
        let (candidate_nonce, tail) = match rest.split_once('/') {
            Some((n, t)) => (n, format!("/{t}")),
            None => (rest, "/".to_string()),
        };
        let _ = tail;
        if !constant_time_eq(candidate_nonce.as_bytes(), self.nonce.as_bytes()) {
            return None;
        }
        let after_nonce = &rest[candidate_nonce.len()..];
        if after_nonce.is_empty() {
            Some("/")
        } else if after_nonce.starts_with('/') {
            Some(after_nonce)
        } else {
            None
        }
    }

    fn verify_runtime_lease_binding(&self) -> bool {
        if !self.lease_valid.load(Ordering::SeqCst) {
            return false;
        }
        let Some(ref rt_dir) = self.runtime_dir else {
            return true;
        };
        let (Some(ref bound_lid), Some(ref bound_aid)) = (&self.lease_id, &self.account_id) else {
            return true;
        };
        let lease_path = rt_dir.join("lease.json");
        let Some(meta) = read_safe_json_regular_file(&lease_path, Some(self.uid)) else {
            self.lease_valid.store(false, Ordering::SeqCst);
            return false;
        };
        let same_lease = meta.get("invalidated").and_then(Value::as_bool) != Some(true)
            && meta.get("lease_id").and_then(Value::as_str) == Some(bound_lid.as_str())
            && meta.get("account_id").and_then(Value::as_str) == Some(bound_aid.as_str());
        if !same_lease {
            self.lease_valid.store(false, Ordering::SeqCst);
        }
        same_lease
    }

    fn verify_incoming_grant(&self, incoming: Option<&str>) -> bool {
        let Some(token) = incoming else {
            return false;
        };
        if constant_time_eq(token.as_bytes(), self.initial_grant.as_bytes()) {
            return true;
        }
        if let Ok(guard) = self.current_grant.read() {
            if constant_time_eq(token.as_bytes(), guard.as_bytes()) {
                return true;
            }
        }
        // Check if native Codex refreshed `0600` runtime auth.json for the SAME lease_id + account_id.
        if !self.verify_runtime_lease_binding() {
            return false;
        }
        let Some(ref rt_dir) = self.runtime_dir else {
            return false;
        };
        let auth_path = rt_dir.join("auth.json");
        if !is_private_0600_regular_file(&auth_path, self.uid) {
            return false;
        }
        let Some(auth_obj) = read_safe_json_regular_file(&auth_path, Some(self.uid)) else {
            return false;
        };
        let Some(refreshed) = auth_obj
            .get("tokens")
            .and_then(|t| t.get("access_token"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| s.starts_with("pddg_"))
        else {
            return false;
        };
        if constant_time_eq(token.as_bytes(), refreshed.as_bytes()) {
            remember_secret(refreshed);
            if let Ok(mut guard) = self.current_grant.write() {
                *guard = refreshed.to_string();
            }
            return true;
        }
        false
    }

    fn build_upstream_url(&self, rel_path: &str, query: Option<&str>) -> Option<Url> {
        if !rel_path.starts_with('/') || contains_ascii_control(rel_path) || rel_path.contains('\\')
        {
            return None;
        }
        if let Some(decoded) = decode_percent_strict(rel_path) {
            if contains_ascii_control(&decoded)
                || decoded.contains('\\')
                || decoded.split('/').any(|s| s == ".." || s == ".")
            {
                return None;
            }
        }
        let base = self.upstream_gateway_root.trim_end_matches('/');
        let full = match query.filter(|q| !q.is_empty()) {
            Some(q) => format!("{base}{rel_path}?{q}"),
            None => format!("{base}{rel_path}"),
        };
        let parsed = Url::parse(&full).ok()?;
        let parsed_origin = parsed
            .origin()
            .ascii_serialization()
            .trim_end_matches('/')
            .to_ascii_lowercase();
        if parsed_origin != self.upstream_origin || parsed.fragment().is_some() {
            return None;
        }
        if !parsed.as_str().starts_with(base) {
            return None;
        }
        Some(parsed)
    }

    async fn inspect_passthrough_response_headers(
        self: &Arc<Self>,
        status: StatusCode,
        headers: &HeaderMap,
    ) {
        let upstream_x_models_etag = header_str(headers, "x-models-etag");
        let cached_models_etag = self.cached_models_etag.read().ok().and_then(|g| g.clone());
        let status_u16 = status.as_u16();
        let eval_status = if status == StatusCode::SWITCHING_PROTOCOLS {
            // Inspect pre-101 WebSocket upgrade X-Models-Etag drift through the same predicate.
            200
        } else {
            status_u16
        };
        let decision = apply_codex_catalog_response(&ApplyCodexCatalogResponseInput {
            upstream_status: eval_status,
            cache_eligible: false,
            has_cached_entry: false,
            client_sent_if_none_match: false,
            client_if_none_match_matches_cached: false,
            is_streaming: false,
            is_json_content_type: false,
            body_bytes: None,
            has_error_field: false,
            has_valid_shape: false,
            has_signed_download_urls: false,
            has_secret_content: false,
            upstream_x_models_etag,
            cached_models_etag,
        });
        if decision.purge_account_cache {
            self.invalidate_and_purge_async().await;
        } else if decision.mark_models_stale {
            self.mark_models_stale_async().await;
        }
    }

    async fn handle_request(self: Arc<Self>, mut req: Request<Incoming>) -> Response<ProxyBody> {
        let req_path = req.uri().path().to_string();
        let req_query = req.uri().query().map(String::from);
        let stripped_path = self.verify_and_strip_nonce(&req_path).map(String::from);
        let proxy_nonce_valid = stripped_path.is_some();
        let host_is_loopback = has_exact_loopback_host(req.headers(), &self.expected_host);
        let has_origin_header = req.headers().contains_key("origin");
        let incoming_grant = extract_incoming_grant(req.headers());
        let bearer_grant_valid = self.verify_incoming_grant(incoming_grant.as_deref());

        if !proxy_nonce_valid || !bearer_grant_valid || !host_is_loopback || has_origin_header {
            return empty_response(StatusCode::FORBIDDEN);
        }

        let rel_path = stripped_path.unwrap_or_else(|| "/".to_string());
        let upgrade = has_upgrade_header(req.headers());
        if upgrade {
            return self
                .handle_websocket_upgrade(&mut req, &rel_path, req_query.as_deref())
                .await;
        }

        let lease_valid = self.verify_runtime_lease_binding();
        let cache_enabled = self.cache_dir.is_some();
        let has_req_body = !req.body().is_end_stream()
            || req
                .headers()
                .get(CONTENT_LENGTH)
                .and_then(|v| v.to_str().ok())
                .and_then(|s| s.trim().parse::<u64>().ok())
                .is_some_and(|n| n > 0)
            || req.headers().contains_key("transfer-encoding");
        let disallowed_hdrs = has_disallowed_cache_headers(req.headers());
        let client_if_none_match = header_str(req.headers(), "if-none-match");
        let client_version = header_str(req.headers(), "version");
        let openai_beta = header_str(req.headers(), "openai-beta");
        let now_unix_s = now_epoch_ms() / 1000;

        let mut plan_input = PlanCodexCatalogRequestInput {
            method: req.method().as_str().to_string(),
            path: rel_path.clone(),
            query: req_query.clone(),
            account_id: self.account_id.clone(),
            plan_type: self.plan_type.clone(),
            owner_solo_mode: self.owner_solo_mode,
            gateway_origin: self.upstream_origin.clone(),
            client_version,
            openai_beta,
            proxy_nonce_valid: true,
            bearer_grant_valid: true,
            host_is_loopback: true,
            has_origin_header: false,
            lease_valid,
            cache_enabled,
            has_request_body: has_req_body,
            has_upgrade_header: false,
            has_disallowed_request_headers: disallowed_hdrs,
            client_if_none_match: client_if_none_match.clone(),
            force_revalidate: false,
            in_flight_match: false,
            now_unix_s,
            cached_entry: None,
        };

        let initial_plan = plan_codex_catalog_request(&plan_input);
        if initial_plan.action == "reject_unauthenticated" {
            return empty_response(StatusCode::FORBIDDEN);
        }
        if initial_plan.purge_plugins_cache {
            self.purge_plugins_async().await;
            let resp = self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
            self.purge_plugins_async().await;
            return resp;
        }
        if !initial_plan.cache_eligible {
            return self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
        }

        let Some(cache_key) = initial_plan.cache_key.clone() else {
            return self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
        };
        let Some(canonical_path) = initial_plan.canonical_path.clone() else {
            return self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
        };
        let (Some(cache_dir), Some(account_id)) = (self.cache_dir.clone(), self.account_id.clone())
        else {
            return self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
        };

        // Read existing disk cache entry + epoch snapshot.
        let (disk_entry, epoch_snapshot) = {
            let dir = cache_dir.clone();
            let aid = account_id.clone();
            let ck = cache_key.clone();
            tokio::task::spawn_blocking(move || read_entry_and_epoch(&dir, &aid, &ck))
                .await
                .unwrap_or((None, EpochSnapshot::default()))
        };

        if let Some(ref entry) = disk_entry {
            if canonical_path == "/codex/models" {
                if let Some(tag) = entry.x_models_etag.clone().or_else(|| entry.etag.clone()) {
                    if let Ok(mut g) = self.cached_models_etag.write() {
                        *g = Some(tag);
                    }
                }
            }
        }

        plan_input.cached_entry = disk_entry.as_ref().map(DiskCacheEntry::to_meta);
        let plan_with_disk = plan_codex_catalog_request(&plan_input);

        match plan_with_disk.action.as_str() {
            "serve_fresh_304" => {
                if let Some(entry) = disk_entry {
                    let dir = cache_dir.clone();
                    let ck = cache_key.clone();
                    let _ = tokio::task::spawn_blocking(move || {
                        touch_entry_accessed(&dir, &ck, now_unix_s);
                    })
                    .await;
                    let mut hdrs = Vec::new();
                    if let Some(etag) = entry.etag {
                        hdrs.push(("etag".to_string(), etag));
                    }
                    if let Some(xme) = entry.x_models_etag {
                        hdrs.push(("x-models-etag".to_string(), xme));
                    }
                    if let Some(lm) = entry.last_modified {
                        hdrs.push(("last-modified".to_string(), lm));
                    }
                    return bytes_response(StatusCode::NOT_MODIFIED, &hdrs, Bytes::new());
                }
            }
            "serve_fresh_cache" => {
                if let Some(entry) = disk_entry {
                    let dir = cache_dir.clone();
                    let ck = cache_key.clone();
                    let _ = tokio::task::spawn_blocking(move || {
                        touch_entry_accessed(&dir, &ck, now_unix_s);
                    })
                    .await;
                    let hdrs = entry.safe_headers();
                    return bytes_response(
                        StatusCode::OK,
                        &hdrs,
                        Bytes::from(entry.body_utf8.into_bytes()),
                    );
                }
            }
            _ => {}
        }

        // Singleflight acquire: either become leader or wait for an existing leader.
        let leader_or_waiter = {
            let mut map = self.in_flight.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(existing) = map.get(&cache_key) {
                Err(Arc::clone(existing))
            } else {
                let slot = Arc::new(InFlightSlot::new());
                map.insert(cache_key.clone(), Arc::clone(&slot));
                Ok(LeaderGuard {
                    map: Arc::clone(&self.in_flight),
                    key: cache_key.clone(),
                    slot,
                    completed: false,
                })
            }
        };

        let leader_guard = match leader_or_waiter {
            Ok(guard) => guard,
            Err(waiter_slot) => match waiter_slot.wait().await {
                LeaderOutcome::SharedSafe200 {
                    body,
                    headers,
                    etag,
                } => {
                    if if_none_match_weak_matches(client_if_none_match.as_deref(), etag.as_deref())
                    {
                        let hdrs: Vec<(String, String)> = headers
                            .into_iter()
                            .filter(|(k, _)| {
                                matches!(k.as_str(), "etag" | "x-models-etag" | "last-modified")
                            })
                            .collect();
                        return bytes_response(StatusCode::NOT_MODIFIED, &hdrs, Bytes::new());
                    }
                    return bytes_response(StatusCode::OK, &headers, body);
                }
                LeaderOutcome::AuthFailed {
                    status,
                    body,
                    headers,
                } => {
                    return bytes_response(status, &headers, body);
                }
                LeaderOutcome::ForwardDirectly => {
                    return self
                        .forward_passthrough(req, &rel_path, req_query.as_deref())
                        .await;
                }
            },
        };

        // We are the singleflight leader: execute upstream catalog fetch or conditional revalidation.
        self.execute_catalog_leader(
            req,
            &rel_path,
            req_query.as_deref(),
            &canonical_path,
            &cache_key,
            &account_id,
            &cache_dir,
            disk_entry,
            epoch_snapshot,
            plan_with_disk.upstream_if_none_match.as_deref(),
            client_if_none_match.as_deref(),
            leader_guard,
        )
        .await
    }

    #[allow(clippy::too_many_arguments)]
    async fn execute_catalog_leader(
        self: &Arc<Self>,
        req: Request<Incoming>,
        rel_path: &str,
        req_query: Option<&str>,
        canonical_path: &str,
        cache_key: &str,
        account_id: &str,
        cache_dir: &Path,
        disk_entry: Option<DiskCacheEntry>,
        epoch_snapshot: EpochSnapshot,
        upstream_if_none_match: Option<&str>,
        client_if_none_match: Option<&str>,
        leader_guard: LeaderGuard,
    ) -> Response<ProxyBody> {
        let Some(url) = self.build_upstream_url(rel_path, req_query) else {
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            return empty_response(StatusCode::BAD_REQUEST);
        };
        let (parts, _body) = req.into_parts();
        let mut req_headers = filtered_hop_by_hop_headers(&parts.headers, false);
        req_headers.remove(HOST);
        req_headers.remove(IF_NONE_MATCH);
        req_headers.insert(ACCEPT_ENCODING, HeaderValue::from_static("gzip"));
        if let Some(inm) = upstream_if_none_match {
            if let Ok(val) = HeaderValue::from_str(inm) {
                req_headers.insert(IF_NONE_MATCH, val);
            }
        }

        let Ok(upstream) = self
            .upstream
            .request(Method::GET, url.clone())
            .headers(req_headers.clone())
            .send()
            .await
        else {
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            return empty_response(StatusCode::BAD_GATEWAY);
        };

        let status = upstream.status();
        let status_u16 = status.as_u16();
        let up_headers = upstream.headers().clone();

        // Handle 401/403 immediately.
        if matches!(status_u16, 401 | 403) {
            self.invalidate_and_purge_async().await;
            let body = upstream.bytes().await.unwrap_or_default();
            let resp_headers =
                header_map_to_pairs(&filtered_hop_by_hop_headers(&up_headers, false));
            leader_guard.complete(LeaderOutcome::AuthFailed {
                status,
                body: body.clone(),
                headers: resp_headers.clone(),
            });
            return bytes_response(status, &resp_headers, body);
        }

        // Handle 304 Not Modified conditional revalidation.
        if status == StatusCode::NOT_MODIFIED && upstream_if_none_match.is_some() {
            let now_unix_s = now_epoch_ms() / 1000;
            let new_etag = header_str(&up_headers, "etag");
            let new_x_models_etag = header_str(&up_headers, "x-models-etag");
            let new_last_modified = header_str(&up_headers, "last-modified");

            let refreshed = {
                let dir = cache_dir.to_path_buf();
                let aid = account_id.to_string();
                let cp = canonical_path.to_string();
                let ck = cache_key.to_string();
                let ne = new_etag.clone();
                let nx = new_x_models_etag.clone();
                let nl = new_last_modified.clone();
                tokio::task::spawn_blocking(move || {
                    refresh_entry_on_304_if_epoch_unchanged(
                        &dir,
                        &aid,
                        &cp,
                        &ck,
                        epoch_snapshot,
                        now_unix_s,
                        ne.as_deref(),
                        nx.as_deref(),
                        nl.as_deref(),
                    )
                })
                .await
                .ok()
                .flatten()
            };

            if let Some(entry) = refreshed {
                if canonical_path == "/codex/models" {
                    if let Some(tag) = entry.x_models_etag.clone().or_else(|| entry.etag.clone()) {
                        if let Ok(mut g) = self.cached_models_etag.write() {
                            *g = Some(tag);
                        }
                    }
                }
                let client_sent_inm = client_if_none_match.is_some();
                let client_matches =
                    if_none_match_weak_matches(client_if_none_match, entry.etag.as_deref());
                let decision = apply_codex_catalog_response(&ApplyCodexCatalogResponseInput {
                    upstream_status: 304,
                    cache_eligible: true,
                    has_cached_entry: true,
                    client_sent_if_none_match: client_sent_inm,
                    client_if_none_match_matches_cached: client_matches,
                    is_streaming: false,
                    is_json_content_type: true,
                    body_bytes: Some(entry.body_utf8.len() as i64),
                    has_error_field: false,
                    has_valid_shape: true,
                    has_signed_download_urls: false,
                    has_secret_content: false,
                    upstream_x_models_etag: new_x_models_etag,
                    cached_models_etag: None,
                });
                let safe_hdrs = entry.safe_headers();
                let body_bytes = Bytes::from(entry.body_utf8.into_bytes());
                leader_guard.complete(LeaderOutcome::SharedSafe200 {
                    body: body_bytes.clone(),
                    headers: safe_hdrs.clone(),
                    etag: entry.etag.clone(),
                });
                if decision.client_status == 304 {
                    let hdrs_304: Vec<(String, String)> = safe_hdrs
                        .into_iter()
                        .filter(|(k, _)| {
                            matches!(k.as_str(), "etag" | "x-models-etag" | "last-modified")
                        })
                        .collect();
                    return bytes_response(StatusCode::NOT_MODIFIED, &hdrs_304, Bytes::new());
                }
                return bytes_response(StatusCode::OK, &safe_hdrs, body_bytes);
            }

            // Cached body was purged mid-flight: perform ONE fresh uncached origin GET without If-None-Match.
            req_headers.remove(IF_NONE_MATCH);
            req_headers.remove(ACCEPT_ENCODING);
            if let Some(orig_ae) = parts.headers.get(ACCEPT_ENCODING) {
                req_headers.insert(ACCEPT_ENCODING, orig_ae.clone());
            }
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            let Ok(fresh_up) = self
                .upstream
                .request(Method::GET, url)
                .headers(req_headers)
                .send()
                .await
            else {
                return empty_response(StatusCode::BAD_GATEWAY);
            };
            let fresh_status = fresh_up.status();
            let fresh_headers = fresh_up.headers().clone();
            self.inspect_passthrough_response_headers(fresh_status, &fresh_headers)
                .await;
            return stream_upstream_response(fresh_status, &fresh_headers, fresh_up);
        }

        // Non-200 status (429, 5xx, etc.): pass straight through.
        if status != StatusCode::OK {
            self.inspect_passthrough_response_headers(status, &up_headers)
                .await;
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            return stream_upstream_response(status, &up_headers, upstream);
        }

        // Inspect streaming / content-type / content-encoding before buffering.
        let ct_str = header_str(&up_headers, "content-type");
        let ce_str = header_str(&up_headers, "content-encoding").map(|s| s.to_ascii_lowercase());
        let is_gzip = matches!(ce_str.as_deref(), Some("gzip" | "x-gzip"));
        let is_plain = ce_str.is_none() || ce_str.as_deref() == Some("identity");
        let is_streaming = is_streaming_content_type(ct_str.as_deref());
        let is_json = is_json_content_type(ct_str.as_deref());

        if is_streaming || !is_json || (!is_gzip && !is_plain) {
            self.inspect_passthrough_response_headers(status, &up_headers)
                .await;
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            return stream_upstream_response(status, &up_headers, upstream);
        }

        // Bounded read up to MAX_CACHE_ENTRY_BYTES + 1 so oversized payloads stream untouched.
        let mut raw_buf = Vec::new();
        let mut overflow = false;
        let mut stream = upstream.bytes_stream();
        while let Some(chunk_res) = stream.next().await {
            let Ok(chunk) = chunk_res else {
                leader_guard.complete(LeaderOutcome::ForwardDirectly);
                return empty_response(StatusCode::BAD_GATEWAY);
            };
            raw_buf.extend_from_slice(&chunk);
            if raw_buf.len() > MAX_CACHE_ENTRY_BYTES {
                overflow = true;
                break;
            }
        }

        if overflow {
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            let prefix = Bytes::from(raw_buf);
            let chained = futures_util::stream::once(async move { Ok(Frame::data(prefix)) })
                .chain(stream.map(|c| c.map(Frame::data)));
            let mut resp = Response::new(StreamBody::new(chained).boxed_unsync());
            *resp.status_mut() = status;
            *resp.headers_mut() = filtered_hop_by_hop_headers(&up_headers, false);
            return resp;
        }

        // Decompress gzip under strict 2 MiB decoded cap; fall back to raw passthrough on error/overflow.
        let decoded_bytes = if is_gzip {
            match gunzip_bounded(&raw_buf, MAX_CACHE_ENTRY_BYTES) {
                Some(b) => b,
                None => {
                    leader_guard.complete(LeaderOutcome::ForwardDirectly);
                    let raw_headers =
                        header_map_to_pairs(&filtered_hop_by_hop_headers(&up_headers, false));
                    return bytes_response(status, &raw_headers, Bytes::from(raw_buf));
                }
            }
        } else {
            raw_buf.clone()
        };

        let decoded_utf8 = String::from_utf8(decoded_bytes.clone()).ok();
        let parsed_json = decoded_utf8
            .as_deref()
            .and_then(|s| serde_json::from_str::<Value>(s).ok());

        let etag = header_str(&up_headers, "etag");
        let x_models_etag = header_str(&up_headers, "x-models-etag");
        let last_modified = header_str(&up_headers, "last-modified");
        let safe_ct = ct_str.unwrap_or_else(|| "application/json".to_string());

        let mut safe_headers = vec![("content-type".to_string(), safe_ct.clone())];
        if let Some(ref e) = etag {
            safe_headers.push(("etag".to_string(), e.clone()));
        }
        if let Some(ref x) = x_models_etag {
            safe_headers.push(("x-models-etag".to_string(), x.clone()));
        }
        if let Some(ref lm) = last_modified {
            safe_headers.push(("last-modified".to_string(), lm.clone()));
        }

        let (err_field, valid_shape, signed_urls, secret_content) = match parsed_json.as_ref() {
            Some(val) => (
                has_error_field(val),
                has_valid_catalog_shape(canonical_path, val),
                has_signed_download_urls(val),
                has_secret_content(val, &safe_headers),
            ),
            None => (false, false, false, false),
        };

        let cached_models_etag = self.cached_models_etag.read().ok().and_then(|g| g.clone());
        let decision = apply_codex_catalog_response(&ApplyCodexCatalogResponseInput {
            upstream_status: 200,
            cache_eligible: true,
            has_cached_entry: disk_entry.is_some(),
            client_sent_if_none_match: client_if_none_match.is_some(),
            client_if_none_match_matches_cached: false,
            is_streaming: false,
            is_json_content_type: true,
            body_bytes: Some(decoded_bytes.len() as i64),
            has_error_field: err_field,
            has_valid_shape: valid_shape,
            has_signed_download_urls: signed_urls,
            has_secret_content: secret_content,
            upstream_x_models_etag: x_models_etag.clone(),
            cached_models_etag,
        });

        if decision.store_cache {
            if let Some(body_utf8) = decoded_utf8 {
                let now_unix_s = now_epoch_ms() / 1000;
                let entry = DiskCacheEntry {
                    cache_key: cache_key.to_string(),
                    account_id: account_id.to_string(),
                    canonical_path: canonical_path.to_string(),
                    etag: etag.clone(),
                    x_models_etag: x_models_etag.clone(),
                    last_modified,
                    content_type: safe_ct,
                    fetched_at_unix_s: now_unix_s,
                    last_accessed_unix_s: now_unix_s,
                    stale: false,
                    body_utf8: body_utf8.clone(),
                };
                let dir = cache_dir.to_path_buf();
                let entry_for_write = entry.clone();
                let _ = tokio::task::spawn_blocking(move || {
                    store_entry_if_epoch_unchanged(&dir, &entry_for_write, epoch_snapshot)
                })
                .await;

                if canonical_path == "/codex/models" {
                    if let Some(tag) = x_models_etag.or_else(|| etag.clone()) {
                        if let Ok(mut g) = self.cached_models_etag.write() {
                            *g = Some(tag);
                        }
                    }
                }

                let body_out = Bytes::from(body_utf8.into_bytes());
                leader_guard.complete(LeaderOutcome::SharedSafe200 {
                    body: body_out.clone(),
                    headers: safe_headers.clone(),
                    etag: etag.clone(),
                });
                if if_none_match_weak_matches(client_if_none_match, etag.as_deref()) {
                    let hdrs_304: Vec<(String, String)> = safe_headers
                        .into_iter()
                        .filter(|(k, _)| {
                            matches!(k.as_str(), "etag" | "x-models-etag" | "last-modified")
                        })
                        .collect();
                    return bytes_response(StatusCode::NOT_MODIFIED, &hdrs_304, Bytes::new());
                }
                return bytes_response(StatusCode::OK, &safe_headers, body_out);
            }
        }

        if decision.mark_models_stale {
            self.mark_models_stale_async().await;
        }

        // Unsafe / rejected 200: do not store, do not share with waiters; serve uncompressed if we
        // requested gzip on the client's behalf, else pass raw bytes through untouched.
        leader_guard.complete(LeaderOutcome::ForwardDirectly);
        if is_gzip {
            let mut hdrs = filtered_hop_by_hop_headers(&up_headers, false);
            hdrs.remove(CONTENT_ENCODING);
            hdrs.remove(CONTENT_LENGTH);
            let pairs = header_map_to_pairs(&hdrs);
            bytes_response(StatusCode::OK, &pairs, Bytes::from(decoded_bytes))
        } else {
            let pairs = header_map_to_pairs(&filtered_hop_by_hop_headers(&up_headers, false));
            bytes_response(StatusCode::OK, &pairs, Bytes::from(raw_buf))
        }
    }

    async fn forward_passthrough(
        self: &Arc<Self>,
        req: Request<Incoming>,
        rel_path: &str,
        req_query: Option<&str>,
    ) -> Response<ProxyBody> {
        let Some(url) = self.build_upstream_url(rel_path, req_query) else {
            return empty_response(StatusCode::BAD_REQUEST);
        };
        let (parts, body) = req.into_parts();
        let mut headers = filtered_hop_by_hop_headers(&parts.headers, false);
        headers.remove(HOST);
        let request = self.upstream.request(parts.method, url).headers(headers);
        let request = if body.is_end_stream() {
            request
        } else {
            request.body(reqwest::Body::wrap_stream(BodyDataStream::new(body)))
        };
        let Ok(upstream) = request.send().await else {
            return empty_response(StatusCode::BAD_GATEWAY);
        };
        let status = upstream.status();
        let up_headers = upstream.headers().clone();
        self.inspect_passthrough_response_headers(status, &up_headers)
            .await;
        stream_upstream_response(status, &up_headers, upstream)
    }

    async fn handle_websocket_upgrade(
        self: &Arc<Self>,
        req: &mut Request<Incoming>,
        rel_path: &str,
        req_query: Option<&str>,
    ) -> Response<ProxyBody> {
        let Some(url) = self.build_upstream_url(rel_path, req_query) else {
            return empty_response(StatusCode::BAD_REQUEST);
        };
        let mut headers = filtered_hop_by_hop_headers(req.headers(), true);
        headers.remove(HOST);
        let Ok(upstream) = self
            .upstream_ws
            .request(req.method().clone(), url)
            .headers(headers)
            .send()
            .await
        else {
            return empty_response(StatusCode::BAD_GATEWAY);
        };
        let status = upstream.status();
        let up_headers = upstream.headers().clone();
        self.inspect_passthrough_response_headers(status, &up_headers)
            .await;

        if status != StatusCode::SWITCHING_PROTOCOLS {
            return stream_upstream_response(status, &up_headers, upstream);
        }

        let client_upgrade = hyper::upgrade::on(req);
        let mut resp_headers = filtered_hop_by_hop_headers(&up_headers, true);
        resp_headers.remove("alt-svc");
        tokio::spawn(async move {
            let (Ok(client_upgraded), Ok(mut upstream_upgraded)) =
                tokio::join!(client_upgrade, upstream.upgrade())
            else {
                return;
            };
            let mut client_io = TokioIo::new(client_upgraded);
            let _ = tokio::io::copy_bidirectional(&mut client_io, &mut upstream_upgraded).await;
        });

        let mut resp = empty_response(StatusCode::SWITCHING_PROTOCOLS);
        *resp.headers_mut() = resp_headers;
        resp
    }
}

fn stream_upstream_response(
    status: StatusCode,
    up_headers: &HeaderMap,
    upstream: reqwest::Response,
) -> Response<ProxyBody> {
    let mut headers = filtered_hop_by_hop_headers(up_headers, false);
    headers.remove("alt-svc");
    let stream = upstream.bytes_stream().map(|chunk| chunk.map(Frame::data));
    let mut resp = Response::new(StreamBody::new(stream).boxed_unsync());
    *resp.status_mut() = status;
    *resp.headers_mut() = headers;
    resp
}

fn header_map_to_pairs(map: &HeaderMap) -> Vec<(String, String)> {
    map.iter()
        .filter_map(|(k, v)| {
            v.to_str()
                .ok()
                .map(|vs| (k.as_str().to_string(), vs.to_string()))
        })
        .collect()
}

fn gunzip_bounded(compressed: &[u8], max_bytes: usize) -> Option<Vec<u8>> {
    let mut decoder = GzDecoder::new(compressed);
    let mut out = Vec::new();
    let limit = (max_bytes as u64).saturating_add(1);
    decoder.by_ref().take(limit).read_to_end(&mut out).ok()?;
    if out.len() > max_bytes {
        return None;
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use flate2::write::GzEncoder;
    use flate2::Compression;
    use std::sync::atomic::AtomicUsize;
    use tempfile::tempdir;

    #[test]
    fn replays_all_prompt_space_runtime_scenarios_1_to_1() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let files = [
            "test/runtime/codex-catalog-cache-and-telemetry.json",
            "test/runtime/codex-catalog-cache-and-telemetry.analytics.json",
            "test/runtime/codex-catalog-cache-and-telemetry.security.json",
        ];
        let mut total_steps = 0usize;
        let mut total_checks = 0usize;
        for rel in files {
            let raw = fs::read_to_string(root.join(rel)).unwrap();
            let doc: Value = serde_json::from_str(&raw).unwrap();
            let steps = doc["steps"].as_array().unwrap();
            let mut results: HashMap<String, Value> = HashMap::new();
            for step in steps {
                total_steps += 1;
                let id = step["id"].as_str().unwrap().to_string();
                let op = step["op"].as_str().unwrap();
                let resolved_input = resolve_step_refs(&step["input"], &results);
                let out_val = match op {
                    "plan_codex_catalog_request" => {
                        let inp: PlanCodexCatalogRequestInput =
                            serde_json::from_value(resolved_input).unwrap();
                        serde_json::to_value(plan_codex_catalog_request(&inp)).unwrap()
                    }
                    "apply_codex_catalog_response" => {
                        let inp: ApplyCodexCatalogResponseInput =
                            serde_json::from_value(resolved_input).unwrap();
                        serde_json::to_value(apply_codex_catalog_response(&inp)).unwrap()
                    }
                    "resolve_codex_analytics_flag" => {
                        let codex_args: Vec<String> =
                            serde_json::from_value(resolved_input["codex_args"].clone()).unwrap();
                        let env_analytics =
                            resolved_input.get("env_analytics").and_then(Value::as_str);
                        let cfg_enabled = resolved_input
                            .get("config_analytics_enabled")
                            .and_then(Value::as_bool);
                        serde_json::to_value(resolve_codex_analytics_flag(
                            &codex_args,
                            env_analytics,
                            cfg_enabled,
                        ))
                        .unwrap()
                    }
                    other => panic!("unexpected op {other}"),
                };

                if let Some(checks_obj) = step["checks"].as_object() {
                    for (_crit, assertions) in checks_obj {
                        for assertion in assertions.as_array().unwrap() {
                            total_checks += 1;
                            let ptr = assertion[1].as_str().unwrap();
                            let op_cmp = assertion[2].as_str().unwrap();
                            let expected = &assertion[3];
                            let actual = out_val.pointer(ptr).unwrap_or(&Value::Null);
                            assert_eq!(op_cmp, "=");
                            assert_eq!(
                                actual, expected,
                                "step {id} ({rel}) pointer {ptr} mismatch: out={out_val}"
                            );
                        }
                    }
                }
                results.insert(id, out_val);
            }
        }
        assert_eq!(total_steps, 32);
        assert!(total_checks >= 100);
    }

    fn resolve_step_refs(val: &Value, results: &HashMap<String, Value>) -> Value {
        match val {
            Value::Object(map) => {
                if map.len() == 1 {
                    if let Some(Value::String(spec)) = map.get("$step") {
                        if let Some((step_id, ptr)) = spec.split_once('#') {
                            return results[step_id]
                                .pointer(ptr)
                                .cloned()
                                .unwrap_or(Value::Null);
                        }
                    }
                }
                Value::Object(
                    map.iter()
                        .map(|(k, v)| (k.clone(), resolve_step_refs(v, results)))
                        .collect(),
                )
            }
            Value::Array(items) => Value::Array(
                items
                    .iter()
                    .map(|v| resolve_step_refs(v, results))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    #[test]
    fn analytics_flag_parses_toml_semantics_and_ignores_prose_and_value_flags() {
        let args = |parts: &[&str]| parts.iter().map(|s| s.to_string()).collect::<Vec<_>>();

        // Inline table syntax works and last CLI flag wins.
        let r1 = resolve_codex_analytics_flag(
            &args(&[
                "-c",
                "analytics={ enabled = false }",
                "--config=analytics.enabled=true",
                "exec",
                "hi",
            ]),
            Some("0"),
            Some(false),
        );
        assert_eq!(r1.effective_source, "cli");
        assert!(!r1.analytics_disabled);
        assert_eq!(r1.cli_override, None);

        // Unrelated global value flag `-m -c` must not trick scanner into treating next arg as `-c` value.
        let r2 = resolve_codex_analytics_flag(
            &args(&["-m", "-c", "analytics.enabled=true", "exec", "hi"]),
            Some("off"),
            None,
        );
        assert_eq!(r2.effective_source, "env");
        assert!(r2.analytics_disabled);
        assert_eq!(r2.cli_override.as_deref(), Some("analytics.enabled=false"));

        // String literal or nested table must not match top-level analytics.enabled.
        let r3 = resolve_codex_analytics_flag(
            &args(&[
                "-c",
                "note=\"analytics.enabled=true\"",
                "-c",
                "profiles.dev.analytics.enabled=true",
            ]),
            Some("false"),
            None,
        );
        assert_eq!(r3.effective_source, "env");
        assert_eq!(r3.cli_override.as_deref(), Some("analytics.enabled=false"));
    }

    #[test]
    fn safety_predicates_reject_signed_urls_and_secrets_without_prose_false_positives() {
        let benign_models = json!({
            "models": [
                {
                    "slug": "gpt-5",
                    "instructions": "Use ask-for-approval with disk-backed storage and Bearer token flow."
                }
            ]
        });
        assert!(has_valid_catalog_shape("/codex/models", &benign_models));
        assert!(!has_signed_download_urls(&benign_models));
        assert!(!has_secret_content(&benign_models, &[]));

        let signed = json!({
            "plugins": [
                { "id": "p1", "archive": "https://cdn.example.invalid/p1.tgz?X-Amz-Signature=abc123" }
            ]
        });
        assert!(has_valid_catalog_shape("/ps/plugins/installed", &signed));
        assert!(has_signed_download_urls(&signed));

        let secret = json!({
            "models": [{ "slug": "gpt-5", "note": "leaked pddg_abcdef1234567890" }]
        });
        assert!(has_secret_content(&secret, &[]));
    }

    #[test]
    fn live_loopback_proxy_caches_gzip_dedupes_revalidates_304_purges_401_and_tunnels_websocket() {
        let tmp = tempdir().unwrap();
        let state_dir = tmp.path().join("state");
        fs::create_dir_all(&state_dir).unwrap();

        let models_hits = Arc::new(AtomicUsize::new(0));
        let reval_304_hits = Arc::new(AtomicUsize::new(0));
        let force_401 = Arc::new(AtomicBool::new(false));
        let models_hits_c = Arc::clone(&models_hits);
        let reval_hits_c = Arc::clone(&reval_304_hits);
        let force_401_c = Arc::clone(&force_401);

        // Start a real async upstream HTTP/1.1 + WebSocket test server.
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let std_up = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        std_up.set_nonblocking(true).unwrap();
        let up_port = std_up.local_addr().unwrap().port();
        let (up_stop_tx, mut up_stop_rx) = oneshot::channel::<()>();
        let up_thread = thread::spawn(move || {
            rt.block_on(async move {
                let listener = TcpListener::from_std(std_up).unwrap();
                loop {
                    let res = tokio::select! {
                        _ = &mut up_stop_rx => break,
                        r = listener.accept() => r,
                    };
                    let Ok((sock, _)) = res else { continue };
                    let mh = Arc::clone(&models_hits_c);
                    let rh = Arc::clone(&reval_hits_c);
                    let f401 = Arc::clone(&force_401_c);
                    tokio::spawn(async move {
                        let _ = http1::Builder::new()
                            .serve_connection(
                                TokioIo::new(sock),
                                service_fn(move |mut req: Request<Incoming>| {
                                    let mh = Arc::clone(&mh);
                                    let rh = Arc::clone(&rh);
                                    let f401 = Arc::clone(&f401);
                                    async move {
                                        let path = req.uri().path().to_string();
                                        if f401.load(Ordering::SeqCst) {
                                            return Ok::<_, Infallible>(empty_response(
                                                StatusCode::UNAUTHORIZED,
                                            ));
                                        }
                                        if path.ends_with("/codex/responses")
                                            && req.headers().contains_key(UPGRADE)
                                        {
                                            let upg = hyper::upgrade::on(&mut req);
                                            tokio::spawn(async move {
                                                if let Ok(upgraded) = upg.await {
                                                    let mut io = TokioIo::new(upgraded);
                                                    let mut buf = [0u8; 64];
                                                    if let Ok(n) = tokio::io::AsyncReadExt::read(
                                                        &mut io, &mut buf,
                                                    )
                                                    .await
                                                    {
                                                        let _ =
                                                            tokio::io::AsyncWriteExt::write_all(
                                                                &mut io,
                                                                &buf[..n],
                                                            )
                                                            .await;
                                                    }
                                                }
                                            });
                                            let mut r =
                                                empty_response(StatusCode::SWITCHING_PROTOCOLS);
                                            r.headers_mut().insert(
                                                UPGRADE,
                                                HeaderValue::from_static("websocket"),
                                            );
                                            r.headers_mut().insert(
                                                CONNECTION,
                                                HeaderValue::from_static("Upgrade"),
                                            );
                                            r.headers_mut().insert(
                                                "sec-websocket-accept",
                                                HeaderValue::from_static("test-accept"),
                                            );
                                            r.headers_mut().insert(
                                                "x-models-etag",
                                                HeaderValue::from_static("W/\"ws-v2\""),
                                            );
                                            return Ok(r);
                                        }
                                        if path.ends_with("/codex/models") {
                                            // Slight delay so concurrent requests coalesce via singleflight.
                                            tokio::time::sleep(Duration::from_millis(60)).await;
                                            let inm = req
                                                .headers()
                                                .get(IF_NONE_MATCH)
                                                .and_then(|v| v.to_str().ok())
                                                .map(String::from);
                                            if inm.as_deref() == Some("W/\"m-v1\"") {
                                                rh.fetch_add(1, Ordering::SeqCst);
                                                return Ok(bytes_response(
                                                    StatusCode::NOT_MODIFIED,
                                                    &[("etag".into(), "W/\"m-v1\"".into())],
                                                    Bytes::new(),
                                                ));
                                            }
                                            mh.fetch_add(1, Ordering::SeqCst);
                                            let body =
                                                br#"{"models":[{"slug":"gpt-5.4","name":"GPT"}]}"#;
                                            let mut gz =
                                                GzEncoder::new(Vec::new(), Compression::default());
                                            gz.write_all(body).unwrap();
                                            let compressed = gz.finish().unwrap();
                                            return Ok(bytes_response(
                                                StatusCode::OK,
                                                &[
                                                    (
                                                        "content-type".into(),
                                                        "application/json".into(),
                                                    ),
                                                    ("content-encoding".into(), "gzip".into()),
                                                    ("etag".into(), "W/\"m-v1\"".into()),
                                                    ("x-models-etag".into(), "W/\"m-v1\"".into()),
                                                ],
                                                Bytes::from(compressed),
                                            ));
                                        }
                                        Ok(empty_response(StatusCode::NOT_FOUND))
                                    }
                                }),
                            )
                            .with_upgrades()
                            .await;
                    });
                }
            });
        });

        let mut env = BTreeMap::new();
        env.insert(
            "PDD_STATE_DIR".to_string(),
            state_dir.to_string_lossy().into_owned(),
        );
        let grant = "pddg_lse_proxy_test_grant";
        let mut stderr = Vec::new();
        let proxy = CodexCatalogProxy::start(
            CodexCatalogProxyConfig {
                upstream_backend_api_url: format!(
                    "http://127.0.0.1:{up_port}/v1/codex-gateway/backend-api"
                ),
                lease_id: Some("lse_proxy_1".into()),
                account_id: Some("acc_proxy_1".into()),
                plan_type: Some("pro".into()),
                owner_solo_mode: false,
                grant_token: grant.into(),
                runtime_dir: None,
                env: env.clone(),
            },
            &mut stderr,
        )
        .unwrap();
        assert!(
            stderr.is_empty(),
            "stderr={}",
            String::from_utf8_lossy(&stderr)
        );

        let client = reqwest::blocking::Client::builder()
            .no_proxy()
            .no_gzip()
            .build()
            .unwrap();
        let models_url = format!(
            "{}/codex/models?client_version=0.179.0",
            proxy.local_backend_api_url()
        );

        // 1. Reject spoofed caller (bad grant, browser Origin, bad nonce).
        let r_bad_grant = client
            .get(&models_url)
            .bearer_auth("pddg_wrong")
            .send()
            .unwrap();
        assert_eq!(r_bad_grant.status(), 403);
        let r_origin = client
            .get(&models_url)
            .bearer_auth(grant)
            .header("Origin", "https://evil.example")
            .send()
            .unwrap();
        assert_eq!(r_origin.status(), 403);

        // 2. Two concurrent startup fetches coalesce via singleflight -> 1 upstream hit!
        let u1 = models_url.clone();
        let u2 = models_url.clone();
        let c1 = client.clone();
        let c2 = client.clone();
        let t1 = thread::spawn(move || c1.get(&u1).bearer_auth(grant).send().unwrap());
        let t2 = thread::spawn(move || c2.get(&u2).bearer_auth(grant).send().unwrap());
        let resp1 = t1.join().unwrap();
        let resp2 = t2.join().unwrap();
        assert_eq!(resp1.status(), 200);
        assert_eq!(resp2.status(), 200);
        assert!(resp1.headers().get(CONTENT_ENCODING).is_none());
        assert_eq!(
            resp1.text().unwrap(),
            r#"{"models":[{"slug":"gpt-5.4","name":"GPT"}]}"#
        );
        assert_eq!(
            resp2.text().unwrap(),
            r#"{"models":[{"slug":"gpt-5.4","name":"GPT"}]}"#
        );
        assert_eq!(models_hits.load(Ordering::SeqCst), 1);

        // 3. Follow-up request serves fresh local disk cache (0 additional upstream hits).
        let resp3 = client.get(&models_url).bearer_auth(grant).send().unwrap();
        assert_eq!(resp3.status(), 200);
        assert_eq!(models_hits.load(Ordering::SeqCst), 1);

        // 4. WebSocket upgrade tunnels bidirectionally AND detects changed X-Models-Etag ("ws-v2") -> marks models stale!
        let ws_url = Url::parse(&format!(
            "{}/codex/responses",
            proxy.local_backend_api_url()
        ))
        .unwrap();
        let port = ws_url.port().unwrap();
        let mut raw_sock = std::net::TcpStream::connect(("127.0.0.1", port)).unwrap();
        raw_sock
            .set_read_timeout(Some(Duration::from_secs(3)))
            .unwrap();
        let ws_req = format!(
            "GET {} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nAuthorization: Bearer {grant}\r\nConnection: Upgrade\r\nUpgrade: websocket\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n",
            ws_url.path()
        );
        raw_sock.write_all(ws_req.as_bytes()).unwrap();
        let mut hdr_buf = Vec::new();
        let mut byte = [0u8; 1];
        while !hdr_buf.ends_with(b"\r\n\r\n") {
            raw_sock.read_exact(&mut byte).unwrap();
            hdr_buf.push(byte[0]);
        }
        let hdr_text = String::from_utf8_lossy(&hdr_buf);
        assert!(hdr_text.starts_with("HTTP/1.1 101"), "{hdr_text}");
        raw_sock.write_all(b"ping-ws").unwrap();
        let mut echo = [0u8; 7];
        raw_sock.read_exact(&mut echo).unwrap();
        assert_eq!(&echo, b"ping-ws");
        drop(raw_sock);

        // 5. Next /codex/models request sees stale entry (marked by WS X-Models-Etag!) -> sends If-None-Match -> upstream 304 -> client gets 200!
        let resp4 = client.get(&models_url).bearer_auth(grant).send().unwrap();
        assert_eq!(resp4.status(), 200);
        assert_eq!(
            resp4.text().unwrap(),
            r#"{"models":[{"slug":"gpt-5.4","name":"GPT"}]}"#
        );
        assert_eq!(reval_304_hits.load(Ordering::SeqCst), 1);

        // 6. Upstream 401 immediately purges account cache & disables caching while keeping passthrough working.
        force_401.store(true, Ordering::SeqCst);
        let resp5 = client
            .get(format!("{}/wham/usage", proxy.local_backend_api_url()))
            .bearer_auth(grant)
            .send()
            .unwrap();
        assert_eq!(resp5.status(), 401);
        assert!(!proxy.state.lease_valid.load(Ordering::SeqCst));
        let remaining_entries: Vec<_> = fs::read_dir(codex_cache_dir_path(&env))
            .unwrap()
            .flatten()
            .filter(|e| {
                let n = e.file_name().to_string_lossy().into_owned();
                n.ends_with(".json") && n != CACHE_EPOCHS_FILE
            })
            .collect();
        assert!(remaining_entries.is_empty());

        drop(proxy);
        let _ = up_stop_tx.send(());
        let _ = up_thread.join();
    }
}
