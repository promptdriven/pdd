// Prompt: prompts/cli/pdd-codex.prompt.md

//! Per-session loopback HTTP/1.1 + WebSocket proxy, per-account disk catalog cache,
//! singleflight deduplication, conditional `If-None-Match` -> `304` revalidation,
//! and explicit `PDD_CODEX_ANALYTICS` configuration resolution for `pdd codex`.

use crate::core::lock::{with_directory_lock, DirectoryLockOptions};
use crate::core::toml_codec::parse_codex_toml_quiet;
use crate::core::types::now_epoch_ms;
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
    assert_safe_private_dir, current_uid, open_options_nofollow, resolve_pdd_state_base,
    unlink_quiet, write_atomic_private,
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

mod cache;
mod server;
#[cfg(test)]
mod tests;

pub use cache::{
    codex_cache_dir_path, purge_all_codex_catalog_cache, purge_codex_catalog_cache_for_account,
    purge_codex_catalog_cache_for_account_checked,
};
pub use server::{CodexCatalogProxy, CodexCatalogProxyConfig};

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

// Local copies of the hardened readers so the proxy never depends on `wrappers`.
fn metadata_uid(meta: &fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        meta.uid()
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0
    }
}

fn read_safe_json_regular_file(
    file_path: &Path,
    expected_uid: Option<u32>,
) -> Option<Map<String, Value>> {
    let st = fs::symlink_metadata(file_path).ok()?;
    if st.file_type().is_symlink() || !st.file_type().is_file() {
        return None;
    }
    if expected_uid.is_some_and(|uid| metadata_uid(&st) != uid) {
        return None;
    }
    let mut ropts = fs::OpenOptions::new();
    ropts.read(true);
    open_options_nofollow(&mut ropts);
    let mut file = ropts.open(file_path).ok()?;
    let fst = file.metadata().ok()?;
    if !fst.file_type().is_file() || expected_uid.is_some_and(|uid| metadata_uid(&fst) != uid) {
        return None;
    }
    let mut content = String::new();
    file.read_to_string(&mut content).ok()?;
    serde_json::from_str::<Value>(&content)
        .ok()?
        .as_object()
        .cloned()
}
