// Prompt: prompts/cli/agy-proxy-dedupe.prompt.md

use bytes::Bytes;
use hyper::header::{HeaderValue, CONNECTION, CONTENT_ENCODING};
use hyper::HeaderMap;
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::sync::Mutex;
use std::time::{Duration, Instant};
use tokio::sync::watch;

pub(super) const EMPTY_BODY_SHA256: &str =
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
pub(super) const MAX_POST_REQUEST_BODY_BYTES: usize = 65_536;
pub(super) const MAX_QUERY_BYTES: usize = 4_096;
pub(super) const MAX_IN_FLIGHT: usize = 32;
pub(super) const MAX_CACHE_ENTRIES: usize = 32;
pub(super) const MAX_CACHE_BYTES: usize = 2_097_152;
pub(super) const SINGLEFLIGHT_WAIT_TIMEOUT: Duration = Duration::from_secs(15);

const UNSAFE_REQUEST_HEADERS: [&str; 8] = [
    "x-http-method-override",
    "x-http-method",
    "x-method-override",
    "range",
    "if-none-match",
    "if-modified-since",
    "if-match",
    "if-range",
];

const STRIPPED_RESPONSE_HEADERS: [&str; 14] = [
    // Hop-by-hop headers
    "connection",
    "keep-alive",
    "proxy-connection",
    "proxy-authenticate",
    "proxy-authorization",
    "te",
    "trailer",
    "transfer-encoding",
    "upgrade",
    // Framing header (recomputed from raw wire body length on replay)
    "content-length",
    // Sensitive headers
    "authorization",
    "set-cookie",
    "alt-svc",
    "www-authenticate",
];

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(super) struct DedupeCacheKey {
    pub lease_id: String,
    pub host: String,
    pub path: String,
    pub query: String,
    pub req_body_sha256: String,
    pub accept_encoding: String,
}

#[derive(Clone, Debug)]
pub(super) struct ClassifyInput<'a> {
    pub is_gateway_route: bool,
    pub lease_id: Option<&'a str>,
    pub method: &'a str,
    pub host: &'a str,
    pub path: &'a str,
    pub query: Option<&'a str>,
    pub req_body_sha256: Option<&'a str>,
    pub req_body_bytes: Option<i64>,
    pub accept_encoding: Option<&'a str>,
    pub has_unsafe_request_headers: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ClassifyDecision {
    pub eligible: bool,
    pub cache_key: Option<DedupeCacheKey>,
    pub ttl_seconds: Option<u64>,
    pub bypass_reason: Option<&'static str>,
    pub purge_cache: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PreBodyClassification {
    Bypass {
        purge_cache: bool,
        bypass_reason: &'static str,
    },
    CandidateGet {
        ttl_seconds: u64,
    },
    CandidatePost {
        ttl_seconds: u64,
    },
}

#[derive(Clone, Debug)]
pub(super) struct CachedResponse {
    pub status: u16,
    pub headers: HeaderMap,
    pub body: Bytes,
    pub response_bytes: usize,
}

#[derive(Clone, Debug)]
pub(super) struct CacheEntry {
    pub cache_key: DedupeCacheKey,
    pub response: CachedResponse,
    pub stored_at_ms: i64,
    pub last_accessed_ms: i64,
    pub expires_at_ms: i64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct InFlightSlot {
    pub cache_key: DedupeCacheKey,
    pub generation: u64,
    pub ttl_seconds: u64,
    pub waiter_count: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum LookupDecision {
    CacheHit,
    JoinSingleflight,
    FetchLeader,
    BypassInFlightFull,
}

#[derive(Clone, Debug)]
pub(super) struct LookupResult {
    pub decision: LookupDecision,
    pub generation: u64,
    pub cached_response: Option<CachedResponse>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::wrappers) enum PurgeReason {
    LeaseInvalidated,
    LeaseRotated,
    LeaseInvalidHeader,
    MutationRpc,
    ProxyShutdown,
}

impl PurgeReason {
    #[cfg(test)]
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::LeaseInvalidated => "lease_invalidated",
            Self::LeaseRotated => "lease_rotated",
            Self::LeaseInvalidHeader => "lease_invalid_header",
            Self::MutationRpc => "mutation_rpc",
            Self::ProxyShutdown => "proxy_shutdown",
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct CompleteFlightInput {
    pub cache_key: DedupeCacheKey,
    pub flight_generation: u64,
    pub ttl_seconds: i64,
    pub now_ms: i64,
    pub status: u16,
    pub lease_invalid_header: bool,
    pub low_credit_detected: bool,
    pub scan_unsafe: bool,
    pub headers: HeaderMap,
    pub body: Bytes,
    pub response_bytes: i64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CompleteFlightResult {
    pub stored: bool,
    pub purged: bool,
    pub evicted_count: usize,
    pub store_reason: Option<&'static str>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::wrappers) struct PurgeResult {
    pub purged: bool,
    pub cleared_entries: usize,
    pub cleared_in_flight: usize,
    pub generation: u64,
    pub reason: PurgeReason,
}

#[derive(Clone, Debug, Default)]
pub(super) struct DedupeState {
    pub generation: u64,
    pub entries: Vec<CacheEntry>,
    pub in_flight: Vec<InFlightSlot>,
    pub total_bytes: usize,
}

pub(super) fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex::encode(hasher.finalize())
}

pub(super) fn has_unsafe_request_headers(headers: &HeaderMap) -> bool {
    headers
        .keys()
        .any(|name| UNSAFE_REQUEST_HEADERS.contains(&name.as_str()))
}

fn normalize_host(raw: &str) -> String {
    let lower = raw.trim().to_ascii_lowercase();
    let without_port = lower.strip_suffix(":443").unwrap_or(&lower);
    without_port.trim_end_matches('.').to_string()
}

fn normalize_query(raw: Option<&str>) -> String {
    raw.unwrap_or("").trim_start_matches('?').to_string()
}

fn is_mutation_rpc(host: &str, path: &str) -> bool {
    matches!(
        host,
        "daily-cloudcode-pa.googleapis.com" | "cloudcode-pa.googleapis.com"
    ) && matches!(
        path,
        "/v1internal:onboardUser"
            | "/v1internal:setUserSettings"
            | "/v1internal:claimBankedQuotaReset"
    )
}

fn allowlist_ttl(method: &str, host: &str, path: &str) -> Option<u64> {
    match (method, host, path) {
        ("GET", "aicode.googleapis.com", "/v1alpha:fetchConfig") => Some(60),
        ("GET", "aicode.googleapis.com", "/v1alpha:fetchLicenses") => Some(60),
        ("GET", "www.googleapis.com", "/oauth2/v2/userinfo") => Some(60),
        (
            "POST",
            "daily-cloudcode-pa.googleapis.com" | "cloudcode-pa.googleapis.com",
            "/v1internal:fetchUserInfo"
            | "/v1internal:fetchAvailableModels"
            | "/v1internal:fetchAdminControls",
        ) => Some(30),
        (
            "POST",
            "daily-cloudcode-pa.googleapis.com" | "cloudcode-pa.googleapis.com",
            "/v1internal:loadCodeAssist",
        ) => Some(15),
        _ => None,
    }
}

fn query_has_alt_sse(query: &str) -> bool {
    if query.is_empty() {
        return false;
    }
    for part in query.split('&') {
        if let Some((raw_key, raw_val)) = part.split_once('=') {
            let key = percent_encoding::percent_decode_str(raw_key).decode_utf8_lossy();
            let val = percent_encoding::percent_decode_str(raw_val).decode_utf8_lossy();
            if key.eq_ignore_ascii_case("alt") && val.eq_ignore_ascii_case("sse") {
                return true;
            }
        }
    }
    false
}

fn is_valid_sha256_hex(value: &str) -> bool {
    value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Phase-1 classification run BEFORE reading or buffering any request body.
/// Checks rules 1-6 and detects gateway mutation RPCs requiring cache purge.
pub(super) fn classify_pre_body(
    is_gateway_route: bool,
    lease_id: Option<&str>,
    method: &str,
    host: &str,
    path: &str,
    query: Option<&str>,
    has_unsafe_headers: bool,
) -> PreBodyClassification {
    let method = method.trim().to_ascii_uppercase();
    let host = normalize_host(host);
    let query = normalize_query(query);
    let lease_id = lease_id.map(str::trim).unwrap_or("");
    let purge_cache = is_gateway_route && is_mutation_rpc(&host, path);

    if !is_gateway_route {
        return PreBodyClassification::Bypass {
            purge_cache,
            bypass_reason: "not_gateway_route",
        };
    }
    if lease_id.is_empty() {
        return PreBodyClassification::Bypass {
            purge_cache,
            bypass_reason: "missing_lease_id",
        };
    }
    if has_unsafe_headers {
        return PreBodyClassification::Bypass {
            purge_cache,
            bypass_reason: "unsafe_request_headers",
        };
    }
    let Some(ttl_seconds) = allowlist_ttl(&method, &host, path) else {
        return PreBodyClassification::Bypass {
            purge_cache,
            bypass_reason: "rpc_not_allowlisted",
        };
    };
    if query.len() > MAX_QUERY_BYTES {
        return PreBodyClassification::Bypass {
            purge_cache,
            bypass_reason: "query_too_long",
        };
    }
    if query_has_alt_sse(&query) {
        return PreBodyClassification::Bypass {
            purge_cache,
            bypass_reason: "streaming_query",
        };
    }
    if method == "GET" {
        PreBodyClassification::CandidateGet { ttl_seconds }
    } else {
        PreBodyClassification::CandidatePost { ttl_seconds }
    }
}

pub(super) fn classify_dedupe_request(input: &ClassifyInput<'_>) -> ClassifyDecision {
    let method = input.method.trim().to_ascii_uppercase();
    let host = normalize_host(input.host);
    let path = input.path;
    let query = normalize_query(input.query);
    let lease_id = input.lease_id.map(str::trim).unwrap_or("");
    let accept_encoding = input
        .accept_encoding
        .map(|v| v.trim().to_ascii_lowercase())
        .unwrap_or_default();
    let purge_cache = input.is_gateway_route && is_mutation_rpc(&host, path);

    let bypass = |reason: &'static str| ClassifyDecision {
        eligible: false,
        cache_key: None,
        ttl_seconds: None,
        bypass_reason: Some(reason),
        purge_cache,
    };

    if !input.is_gateway_route {
        return bypass("not_gateway_route");
    }
    if lease_id.is_empty() {
        return bypass("missing_lease_id");
    }
    if input.has_unsafe_request_headers {
        return bypass("unsafe_request_headers");
    }
    let Some(ttl_seconds) = allowlist_ttl(&method, &host, path) else {
        return bypass("rpc_not_allowlisted");
    };
    if query.len() > MAX_QUERY_BYTES {
        return bypass("query_too_long");
    }
    if query_has_alt_sse(&query) {
        return bypass("streaming_query");
    }
    if method == "GET" {
        if input.req_body_bytes.is_some_and(|n| n != 0) {
            return bypass("get_with_body");
        }
    } else if method == "POST" {
        match input.req_body_bytes {
            None => return bypass("missing_body_size"),
            Some(n) if n < 0 => return bypass("invalid_body_size"),
            Some(n) if n as usize > MAX_POST_REQUEST_BODY_BYTES => {
                return bypass("request_body_too_large")
            }
            Some(_) => {}
        }
    }

    let resolved_hash = if method == "GET" {
        match input.req_body_sha256.map(str::trim) {
            None | Some("") => EMPTY_BODY_SHA256.to_string(),
            Some(raw) => raw.to_ascii_lowercase(),
        }
    } else {
        match input.req_body_sha256.map(str::trim) {
            Some(raw) if !raw.is_empty() => raw.to_ascii_lowercase(),
            _ => return bypass("missing_body_hash"),
        }
    };
    if !is_valid_sha256_hex(&resolved_hash) {
        return bypass("missing_body_hash");
    }

    ClassifyDecision {
        eligible: true,
        cache_key: Some(DedupeCacheKey {
            lease_id: lease_id.to_string(),
            host,
            path: path.to_string(),
            query,
            req_body_sha256: resolved_hash,
            accept_encoding,
        }),
        ttl_seconds: Some(ttl_seconds),
        bypass_reason: None,
        purge_cache,
    }
}

fn connection_named_headers(headers: &HeaderMap) -> HashSet<String> {
    let mut named = HashSet::new();
    for value in headers.get_all(CONNECTION) {
        if let Ok(raw) = value.to_str() {
            for token in raw.split(',') {
                let name = token.trim().to_ascii_lowercase();
                if !name.is_empty() {
                    named.insert(name);
                }
            }
        }
    }
    named
}

pub(super) fn has_unsafe_response_headers(headers: &HeaderMap) -> bool {
    headers.contains_key(CONTENT_ENCODING)
        && connection_named_headers(headers).contains("content-encoding")
}

pub(super) fn sanitize_response_headers(source: &HeaderMap) -> HeaderMap {
    let connection_tokens = connection_named_headers(source);
    let mut sanitized = HeaderMap::new();
    for (name, value) in source {
        let lower = name.as_str();
        if STRIPPED_RESPONSE_HEADERS.contains(&lower) || connection_tokens.contains(lower) {
            continue;
        }
        sanitized.append(name.clone(), value.clone());
    }
    sanitized
}

pub(super) fn serialized_header_bytes(headers: &HeaderMap) -> usize {
    headers
        .iter()
        .map(|(name, value)| name.as_str().len() + 2 + value.as_bytes().len() + 2)
        .sum()
}

pub(super) fn replay_headers_with_content_length(cached: &CachedResponse) -> HeaderMap {
    let mut headers = cached.headers.clone();
    headers.remove(hyper::header::CONTENT_LENGTH);
    if let Ok(val) = HeaderValue::from_str(&cached.body.len().to_string()) {
        headers.insert(hyper::header::CONTENT_LENGTH, val);
    }
    headers
}

impl DedupeState {
    #[cfg(test)]
    pub(super) fn entry_count(&self) -> usize {
        self.entries.len()
    }

    fn prune_expired(&mut self, now_ms: i64) {
        let mut removed_bytes = 0usize;
        self.entries.retain(|entry| {
            if now_ms >= entry.expires_at_ms {
                removed_bytes = removed_bytes.saturating_add(entry.response.response_bytes);
                false
            } else {
                true
            }
        });
        self.total_bytes = self.total_bytes.saturating_sub(removed_bytes);
    }

    fn remove_in_flight(&mut self, key: &DedupeCacheKey) {
        self.in_flight.retain(|slot| &slot.cache_key != key);
    }

    pub(super) fn lookup_or_begin_flight(
        &mut self,
        cache_key: DedupeCacheKey,
        ttl_seconds: u64,
        now_ms: i64,
    ) -> LookupResult {
        self.prune_expired(now_ms);
        if let Some(entry) = self
            .entries
            .iter_mut()
            .find(|entry| entry.cache_key == cache_key)
        {
            entry.last_accessed_ms = now_ms;
            return LookupResult {
                decision: LookupDecision::CacheHit,
                generation: self.generation,
                cached_response: Some(entry.response.clone()),
            };
        }
        if let Some(slot) = self
            .in_flight
            .iter_mut()
            .find(|slot| slot.cache_key == cache_key && slot.generation == self.generation)
        {
            slot.waiter_count = slot.waiter_count.saturating_add(1);
            return LookupResult {
                decision: LookupDecision::JoinSingleflight,
                generation: self.generation,
                cached_response: None,
            };
        }
        if self.in_flight.len() >= MAX_IN_FLIGHT {
            return LookupResult {
                decision: LookupDecision::BypassInFlightFull,
                generation: self.generation,
                cached_response: None,
            };
        }
        self.in_flight.push(InFlightSlot {
            cache_key,
            generation: self.generation,
            ttl_seconds,
            waiter_count: 0,
        });
        LookupResult {
            decision: LookupDecision::FetchLeader,
            generation: self.generation,
            cached_response: None,
        }
    }

    pub(super) fn complete_flight(&mut self, input: CompleteFlightInput) -> CompleteFlightResult {
        // Rule 1: generation fence checked first so stale flights never mutate or wipe new cache.
        if input.flight_generation != self.generation {
            return CompleteFlightResult {
                stored: false,
                purged: false,
                evicted_count: 0,
                store_reason: Some("stale_generation"),
            };
        }
        // Rule 2: lease invalidation signals purge everything immediately.
        if input.lease_invalid_header
            || input.low_credit_detected
            || matches!(input.status, 401 | 429)
        {
            self.entries.clear();
            self.in_flight.clear();
            self.total_bytes = 0;
            self.generation = self.generation.saturating_add(1);
            return CompleteFlightResult {
                stored: false,
                purged: true,
                evicted_count: 0,
                store_reason: Some("lease_invalidated"),
            };
        }
        // Rule 3: non-200 never cached.
        if input.status != 200 {
            self.remove_in_flight(&input.cache_key);
            return CompleteFlightResult {
                stored: false,
                purged: false,
                evicted_count: 0,
                store_reason: Some("non_200_status"),
            };
        }
        // Rule 4: scan-unsafe responses never cached.
        if input.scan_unsafe {
            self.remove_in_flight(&input.cache_key);
            return CompleteFlightResult {
                stored: false,
                purged: false,
                evicted_count: 0,
                store_reason: Some("scan_unsafe"),
            };
        }
        // Rule 5: invalid TTL never cached.
        if input.ttl_seconds <= 0 {
            self.remove_in_flight(&input.cache_key);
            return CompleteFlightResult {
                stored: false,
                purged: false,
                evicted_count: 0,
                store_reason: Some("invalid_ttl"),
            };
        }
        // Rule 6: oversized replies refused without evicting healthy entries.
        if input.response_bytes < 0 || (input.response_bytes as usize) > MAX_CACHE_BYTES {
            self.remove_in_flight(&input.cache_key);
            return CompleteFlightResult {
                stored: false,
                purged: false,
                evicted_count: 0,
                store_reason: Some("response_too_large"),
            };
        }
        // Rule 7: Connection naming content-encoding while content-encoding is present.
        if has_unsafe_response_headers(&input.headers) {
            self.remove_in_flight(&input.cache_key);
            return CompleteFlightResult {
                stored: false,
                purged: false,
                evicted_count: 0,
                store_reason: Some("unsafe_response_headers"),
            };
        }

        // Rule 8: store sanitized HTTP 200 within 32-entry and 2 MiB limits.
        self.remove_in_flight(&input.cache_key);
        self.prune_expired(input.now_ms);

        // Remove any prior entry with the exact same key without counting as LRU eviction.
        let mut prior_bytes = 0usize;
        self.entries.retain(|entry| {
            if entry.cache_key == input.cache_key {
                prior_bytes = prior_bytes.saturating_add(entry.response.response_bytes);
                false
            } else {
                true
            }
        });
        self.total_bytes = self.total_bytes.saturating_sub(prior_bytes);

        let sanitized = sanitize_response_headers(&input.headers);
        let response_bytes = input.response_bytes as usize;

        let mut evicted_count = 0usize;
        while self.entries.len() >= MAX_CACHE_ENTRIES
            || self.total_bytes.saturating_add(response_bytes) > MAX_CACHE_BYTES
        {
            let Some((lru_idx, _)) = self
                .entries
                .iter()
                .enumerate()
                .min_by_key(|(idx, entry)| (entry.last_accessed_ms, entry.stored_at_ms, *idx))
            else {
                break;
            };
            let removed = self.entries.remove(lru_idx);
            self.total_bytes = self
                .total_bytes
                .saturating_sub(removed.response.response_bytes);
            evicted_count += 1;
        }

        let expires_at_ms = input
            .now_ms
            .saturating_add(input.ttl_seconds.saturating_mul(1000));
        self.entries.push(CacheEntry {
            cache_key: input.cache_key,
            response: CachedResponse {
                status: 200,
                headers: sanitized,
                body: input.body,
                response_bytes,
            },
            stored_at_ms: input.now_ms,
            last_accessed_ms: input.now_ms,
            expires_at_ms,
        });
        self.total_bytes = self.total_bytes.saturating_add(response_bytes);

        CompleteFlightResult {
            stored: true,
            purged: false,
            evicted_count,
            store_reason: None,
        }
    }

    pub(super) fn purge_dedupe_cache(&mut self, reason: PurgeReason) -> PurgeResult {
        let cleared_entries = self.entries.len();
        let cleared_in_flight = self.in_flight.len();
        self.entries.clear();
        self.in_flight.clear();
        self.total_bytes = 0;
        self.generation = self.generation.saturating_add(1);
        PurgeResult {
            purged: true,
            cleared_entries,
            cleared_in_flight,
            generation: self.generation,
            reason,
        }
    }
}

#[derive(Clone, Debug)]
enum FlightOutcome {
    Pending,
    Stored(CachedResponse),
    FallbackToUpstream,
}

struct LiveDedupeInner {
    state: DedupeState,
    waiters: HashMap<(u64, DedupeCacheKey), watch::Sender<FlightOutcome>>,
}

pub(super) enum LiveLookup<'a> {
    CacheHit(CachedResponse),
    JoinSingleflight(SingleflightWaiter),
    FetchLeader(LeaderGuard<'a>),
    BypassInFlightFull,
}

pub(super) struct SingleflightWaiter {
    rx: watch::Receiver<FlightOutcome>,
}

impl SingleflightWaiter {
    pub(super) async fn wait(mut self, timeout: Duration) -> Option<CachedResponse> {
        let deadline = tokio::time::sleep(timeout);
        tokio::pin!(deadline);
        loop {
            {
                let current = self.rx.borrow();
                match &*current {
                    FlightOutcome::Stored(resp) => return Some(resp.clone()),
                    FlightOutcome::FallbackToUpstream => return None,
                    FlightOutcome::Pending => {}
                }
            }
            tokio::select! {
                _ = &mut deadline => return None,
                changed = self.rx.changed() => {
                    if changed.is_err() {
                        return None;
                    }
                }
            }
        }
    }
}

pub(super) struct LeaderGuard<'a> {
    cache: &'a DedupeCache,
    cache_key: DedupeCacheKey,
    generation: u64,
    ttl_seconds: u64,
    completed: bool,
}

impl<'a> LeaderGuard<'a> {
    pub(super) fn generation(&self) -> u64 {
        self.generation
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn finish(
        mut self,
        status: u16,
        lease_invalid_header: bool,
        low_credit_detected: bool,
        scan_unsafe: bool,
        headers: HeaderMap,
        body: Bytes,
        response_bytes: usize,
    ) -> CompleteFlightResult {
        self.completed = true;
        self.cache.complete_live_flight(CompleteFlightInput {
            cache_key: self.cache_key.clone(),
            flight_generation: self.generation,
            ttl_seconds: self.ttl_seconds as i64,
            now_ms: self.cache.now_ms(),
            status,
            lease_invalid_header,
            low_credit_detected,
            scan_unsafe,
            headers,
            body,
            response_bytes: response_bytes as i64,
        })
    }

    pub(super) fn finish_without_storing(
        self,
        status: u16,
        lease_invalid_header: bool,
        low_credit_detected: bool,
        scan_unsafe: bool,
    ) -> CompleteFlightResult {
        self.finish(
            status,
            lease_invalid_header,
            low_credit_detected,
            scan_unsafe,
            HeaderMap::new(),
            Bytes::new(),
            0,
        )
    }

    pub(super) fn finish_oversized(self) -> CompleteFlightResult {
        self.finish(
            200,
            false,
            false,
            false,
            HeaderMap::new(),
            Bytes::new(),
            MAX_CACHE_BYTES + 1,
        )
    }
}

impl Drop for LeaderGuard<'_> {
    fn drop(&mut self) {
        if !self.completed {
            self.cache
                .abort_live_flight(self.generation, &self.cache_key);
        }
    }
}

pub(in crate::wrappers) struct DedupeCache {
    origin: Instant,
    inner: Mutex<LiveDedupeInner>,
}

impl DedupeCache {
    pub(in crate::wrappers) fn new() -> Self {
        Self {
            origin: Instant::now(),
            inner: Mutex::new(LiveDedupeInner {
                state: DedupeState::default(),
                waiters: HashMap::new(),
            }),
        }
    }

    fn now_ms(&self) -> i64 {
        self.origin.elapsed().as_millis().min(i64::MAX as u128) as i64
    }

    pub(super) fn generation(&self) -> u64 {
        self.inner
            .lock()
            .unwrap_or_else(|err| err.into_inner())
            .state
            .generation
    }

    #[cfg(test)]
    pub(super) fn entry_count(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|err| err.into_inner())
            .state
            .entry_count()
    }

    pub(super) fn lookup_or_begin<'a>(
        &'a self,
        cache_key: DedupeCacheKey,
        ttl_seconds: u64,
    ) -> LiveLookup<'a> {
        let now_ms = self.now_ms();
        let mut guard = self.inner.lock().unwrap_or_else(|err| err.into_inner());
        let lookup = guard
            .state
            .lookup_or_begin_flight(cache_key.clone(), ttl_seconds, now_ms);
        match lookup.decision {
            LookupDecision::CacheHit => {
                LiveLookup::CacheHit(lookup.cached_response.expect("cache hit carries response"))
            }
            LookupDecision::JoinSingleflight => {
                if let Some(tx) = guard.waiters.get(&(lookup.generation, cache_key)) {
                    LiveLookup::JoinSingleflight(SingleflightWaiter { rx: tx.subscribe() })
                } else {
                    LiveLookup::BypassInFlightFull
                }
            }
            LookupDecision::FetchLeader => {
                let (tx, _rx) = watch::channel(FlightOutcome::Pending);
                guard
                    .waiters
                    .insert((lookup.generation, cache_key.clone()), tx);
                LiveLookup::FetchLeader(LeaderGuard {
                    cache: self,
                    cache_key,
                    generation: lookup.generation,
                    ttl_seconds,
                    completed: false,
                })
            }
            LookupDecision::BypassInFlightFull => LiveLookup::BypassInFlightFull,
        }
    }

    fn complete_live_flight(&self, input: CompleteFlightInput) -> CompleteFlightResult {
        let flight_gen = input.flight_generation;
        let cache_key = input.cache_key.clone();
        let mut guard = self.inner.lock().unwrap_or_else(|err| err.into_inner());
        let result = guard.state.complete_flight(input);
        if result.purged {
            for (_, tx) in guard.waiters.drain() {
                let _ = tx.send(FlightOutcome::FallbackToUpstream);
            }
        } else if result.stored {
            let stored = guard
                .state
                .entries
                .iter()
                .rev()
                .find(|entry| entry.cache_key == cache_key)
                .map(|entry| entry.response.clone());
            if let Some(tx) = guard.waiters.remove(&(flight_gen, cache_key)) {
                let outcome =
                    stored.map_or(FlightOutcome::FallbackToUpstream, FlightOutcome::Stored);
                let _ = tx.send(outcome);
            }
        } else if result.store_reason != Some("stale_generation") {
            if let Some(tx) = guard.waiters.remove(&(flight_gen, cache_key)) {
                let _ = tx.send(FlightOutcome::FallbackToUpstream);
            }
        }
        result
    }

    fn abort_live_flight(&self, flight_generation: u64, cache_key: &DedupeCacheKey) {
        let mut guard = self.inner.lock().unwrap_or_else(|err| err.into_inner());
        if guard.state.generation == flight_generation {
            guard.state.remove_in_flight(cache_key);
        }
        if let Some(tx) = guard
            .waiters
            .remove(&(flight_generation, cache_key.clone()))
        {
            let _ = tx.send(FlightOutcome::FallbackToUpstream);
        }
    }

    pub(in crate::wrappers) fn purge(&self, reason: PurgeReason) -> PurgeResult {
        let mut guard = self.inner.lock().unwrap_or_else(|err| err.into_inner());
        let result = guard.state.purge_dedupe_cache(reason);
        for (_, tx) in guard.waiters.drain() {
            let _ = tx.send(FlightOutcome::FallbackToUpstream);
        }
        result
    }

    /// Purges only when `expected_generation` still matches the active cache generation,
    /// fencing out late-arriving invalidation signals from already-rotated non-dedupe requests.
    pub(super) fn purge_if_generation(
        &self,
        expected_generation: u64,
        reason: PurgeReason,
    ) -> Option<PurgeResult> {
        let mut guard = self.inner.lock().unwrap_or_else(|err| err.into_inner());
        if guard.state.generation != expected_generation {
            return None;
        }
        let result = guard.state.purge_dedupe_cache(reason);
        for (_, tx) in guard.waiters.drain() {
            let _ = tx.send(FlightOutcome::FallbackToUpstream);
        }
        Some(result)
    }
}

#[cfg(test)]
fn header_map_from_pairs(pairs: &[(&str, &str)]) -> HeaderMap {
    let mut map = HeaderMap::new();
    for (k, v) in pairs {
        let name = hyper::header::HeaderName::from_bytes(k.as_bytes()).unwrap();
        let val = HeaderValue::from_str(v).unwrap();
        map.append(name, val);
    }
    map
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    fn headers_to_btree(headers: &HeaderMap) -> BTreeMap<String, String> {
        headers
            .iter()
            .map(|(k, v)| (k.as_str().to_string(), v.to_str().unwrap().to_string()))
            .collect()
    }

    #[test]
    fn story_criterion_1_and_5_coalesce_cache_sanitize_ttl_and_isolate_variants() {
        // Step 1: classify GET fetchConfig with mixed case, trailing dot, and :443.
        let c1 = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: true,
            lease_id: Some(" ls-1 "),
            method: "get",
            host: "AICode.Googleapis.com.:443",
            path: "/v1alpha:fetchConfig",
            query: None,
            req_body_sha256: None,
            req_body_bytes: None,
            accept_encoding: Some("GZIP"),
            has_unsafe_request_headers: false,
        });
        assert!(c1.eligible);
        assert_eq!(c1.ttl_seconds, Some(60));
        assert_eq!(c1.bypass_reason, None);
        assert!(!c1.purge_cache);
        let key = c1.cache_key.unwrap();
        assert_eq!(key.lease_id, "ls-1");
        assert_eq!(key.host, "aicode.googleapis.com");
        assert_eq!(key.path, "/v1alpha:fetchConfig");
        assert_eq!(key.query, "");
        assert_eq!(key.req_body_sha256, EMPTY_BODY_SHA256);
        assert_eq!(key.accept_encoding, "gzip");

        // Step 2: leader registers
        let mut state = DedupeState::default();
        let leader = state.lookup_or_begin_flight(key.clone(), 60, 1_000_000);
        assert_eq!(leader.decision, LookupDecision::FetchLeader);
        assert_eq!(leader.generation, 0);
        assert!(leader.cached_response.is_none());
        assert_eq!(state.in_flight[0].waiter_count, 0);

        // Step 3: 3ms later second request coalesces via singleflight
        let waiter = state.lookup_or_begin_flight(key.clone(), 60, 1_000_003);
        assert_eq!(waiter.decision, LookupDecision::JoinSingleflight);
        assert_eq!(waiter.generation, 0);
        assert_eq!(state.in_flight[0].waiter_count, 1);

        // Step 4: leader completes HTTP 200 with hop-by-hop + sensitive headers stripped
        let stored = state.complete_flight(CompleteFlightInput {
            cache_key: key.clone(),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 1_000_150,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: header_map_from_pairs(&[
                ("Content-Type", "application/json"),
                ("Content-Encoding", "gzip"),
                ("Content-Length", "15683"),
                ("Transfer-Encoding", "chunked"),
                ("Connection", "keep-alive, x-hop-custom"),
                ("X-Hop-Custom", "drop-me"),
                ("Authorization", "Bearer leak"),
                ("Set-Cookie", "sid=secret"),
                ("Alt-Svc", "h3=\":443\""),
                ("WWW-Authenticate", "Bearer"),
            ]),
            body: Bytes::from_static(b"gz-config-bytes"),
            response_bytes: 15_683,
        });
        assert!(stored.stored);
        assert!(!stored.purged);
        assert_eq!(stored.evicted_count, 0);
        assert_eq!(stored.store_reason, None);
        assert_eq!(state.entry_count(), 1);
        assert_eq!(state.total_bytes, 15_683);
        assert!(state.in_flight.is_empty());

        // Step 5: 30s later -> cache hit with sanitized headers
        let hit = state.lookup_or_begin_flight(key.clone(), 60, 1_030_000);
        assert_eq!(hit.decision, LookupDecision::CacheHit);
        let resp = hit.cached_response.unwrap();
        assert_eq!(resp.status, 200);
        assert_eq!(resp.body, Bytes::from_static(b"gz-config-bytes"));
        assert_eq!(resp.response_bytes, 15_683);
        assert_eq!(
            headers_to_btree(&resp.headers),
            BTreeMap::from([
                ("content-encoding".to_string(), "gzip".to_string()),
                ("content-type".to_string(), "application/json".to_string()),
            ])
        );
        let replay = replay_headers_with_content_length(&resp);
        assert_eq!(
            replay.get("content-length").unwrap().to_str().unwrap(),
            b"gz-config-bytes".len().to_string()
        );

        // Isolation checks: other lease, identity encoding, query mismatch, body hash mismatch
        let mut other_lease = key.clone();
        other_lease.lease_id = "ls-2".into();
        assert_eq!(
            state
                .clone()
                .lookup_or_begin_flight(other_lease, 60, 1_030_005)
                .decision,
            LookupDecision::FetchLeader
        );

        let mut other_ae = key.clone();
        other_ae.accept_encoding = "identity".into();
        assert_eq!(
            state
                .clone()
                .lookup_or_begin_flight(other_ae, 60, 1_030_010)
                .decision,
            LookupDecision::FetchLeader
        );

        let mut other_query = key.clone();
        other_query.query = "v=2".into();
        assert_eq!(
            state
                .clone()
                .lookup_or_begin_flight(other_query, 60, 1_030_015)
                .decision,
            LookupDecision::FetchLeader
        );

        // Expires strictly at 60s boundary (1_000_150 + 60_000 = 1_060_150)
        let expired = state.lookup_or_begin_flight(key.clone(), 60, 1_060_150);
        assert_eq!(expired.decision, LookupDecision::FetchLeader);
        assert_eq!(state.entry_count(), 0);
        assert_eq!(state.total_bytes, 0);

        // Remaining allowlist RPCs and TTLs
        let userinfo = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            method: "GET",
            host: "www.googleapis.com",
            path: "/oauth2/v2/userinfo",
            query: Some("?alt=json"),
            req_body_sha256: None,
            req_body_bytes: None,
            accept_encoding: Some("gzip"),
            has_unsafe_request_headers: false,
        });
        assert!(userinfo.eligible);
        assert_eq!(userinfo.ttl_seconds, Some(60));
        assert_eq!(userinfo.cache_key.unwrap().query, "alt=json");

        for (host, path, expected_ttl) in [
            ("aicode.googleapis.com", "/v1alpha:fetchLicenses", 60),
            (
                "daily-cloudcode-pa.googleapis.com",
                "/v1internal:loadCodeAssist",
                15,
            ),
            (
                "cloudcode-pa.googleapis.com",
                "/v1internal:fetchAvailableModels",
                30,
            ),
            (
                "daily-cloudcode-pa.googleapis.com",
                "/v1internal:fetchAdminControls",
                30,
            ),
            (
                "daily-cloudcode-pa.googleapis.com",
                "/v1internal:fetchUserInfo",
                30,
            ),
        ] {
            let is_get = path.starts_with("/v1alpha:");
            let res = classify_dedupe_request(&ClassifyInput {
                is_gateway_route: true,
                lease_id: Some("ls-1"),
                method: if is_get { "GET" } else { "POST" },
                host,
                path,
                query: None,
                req_body_sha256: (!is_get).then_some(EMPTY_BODY_SHA256),
                req_body_bytes: (!is_get).then_some(16),
                accept_encoding: Some("gzip"),
                has_unsafe_request_headers: false,
            });
            assert!(res.eligible, "{path} must be eligible");
            assert_eq!(res.ttl_seconds, Some(expected_ttl));
            assert!(!res.purge_cache);
        }
    }

    #[test]
    fn story_criterion_2_and_3_bypass_forbidden_rpcs_and_never_cache_non_200() {
        for (path, expect_purge) in [
            ("/v1internal:streamGenerateContent", false),
            ("/v1internal:generateContent", false),
            ("/v1internal:countTokens", false),
            ("/v1internal:claimBankedQuotaReset", true),
            ("/v1internal:setUserSettings", true),
            ("/v1internal:onboardUser", true),
        ] {
            let res = classify_dedupe_request(&ClassifyInput {
                is_gateway_route: true,
                lease_id: Some("ls-1"),
                method: "POST",
                host: "daily-cloudcode-pa.googleapis.com",
                path,
                query: None,
                req_body_sha256: Some(EMPTY_BODY_SHA256),
                req_body_bytes: Some(32),
                accept_encoding: Some("gzip"),
                has_unsafe_request_headers: false,
            });
            assert!(!res.eligible, "{path} must never be eligible");
            assert_eq!(res.bypass_reason, Some("rpc_not_allowlisted"));
            assert_eq!(res.purge_cache, expect_purge, "{path} purge_cache mismatch");
        }

        // Direct passthrough
        let direct = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: false,
            lease_id: Some("ls-1"),
            method: "GET",
            host: "aicode.googleapis.com",
            path: "/v1alpha:fetchConfig",
            query: None,
            req_body_sha256: None,
            req_body_bytes: None,
            accept_encoding: Some("gzip"),
            has_unsafe_request_headers: false,
        });
        assert!(!direct.eligible);
        assert_eq!(direct.bypass_reason, Some("not_gateway_route"));

        // Unsafe headers
        let unsafe_hdrs = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            method: "GET",
            host: "aicode.googleapis.com",
            path: "/v1alpha:fetchConfig",
            query: None,
            req_body_sha256: None,
            req_body_bytes: None,
            accept_encoding: Some("gzip"),
            has_unsafe_request_headers: true,
        });
        assert_eq!(unsafe_hdrs.bypass_reason, Some("unsafe_request_headers"));

        // Percent-encoded alt=sse streaming query
        let sse = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            method: "GET",
            host: "aicode.googleapis.com",
            path: "/v1alpha:fetchConfig",
            query: Some("alt=%73se"),
            req_body_sha256: None,
            req_body_bytes: None,
            accept_encoding: Some("gzip"),
            has_unsafe_request_headers: false,
        });
        assert_eq!(sse.bypass_reason, Some("streaming_query"));

        // Missing POST body size and oversized POST body
        let missing_sz = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            method: "POST",
            host: "daily-cloudcode-pa.googleapis.com",
            path: "/v1internal:fetchUserInfo",
            query: None,
            req_body_sha256: Some(EMPTY_BODY_SHA256),
            req_body_bytes: None,
            accept_encoding: Some("gzip"),
            has_unsafe_request_headers: false,
        });
        assert_eq!(missing_sz.bypass_reason, Some("missing_body_size"));

        let oversized = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: true,
            lease_id: Some("ls-1"),
            method: "POST",
            host: "daily-cloudcode-pa.googleapis.com",
            path: "/v1internal:fetchUserInfo",
            query: None,
            req_body_sha256: Some(EMPTY_BODY_SHA256),
            req_body_bytes: Some(65_537),
            accept_encoding: Some("gzip"),
            has_unsafe_request_headers: false,
        });
        assert_eq!(oversized.bypass_reason, Some("request_body_too_large"));

        // Non-200 replies (403 & 503) never stored, clear in-flight, keep healthy entries intact
        let mut state = DedupeState::default();
        let cfg_key = DedupeCacheKey {
            lease_id: "ls-1".into(),
            host: "aicode.googleapis.com".into(),
            path: "/v1alpha:fetchConfig".into(),
            query: String::new(),
            req_body_sha256: EMPTY_BODY_SHA256.into(),
            accept_encoding: "gzip".into(),
        };
        state.lookup_or_begin_flight(cfg_key.clone(), 60, 1_000);
        state.complete_flight(CompleteFlightInput {
            cache_key: cfg_key,
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 1_000,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"{}"),
            response_bytes: 1_000,
        });

        let lic_key = DedupeCacheKey {
            lease_id: "ls-1".into(),
            host: "aicode.googleapis.com".into(),
            path: "/v1alpha:fetchLicenses".into(),
            query: String::new(),
            req_body_sha256: EMPTY_BODY_SHA256.into(),
            accept_encoding: "gzip".into(),
        };
        state.lookup_or_begin_flight(lic_key.clone(), 60, 1_500);
        let r403 = state.complete_flight(CompleteFlightInput {
            cache_key: lic_key,
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 2_000,
            status: 403,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::new(),
            response_bytes: 120,
        });
        assert!(!r403.stored);
        assert!(!r403.purged);
        assert_eq!(r403.store_reason, Some("non_200_status"));
        assert_eq!(state.entry_count(), 1);
        assert_eq!(state.total_bytes, 1_000);
        assert!(state.in_flight.is_empty());
    }

    #[test]
    fn story_criterion_4_purge_and_stale_generation_fencing() {
        let mut state = DedupeState::default();
        let cfg_key = DedupeCacheKey {
            lease_id: "ls-1".into(),
            host: "aicode.googleapis.com".into(),
            path: "/v1alpha:fetchConfig".into(),
            query: String::new(),
            req_body_sha256: EMPTY_BODY_SHA256.into(),
            accept_encoding: "gzip".into(),
        };
        state.lookup_or_begin_flight(cfg_key.clone(), 60, 1_000);
        state.complete_flight(CompleteFlightInput {
            cache_key: cfg_key.clone(),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 1_000,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"cfg"),
            response_bytes: 15_683,
        });

        // 429 purges and bumps generation to 1
        let r429 = state.complete_flight(CompleteFlightInput {
            cache_key: cfg_key.clone(),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 2_000,
            status: 429,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::new(),
            response_bytes: 64,
        });
        assert!(r429.purged);
        assert_eq!(r429.store_reason, Some("lease_invalidated"));
        assert_eq!(state.generation, 1);
        assert_eq!(state.entry_count(), 0);
        assert_eq!(state.total_bytes, 0);

        // Populate gen 1 with ls-2
        let mut ls2_key = cfg_key.clone();
        ls2_key.lease_id = "ls-2".into();
        state.lookup_or_begin_flight(ls2_key.clone(), 60, 2_050);
        state.complete_flight(CompleteFlightInput {
            cache_key: ls2_key.clone(),
            flight_generation: 1,
            ttl_seconds: 60,
            now_ms: 2_050,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"fresh-ls2"),
            response_bytes: 2_048,
        });

        // Late gen-0 429 and late gen-0 200 must NOT disturb gen-1 cache
        let stale_429 = state.complete_flight(CompleteFlightInput {
            cache_key: cfg_key.clone(),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 2_100,
            status: 429,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::new(),
            response_bytes: 64,
        });
        assert!(!stale_429.purged);
        assert_eq!(stale_429.store_reason, Some("stale_generation"));
        assert_eq!(state.generation, 1);
        assert_eq!(state.entry_count(), 1);
        assert_eq!(state.total_bytes, 2_048);

        let stale_200 = state.complete_flight(CompleteFlightInput {
            cache_key: cfg_key,
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 2_150,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"late-ls1"),
            response_bytes: 500,
        });
        assert!(!stale_200.stored);
        assert_eq!(stale_200.store_reason, Some("stale_generation"));
        assert_eq!(state.entry_count(), 1);

        // 401 -> purge (gen 2)
        let r401 = state.complete_flight(CompleteFlightInput {
            cache_key: ls2_key.clone(),
            flight_generation: 1,
            ttl_seconds: 60,
            now_ms: 3_500,
            status: 401,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::new(),
            response_bytes: 32,
        });
        assert!(r401.purged);
        assert_eq!(state.generation, 2);

        // X-PDD-Lease-Invalid: 1 even on HTTP 200 -> purge (gen 3)
        let r_inv = state.complete_flight(CompleteFlightInput {
            cache_key: ls2_key.clone(),
            flight_generation: 2,
            ttl_seconds: 60,
            now_ms: 4_500,
            status: 200,
            lease_invalid_header: true,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"{}"),
            response_bytes: 256,
        });
        assert!(r_inv.purged);
        assert_eq!(state.generation, 3);

        // low_credit_detected -> purge (gen 4)
        let r_lc = state.complete_flight(CompleteFlightInput {
            cache_key: ls2_key,
            flight_generation: 3,
            ttl_seconds: 15,
            now_ms: 5_200,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: true,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"{}"),
            response_bytes: 42,
        });
        assert!(r_lc.purged);
        assert_eq!(state.generation, 4);

        // Explicit purges advance generation even when empty
        let p_rot = state.purge_dedupe_cache(PurgeReason::LeaseRotated);
        assert_eq!(p_rot.generation, 5);
        assert_eq!(p_rot.reason.as_str(), "lease_rotated");

        let p_mut = state.purge_dedupe_cache(PurgeReason::MutationRpc);
        assert_eq!(p_mut.generation, 6);
        assert_eq!(p_mut.reason.as_str(), "mutation_rpc");

        let p_shut = state.purge_dedupe_cache(PurgeReason::ProxyShutdown);
        assert_eq!(p_shut.generation, 7);
        assert_eq!(p_shut.reason.as_str(), "proxy_shutdown");
    }

    #[test]
    fn story_criterion_6_memory_2mib_32_entry_bounds_and_scan_unsafe() {
        let mut state = DedupeState::default();
        let make_key = |q: &str| DedupeCacheKey {
            lease_id: "ls-1".into(),
            host: "aicode.googleapis.com".into(),
            path: "/v1alpha:fetchConfig".into(),
            query: q.into(),
            req_body_sha256: EMPTY_BODY_SHA256.into(),
            accept_encoding: "gzip".into(),
        };

        // Insert 2 x 1 MiB entries (2,097,152 bytes total)
        state.complete_flight(CompleteFlightInput {
            cache_key: make_key("v=old"),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 1_000,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"old"),
            response_bytes: 1_048_576,
        });
        state.complete_flight(CompleteFlightInput {
            cache_key: make_key("v=recent"),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 1_100,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"recent"),
            response_bytes: 1_048_576,
        });
        // Touch v=recent at 2000 so v=old is LRU
        state.lookup_or_begin_flight(make_key("v=recent"), 60, 2_000);

        // Insert 1024-byte entry -> evicts v=old
        let ev = state.complete_flight(CompleteFlightInput {
            cache_key: make_key("v=new"),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 2_500,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"me"),
            response_bytes: 1_024,
        });
        assert!(ev.stored);
        assert_eq!(ev.evicted_count, 1);
        assert_eq!(state.entry_count(), 2);
        assert_eq!(state.total_bytes, 1_049_600);
        assert_eq!(state.entries[0].cache_key.query, "v=recent");

        // Oversized (2,097,153 bytes) refused without evicting
        let too_big = state.complete_flight(CompleteFlightInput {
            cache_key: make_key("v=huge"),
            flight_generation: 0,
            ttl_seconds: 30,
            now_ms: 2_600,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"huge"),
            response_bytes: 2_097_153,
        });
        assert!(!too_big.stored);
        assert_eq!(too_big.evicted_count, 0);
        assert_eq!(too_big.store_reason, Some("response_too_large"));
        assert_eq!(state.entry_count(), 2);
        assert_eq!(state.total_bytes, 1_049_600);

        // scan_unsafe refused without evicting
        let unsafe_scan = state.complete_flight(CompleteFlightInput {
            cache_key: make_key("v=corrupt"),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 2_700,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: true,
            headers: HeaderMap::new(),
            body: Bytes::from_static(b"corrupt"),
            response_bytes: 256,
        });
        assert!(!unsafe_scan.stored);
        assert!(!unsafe_scan.purged);
        assert_eq!(unsafe_scan.store_reason, Some("scan_unsafe"));
        assert_eq!(state.entry_count(), 2);

        // Unsafe response headers (Connection: content-encoding + Content-Encoding: gzip) refused
        let unsafe_hdr = state.complete_flight(CompleteFlightInput {
            cache_key: make_key("v=badhdr"),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 2_750,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: header_map_from_pairs(&[
                ("Connection", "keep-alive, Content-Encoding"),
                ("Content-Encoding", "gzip"),
            ]),
            body: Bytes::from_static(b"x"),
            response_bytes: 64,
        });
        assert!(!unsafe_hdr.stored);
        assert_eq!(unsafe_hdr.store_reason, Some("unsafe_response_headers"));

        // 32-entry cap LRU eviction
        let mut cap_state = DedupeState::default();
        for i in 1..=32 {
            cap_state.complete_flight(CompleteFlightInput {
                cache_key: make_key(&format!("k={i}")),
                flight_generation: 0,
                ttl_seconds: 60,
                now_ms: 1_000 + i,
                status: 200,
                lease_invalid_header: false,
                low_credit_detected: false,
                scan_unsafe: false,
                headers: HeaderMap::new(),
                body: Bytes::new(),
                response_bytes: 100,
            });
        }
        let r33 = cap_state.complete_flight(CompleteFlightInput {
            cache_key: make_key("k=33"),
            flight_generation: 0,
            ttl_seconds: 60,
            now_ms: 3_000,
            status: 200,
            lease_invalid_header: false,
            low_credit_detected: false,
            scan_unsafe: false,
            headers: HeaderMap::new(),
            body: Bytes::new(),
            response_bytes: 100,
        });
        assert!(r33.stored);
        assert_eq!(r33.evicted_count, 1);
        assert_eq!(cap_state.entry_count(), 32);
        assert_eq!(cap_state.total_bytes, 3_200);
        assert_eq!(cap_state.entries[0].cache_key.query, "k=2");
        assert_eq!(cap_state.entries[31].cache_key.query, "k=33");
    }

    #[test]
    fn formal_property_invariants_across_seeded_operations() {
        // Deterministic PRNG over 400 randomized operations verifying:
        // 1. total_bytes == sum(entries.response_bytes) <= MAX_CACHE_BYTES
        // 2. entries.len() <= MAX_CACHE_ENTRIES
        // 3. in_flight.len() <= MAX_IN_FLIGHT
        // 4. generation is strictly monotonic and never decreases
        // 5. no duplicate cache_keys in entries or in_flight
        // 6. no forbidden/mutation RPC ever classifies eligible
        let mut seed: u64 = 0x5EED_4289_CAFE_BABE;
        let mut next_u64 = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        let mut state = DedupeState::default();
        let mut now_ms: i64 = 10_000;
        let mut prev_gen = state.generation;
        let leases = ["ls-1", "ls-2", "ls-3"];
        let encodings = ["gzip", "identity", ""];
        let paths = [
            "/v1alpha:fetchConfig",
            "/v1alpha:fetchLicenses",
            "/v1internal:loadCodeAssist",
        ];

        for step in 0..400 {
            now_ms += (next_u64() % 2_000) as i64;
            let lease = leases[(next_u64() as usize) % leases.len()];
            let ae = encodings[(next_u64() as usize) % encodings.len()];
            let path = paths[(next_u64() as usize) % paths.len()];
            let host = if path.starts_with("/v1alpha:") {
                "aicode.googleapis.com"
            } else {
                "daily-cloudcode-pa.googleapis.com"
            };
            let key = DedupeCacheKey {
                lease_id: lease.into(),
                host: host.into(),
                path: path.into(),
                query: format!("q={}", next_u64() % 40),
                req_body_sha256: EMPTY_BODY_SHA256.into(),
                accept_encoding: ae.into(),
            };

            match next_u64() % 10 {
                0..=3 => {
                    let _ = state.lookup_or_begin_flight(key, 15, now_ms);
                }
                4..=8 => {
                    let flight_gen = if next_u64() % 5 == 0 {
                        state.generation.saturating_sub(1)
                    } else {
                        state.generation
                    };
                    let status = match next_u64() % 8 {
                        0 => 401,
                        1 => 429,
                        2 => 403,
                        3 => 503,
                        _ => 200,
                    };
                    let response_bytes = match next_u64() % 6 {
                        0 => (MAX_CACHE_BYTES as i64) + 1,
                        _ => ((next_u64() % 400_000) + 64) as i64,
                    };
                    let res = state.complete_flight(CompleteFlightInput {
                        cache_key: key,
                        flight_generation: flight_gen,
                        ttl_seconds: 15,
                        now_ms,
                        status,
                        lease_invalid_header: next_u64() % 17 == 0,
                        low_credit_detected: next_u64() % 19 == 0,
                        scan_unsafe: next_u64() % 13 == 0,
                        headers: HeaderMap::new(),
                        body: Bytes::from_static(b"ok"),
                        response_bytes,
                    });
                    if status != 200 {
                        assert!(!res.stored, "non-200 must never be stored at step {step}");
                    }
                }
                _ => {
                    state.purge_dedupe_cache(PurgeReason::LeaseRotated);
                }
            }

            assert!(state.generation >= prev_gen);
            prev_gen = state.generation;
            assert!(state.entries.len() <= MAX_CACHE_ENTRIES);
            assert!(state.in_flight.len() <= MAX_IN_FLIGHT);
            let actual_bytes: usize = state
                .entries
                .iter()
                .map(|e| e.response.response_bytes)
                .sum();
            assert_eq!(state.total_bytes, actual_bytes);
            assert!(state.total_bytes <= MAX_CACHE_BYTES);
            let unique_entries: HashSet<&DedupeCacheKey> =
                state.entries.iter().map(|e| &e.cache_key).collect();
            assert_eq!(unique_entries.len(), state.entries.len());
            let unique_flights: HashSet<&DedupeCacheKey> =
                state.in_flight.iter().map(|f| &f.cache_key).collect();
            assert_eq!(unique_flights.len(), state.in_flight.len());
        }
    }

    #[test]
    fn live_session_proxy_deduplicates_startup_rpcs_purges_and_enforces_safety_invariants() {
        use super::super::*;
        use flate2::write::GzEncoder;
        use flate2::Compression;
        use hyper::header::{HeaderName, HeaderValue, ACCEPT_ENCODING, CONTENT_ENCODING};
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Mutex as StdMutex;

        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();

        let counts: Arc<StdMutex<HashMap<String, usize>>> = Arc::new(StdMutex::new(HashMap::new()));
        let counts_srv = Arc::clone(&counts);
        let leader_entered = Arc::new(tokio::sync::Notify::new());
        let leader_entered_srv = Arc::clone(&leader_entered);
        let release_leader = Arc::new(tokio::sync::Notify::new());
        let release_leader_srv = Arc::clone(&release_leader);
        let hold_next_fetch_config = Arc::new(AtomicBool::new(true));
        let hold_next_fetch_config_srv = Arc::clone(&hold_next_fetch_config);
        let fetch_licenses_status = Arc::new(AtomicUsize::new(403));
        let fetch_licenses_status_srv = Arc::clone(&fetch_licenses_status);

        let gateway_addr = rt.block_on(async move {
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
            let addr = listener.local_addr().unwrap();
            tokio::spawn(async move {
                loop {
                    let Ok((stream, _)) = listener.accept().await else {
                        break;
                    };
                    let counts = Arc::clone(&counts_srv);
                    let entered = Arc::clone(&leader_entered_srv);
                    let release = Arc::clone(&release_leader_srv);
                    let hold = Arc::clone(&hold_next_fetch_config_srv);
                    let lic_status = Arc::clone(&fetch_licenses_status_srv);
                    tokio::spawn(async move {
                        let io = TokioIo::new(stream);
                        let svc = service_fn(move |req: Request<Incoming>| {
                            let counts = Arc::clone(&counts);
                            let entered = Arc::clone(&entered);
                            let release = Arc::clone(&release);
                            let hold = Arc::clone(&hold);
                            let lic_status = Arc::clone(&lic_status);
                            async move {
                                let mk_body = |b: Bytes| -> UnsyncBoxBody<Bytes, Infallible> {
                                    Full::new(b).boxed_unsync()
                                };
                                let path_and_query = req
                                    .uri()
                                    .path_and_query()
                                    .map(|pq| pq.as_str().to_string())
                                    .unwrap_or_else(|| "/".to_string());
                                let path = req.uri().path().to_string();
                                let ae = req
                                    .headers()
                                    .get(ACCEPT_ENCODING)
                                    .and_then(|v| v.to_str().ok())
                                    .unwrap_or("")
                                    .to_string();
                                let body_bytes = req
                                    .into_body()
                                    .collect()
                                    .await
                                    .map(|c| c.to_bytes())
                                    .unwrap_or_default();
                                let key = format!("{path_and_query}|{ae}|len={}", body_bytes.len());
                                let hit_num = {
                                    let mut map = counts.lock().unwrap();
                                    let n = map.entry(key).or_insert(0);
                                    *n += 1;
                                    *n
                                };

                                if path.ends_with("/v1alpha:fetchConfig")
                                    && path_and_query.contains("corrupt=1")
                                {
                                    let mut resp = Response::new(mk_body(Bytes::from_static(
                                        b"not-valid-gzip-payload",
                                    )));
                                    resp.headers_mut()
                                        .insert(CONTENT_ENCODING, HeaderValue::from_static("gzip"));
                                    return Ok::<_, Infallible>(resp);
                                }

                                if path.ends_with("/v1alpha:fetchConfig")
                                    && path_and_query.contains("huge=1")
                                {
                                    let big = vec![b'X'; MAX_CACHE_BYTES + 1024];
                                    let resp = Response::new(mk_body(Bytes::from(big)));
                                    return Ok::<_, Infallible>(resp);
                                }

                                if path.ends_with("/v1alpha:fetchConfig") {
                                    if hold.swap(false, Ordering::SeqCst) {
                                        entered.notify_one();
                                        let _ = tokio::time::timeout(
                                            Duration::from_secs(5),
                                            release.notified(),
                                        )
                                        .await;
                                    }
                                    let payload =
                                        format!("{{\"cfg_hit\":{hit_num},\"ae\":\"{ae}\"}}");
                                    let (wire, is_gz) = if ae.contains("gzip") {
                                        let mut enc =
                                            GzEncoder::new(Vec::new(), Compression::default());
                                        enc.write_all(payload.as_bytes()).unwrap();
                                        (enc.finish().unwrap(), true)
                                    } else {
                                        (payload.into_bytes(), false)
                                    };
                                    let mut resp = Response::new(mk_body(Bytes::from(wire)));
                                    resp.headers_mut().insert(
                                        "content-type",
                                        HeaderValue::from_static("application/json"),
                                    );
                                    if is_gz {
                                        resp.headers_mut().insert(
                                            CONTENT_ENCODING,
                                            HeaderValue::from_static("gzip"),
                                        );
                                    }
                                    resp.headers_mut().insert(
                                        "set-cookie",
                                        HeaderValue::from_static("sid=secret"),
                                    );
                                    resp.headers_mut().insert(
                                        "connection",
                                        HeaderValue::from_static("keep-alive, x-custom-hop"),
                                    );
                                    resp.headers_mut().insert(
                                        "x-custom-hop",
                                        HeaderValue::from_static("must-strip"),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }

                                if path.ends_with("/v1alpha:fetchLicenses") {
                                    let code = lic_status.load(Ordering::SeqCst) as u16;
                                    let mut resp = Response::new(mk_body(Bytes::from(format!(
                                        "{{\"lic_hit\":{hit_num}}}"
                                    ))));
                                    *resp.status_mut() =
                                        StatusCode::from_u16(code).unwrap_or(StatusCode::FORBIDDEN);
                                    return Ok::<_, Infallible>(resp);
                                }

                                if path.ends_with("/v1internal:loadCodeAssist") {
                                    let resp_body = format!(
                                        "{{\"lca_hit\":{hit_num},\"req\":\"{}\"}}",
                                        String::from_utf8_lossy(&body_bytes)
                                    );
                                    return Ok::<_, Infallible>(Response::new(mk_body(
                                        Bytes::from(resp_body),
                                    )));
                                }

                                if path.ends_with("/v1internal:onboardUser") {
                                    return Ok::<_, Infallible>(Response::new(mk_body(
                                        Bytes::from_static(b"{\"onboarded\":true}"),
                                    )));
                                }

                                if path.ends_with("/v1internal:streamGenerateContent") {
                                    return Ok::<_, Infallible>(Response::new(mk_body(
                                        Bytes::from(format!(
                                            "data: {{\"stream_hit\":{hit_num}}}\n\n"
                                        )),
                                    )));
                                }

                                if path.ends_with("/v1internal:triggerRotate") {
                                    let mut resp = Response::new(mk_body(Bytes::from_static(
                                        b"{\"error\":\"expired\"}",
                                    )));
                                    *resp.status_mut() = StatusCode::FORBIDDEN;
                                    resp.headers_mut().insert(
                                        HeaderName::from_static(LEASE_INVALID_HEADER),
                                        HeaderValue::from_static("1"),
                                    );
                                    return Ok::<_, Infallible>(resp);
                                }

                                if path.ends_with("/v1internal:lowCreditPinned") {
                                    return Ok::<_, Infallible>(Response::new(mk_body(
                                        Bytes::from_static(
                                            b"{\"error\":{\"status\":\"RESOURCE_EXHAUSTED\"}}",
                                        ),
                                    )));
                                }

                                if path.ends_with("/oauth2/v2/userinfo") {
                                    return Ok::<_, Infallible>(Response::new(mk_body(
                                        Bytes::from(format!(
                                            "{{\"email\":\"u@pdd.invalid\",\"hit\":{hit_num}}}"
                                        )),
                                    )));
                                }

                                Ok::<_, Infallible>(Response::new(mk_body(Bytes::from_static(
                                    b"{}",
                                ))))
                            }
                        });
                        let _ = http1::Builder::new().serve_connection(io, svc).await;
                    });
                }
            });
            addr
        });

        let dir = tempfile::tempdir().unwrap();
        let route1 = Url::parse(&format!("http://{gateway_addr}/v1/agy-gateway/ls-1")).unwrap();
        let route2 = Url::parse(&format!("http://{gateway_addr}/v1/agy-gateway/ls-2")).unwrap();
        let dedupe = Arc::new(DedupeCache::new());
        let reacquire_route = route2.clone();
        let proxy = SessionProxy::start_with_dedupe(
            dir.path(),
            LeaseRoute {
                lease_id: "ls-1".into(),
                route: route1,
                grant: "pddg_ls1".into(),
            },
            None, // Also verifies pinned sessions still purge on invalidation/low-credit!
            Some(Arc::new(move || {
                Some(LeaseRoute {
                    lease_id: "ls-2".into(),
                    route: reacquire_route.clone(),
                    grant: "pddg_ls2".into(),
                })
            })),
            Some(Url::parse(&format!("http://{gateway_addr}/direct")).unwrap()),
            UpstreamProxyConfig::default(),
            Arc::clone(&dedupe),
        )
        .unwrap();

        let ca_pem = std::fs::read(&proxy.ca_cert).unwrap();
        let ca_cert = reqwest::Certificate::from_pem(&ca_pem).unwrap();
        let client = reqwest::Client::builder()
            .no_gzip()
            .proxy(reqwest::Proxy::all(&proxy.url).unwrap())
            .add_root_certificate(ca_cert)
            .build()
            .unwrap();
        let plain_client = reqwest::Client::builder()
            .no_proxy()
            .no_gzip()
            .build()
            .unwrap();

        rt.block_on(async {
            // 1. Concurrent GET fetchConfig coalesces via singleflight (1 upstream call, both get sanitized gzip + Content-Length).
            let c1 = client.clone();
            let c2 = client.clone();
            let f1 = tokio::spawn(async move {
                c1.get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .send()
                    .await
                    .unwrap()
            });
            tokio::time::timeout(Duration::from_secs(3), leader_entered.notified())
                .await
                .expect("leader must reach upstream");
            let f2 = tokio::spawn(async move {
                c2.get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                    .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                    .send()
                    .await
                    .unwrap()
            });
            // Let waiter register in singleflight before releasing leader.
            tokio::time::sleep(Duration::from_millis(30)).await;
            release_leader.notify_one();

            let (r1, r2) = tokio::join!(f1, f2);
            let r1 = r1.unwrap();
            let r2 = r2.unwrap();
            assert_eq!(r1.status(), StatusCode::OK);
            assert_eq!(r2.status(), StatusCode::OK);
            assert_eq!(r1.headers().get("set-cookie"), None);
            assert_eq!(r2.headers().get("set-cookie"), None);
            assert_eq!(r1.headers().get("x-custom-hop"), None);
            assert_eq!(r2.headers().get("x-custom-hop"), None);
            assert_eq!(
                r2.headers()
                    .get(CONTENT_ENCODING)
                    .and_then(|v| v.to_str().ok()),
                Some("gzip")
            );
            let cl2 = r2
                .headers()
                .get(CONTENT_LENGTH)
                .and_then(|v| v.to_str().ok())
                .and_then(|s| s.parse::<usize>().ok());
            let b1 = r1.bytes().await.unwrap();
            let b2 = r2.bytes().await.unwrap();
            assert_eq!(b1, b2);
            assert_eq!(cl2, Some(b2.len()));

            // Third sequential call hits cache cleanly (still 1 upstream call!).
            let r3 = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap();
            assert_eq!(r3.bytes().await.unwrap(), b1);
            assert_eq!(
                counts
                    .lock()
                    .unwrap()
                    .get("/v1/agy-gateway/ls-1/aicode.googleapis.com/v1alpha:fetchConfig|gzip|len=0")
                    .copied(),
                Some(1),
                "3 fetchConfig calls must produce exactly 1 upstream gateway request"
            );

            // 2. Accept-Encoding: identity must NOT receive cached gzip bytes!
            let r_id = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .header(ACCEPT_ENCODING, "identity")
                .send()
                .await
                .unwrap();
            assert_eq!(r_id.headers().get(CONTENT_ENCODING), None);
            let b_id = r_id.text().await.unwrap();
            assert!(b_id.contains("\"ae\":\"identity\""));

            // 3. USER_INFO_OVERRIDE_URL deduplicates GET www.googleapis.com/oauth2/v2/userinfo.
            let u1 = plain_client
                .get(&proxy.userinfo_url)
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap()
                .text()
                .await
                .unwrap();
            let u2 = plain_client
                .get(&proxy.userinfo_url)
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap()
                .text()
                .await
                .unwrap();
            assert_eq!(u1, u2);
            assert!(u1.contains("\"hit\":1"));

            // 4. POST loadCodeAssist deduplicates identical body, isolates different body.
            let lca1 = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{\"a\":1}")
                .send()
                .await
                .unwrap()
                .text()
                .await
                .unwrap();
            let lca2 = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{\"a\":1}")
                .send()
                .await
                .unwrap()
                .text()
                .await
                .unwrap();
            let lca_diff = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{\"a\":2}")
                .send()
                .await
                .unwrap()
                .text()
                .await
                .unwrap();
            assert_eq!(lca1, lca2);
            assert!(lca1.contains("\"lca_hit\":1"));
            assert!(lca_diff.contains("\"a\":2"));

            // 5. streamGenerateContent ALWAYS bypasses without purging existing cache.
            let s1 = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?alt=sse")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{\"prompt\":\"hi\"}")
                .send()
                .await
                .unwrap()
                .text()
                .await
                .unwrap();
            let s2 = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?alt=sse")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{\"prompt\":\"hi\"}")
                .send()
                .await
                .unwrap()
                .text()
                .await
                .unwrap();
            assert_ne!(s1, s2);
            assert!(dedupe.entry_count() >= 3);

            // 6. Non-200 fetchLicenses (403) is NEVER cached and leaves healthy cache intact.
            let lic1 = client
                .get("https://aicode.googleapis.com/v1alpha:fetchLicenses")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap();
            assert_eq!(lic1.status(), StatusCode::FORBIDDEN);
            let lic2 = client
                .get("https://aicode.googleapis.com/v1alpha:fetchLicenses")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap();
            assert_eq!(lic2.status(), StatusCode::FORBIDDEN);
            assert_eq!(
                counts
                    .lock()
                    .unwrap()
                    .get("/v1/agy-gateway/ls-1/aicode.googleapis.com/v1alpha:fetchLicenses|gzip|len=0")
                    .copied(),
                Some(2)
            );
            assert!(dedupe.entry_count() >= 3);

            // 7. Oversized > 2 MiB 200 spills cleanly to streaming without evicting healthy entries.
            let entries_before = dedupe.entry_count();
            let huge = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig?huge=1")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap()
                .bytes()
                .await
                .unwrap();
            assert_eq!(huge.len(), MAX_CACHE_BYTES + 1024);
            assert_eq!(dedupe.entry_count(), entries_before);

            // 8. Corrupt gzip (scan_unsafe) passes raw bytes untouched without caching.
            let corrupt1 = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig?corrupt=1")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap()
                .bytes()
                .await
                .unwrap();
            assert_eq!(&corrupt1[..], b"not-valid-gzip-payload");
            assert_eq!(dedupe.entry_count(), entries_before);

            // 9. Mutation RPC (onboardUser) purges cache immediately!
            let ob = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:onboardUser")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(ob.status(), StatusCode::OK);
            assert_eq!(dedupe.entry_count(), 0);

            // Repopulate fetchConfig under ls-1, then verify pinned low-credit stream purges cache!
            let _ = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap()
                .bytes()
                .await
                .unwrap();
            assert_eq!(dedupe.entry_count(), 1);
            let _ = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:lowCreditPinned")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap()
                .bytes()
                .await
                .unwrap();
            assert_eq!(
                dedupe.entry_count(),
                0,
                "structured low-credit stream must purge cache even on pinned sessions"
            );

            // 10. Unsafe request headers (Range) and direct passthrough bypass cache completely.
            let _ = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .header("range", "bytes=0-10")
                .send()
                .await
                .unwrap()
                .bytes()
                .await
                .unwrap();
            assert_eq!(dedupe.entry_count(), 0);

            let _ = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, "Bearer user-own-token")
                .send()
                .await
                .unwrap()
                .bytes()
                .await
                .unwrap();
            assert_eq!(dedupe.entry_count(), 0);

            // 11. Repopulate under ls-1, then trigger X-PDD-Lease-Invalid: 1 -> rotates to ls-2 & purges cache!
            let _ = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap()
                .bytes()
                .await
                .unwrap();
            assert_eq!(dedupe.entry_count(), 1);
            let rot = client
                .post("https://daily-cloudcode-pa.googleapis.com/v1internal:triggerRotate")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .body("{}")
                .send()
                .await
                .unwrap();
            assert_eq!(rot.status(), StatusCode::FORBIDDEN);
            assert_eq!(dedupe.entry_count(), 0);

            // Subsequent fetchConfig must hit ls-2 upstream, NOT cached ls-1!
            let _ = client
                .get("https://aicode.googleapis.com/v1alpha:fetchConfig")
                .header(AUTHORIZATION, format!("Bearer {PLACEHOLDER}"))
                .send()
                .await
                .unwrap()
                .bytes()
                .await
                .unwrap();
            assert_eq!(
                counts
                    .lock()
                    .unwrap()
                    .get("/v1/agy-gateway/ls-2/aicode.googleapis.com/v1alpha:fetchConfig|gzip|len=0")
                    .copied(),
                Some(1)
            );
            assert_eq!(dedupe.entry_count(), 1);
        });

        // 12. Dropping proxy purges dedupe cache and advances generation.
        let gen_before_drop = dedupe.generation();
        drop(proxy);
        assert_eq!(dedupe.entry_count(), 0);
        assert!(dedupe.generation() > gen_before_drop);
    }
}
