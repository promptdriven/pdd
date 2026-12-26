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

    fn stored_response(&self, key: &DedupeCacheKey) -> Option<CachedResponse> {
        self.entries
            .iter()
            .rev()
            .find(|entry| &entry.cache_key == key)
            .map(|entry| entry.response.clone())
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

    #[cfg(test)]
    pub(super) fn singleflight_waiter_count(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|err| err.into_inner())
            .waiters
            .values()
            .map(watch::Sender::receiver_count)
            .sum()
    }

    #[cfg(test)]
    pub(super) fn in_flight_count(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|err| err.into_inner())
            .state
            .in_flight
            .len()
    }

    #[cfg(test)]
    pub(super) fn hold_inner_lock_for_test(&self) -> impl Drop + '_ {
        self.inner.lock().unwrap_or_else(|err| err.into_inner())
    }

    pub(super) fn lookup_or_begin<'a>(
        &'a self,
        cache_key: DedupeCacheKey,
        ttl_seconds: u64,
    ) -> (LiveLookup<'a>, u64) {
        let now_ms = self.now_ms();
        let mut guard = self.inner.lock().unwrap_or_else(|err| err.into_inner());
        let lookup = guard
            .state
            .lookup_or_begin_flight(cache_key.clone(), ttl_seconds, now_ms);
        let generation = lookup.generation;
        let decision = match lookup.decision {
            LookupDecision::CacheHit => {
                LiveLookup::CacheHit(lookup.cached_response.expect("cache hit carries response"))
            }
            LookupDecision::JoinSingleflight => {
                if let Some(tx) = guard.waiters.get(&(generation, cache_key)) {
                    LiveLookup::JoinSingleflight(SingleflightWaiter { rx: tx.subscribe() })
                } else {
                    LiveLookup::BypassInFlightFull
                }
            }
            LookupDecision::FetchLeader => {
                let (tx, _rx) = watch::channel(FlightOutcome::Pending);
                guard.waiters.insert((generation, cache_key.clone()), tx);
                LiveLookup::FetchLeader(LeaderGuard {
                    cache: self,
                    cache_key,
                    generation,
                    ttl_seconds,
                    completed: false,
                })
            }
            LookupDecision::BypassInFlightFull => LiveLookup::BypassInFlightFull,
        };
        (decision, generation)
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
            let stored = guard.state.stored_response(&cache_key);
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

    /// Evicts cached entries, clears in-flight slots, and advances the generation fence
    /// immediately so concurrent requests cannot consume cached entries from an invalidated
    /// lease while body inspection or mid-session recovery runs, without prematurely releasing
    /// existing waiters before recovery finishes or the session latches.
    ///
    /// Callers must verify under `lease_route` that the invalidated lease is still active before
    /// invoking this method; the returned generation fences any subsequent fallback purge.
    pub(super) fn evict_cached_entries_for_recovery(&self) -> u64 {
        let mut guard = self.inner.lock().unwrap_or_else(|err| err.into_inner());
        guard.state.entries.clear();
        guard.state.total_bytes = 0;
        guard.state.in_flight.clear();
        guard.state.generation += 1;
        guard.state.generation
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
#[path = "dedupe_tests.rs"]
mod tests;
