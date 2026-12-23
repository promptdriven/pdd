# AGY proxy startup RPC deduplication policy

Deduplicates identical read-only Antigravity startup and metadata calls inside the `pdd agy` local loopback proxy with bounded per-lease singleflight coalescing and short TTL caching.

Without local deduplication, every `pdd agy` startup repeats identical read-only bootstrap RPCs back-to-back within milliseconds and wastes gateway bandwidth, while naive caching risks replaying AI inference streams, mutations, error replies, or responses from another lease or seat.

**In short**
- Starts on every gateway-routed `pdd agy` request before reading or forwarding the body, on every leader completion, and on lease invalidation, seat rotation, mutation RPCs, or proxy shutdown.
- Limits: strict 7-RPC read-only allowlist (`60`s GET TTL, `30`s read-only POST TTL, `15`s `loadCodeAssist` TTL), `65536`-byte (`64 KiB`) allowlisted POST body cap, `4096`-byte query cap, `32` max concurrent in-flight keys, `15`-second singleflight wait cap, and bounded in-memory cache of at most `32` entries and `2097152` bytes (`2 MiB`) per proxy instance.
- When it says no: streaming, inference, mutation, direct passthrough, unsafe-header, and non-200 responses are never cached; oversized or scan-unsafe replies skip storage without evicting healthy entries; and lease invalidation, seat/lease rotation, mutation RPCs, or shutdown purge the cache immediately.

![Inputs, outputs and dependencies of cli/agy-proxy-dedupe](../../.pdd/cards/cli/agy-proxy-dedupe.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `classify_dedupe_request` | `{ is_gateway_route: bool, lease_id?: text \| null, method: text, host: text, path: text, query?: text \| null, req_body_sha256?: text \| null, req_body_bytes?: int \| null, accept_encoding?: text \| null, has_unsafe_request_headers?: bool }` | `{ eligible: bool, cache_key: object \| null, ttl_seconds: int \| null, bypass_reason: text \| null, purge_cache: bool }` | — | — |
| `lookup_or_begin_flight` | `{ cache?: object \| null, cache_key: object, ttl_seconds: int, now_ms: int }` | `{ decision: "cache_hit" \| "join_singleflight" \| "fetch_leader" \| "bypass_in_flight_full", generation: int, cached_response: object \| null, cache: object }` | — | — |
| `complete_flight` | `{ cache: object, cache_key: object, flight_generation: int, ttl_seconds: int, now_ms: int, status: int, lease_invalid_header?: bool, low_credit_detected?: bool, scan_unsafe?: bool, headers?: object \| null, body?: text \| null, response_bytes: int }` | `{ stored: bool, purged: bool, evicted_count: int, store_reason: text \| null, cache: object }` | — | — |
| `purge_dedupe_cache` | `{ cache: object, reason: "lease_invalidated" \| "lease_rotated" \| "lease_invalid_header" \| "mutation_rpc" \| "proxy_shutdown" }` | `{ purged: bool, cleared_entries: int, cleared_in_flight: int, generation: int, reason: text, cache: object }` | — | — |

## Dependencies

- [SeatLease](../../contracts/accounts.md#seatlease)

</details>

## One deduplicated startup burst with Sam

At `10:00:00.000` Sam starts `pdd agy` under lease `ls-1`, and `agy` fires two identical `GET aicode.googleapis.com/v1alpha:fetchConfig` calls `3` milliseconds apart with effective `Accept-Encoding: gzip`. The proxy classifies both calls as eligible with a `60`-second TTL and identical 6-field key `(lease_id, host, path, query, req_body_sha256, accept_encoding)`. The first request claims `fetch_leader` and dials the gateway once; `3` milliseconds later the second request receives `join_singleflight` and waits up to `15` seconds on the leader instead of dialing upstream again. When the gateway answers HTTP `200` with `15683` wire bytes and passes the low-credit stream scan cleanly, the proxy strips hop-by-hop and sensitive headers, stores the raw wire bytes under `ls-1`, and wakes the waiter with a clone of the stored reply. Thirty seconds later a third `fetchConfig` call gets `cache_hit`, while Sam's `streamGenerateContent` chat call bypasses the cache without purging it and `onboardUser` bypasses while purging the cache so the next `loadCodeAssist` reads fresh state. **Only exact read-only startup allowlist matches on an active gateway lease may coalesce or cache, and only scan-safe HTTP `200` responses within budget are stored.**

## Cache state and key shape

An empty cache state has `generation: 0`, `entries: []`, `in_flight: []`, `entry_count: 0`, and `total_bytes: 0`. Each `cache_key` object carries six exact fields: `lease_id`, `host`, `path`, `query`, `req_body_sha256`, and `accept_encoding`. Keeping all six fields separate prevents delimiter collisions across query strings or headers and enforces strict per-lease isolation. Each stored entry keeps raw wire bytes in `body` matching its preserved `content-encoding` header, and `response_bytes` counts the raw wire body length plus serialized sanitized response header bytes. On cache replay, the proxy sets `Content-Length` to the exact stored wire body byte length.

**Every cached entry is scoped to one active `lease_id` and one effective `accept_encoding`, so another lease or an `identity`-only caller can never receive a mismatched response.**

## Choosing eligible startup RPCs

### `classify_dedupe_request`

Before touching the cache or singleflight table, the proxy checks whether a request belongs to the strict read-only startup allowlist, detects mutation RPCs that require an immediate cache purge, and builds the canonical 6-field `cache_key`.

**Any request outside the 7-RPC read-only gateway allowlist bypasses deduplication completely, and gateway mutation RPCs (`onboardUser`, `setUserSettings`, `claimBankedQuotaReset`) signal an immediate cache purge to prevent read-after-write staleness.**

Normalize inputs first:
- `method`: trim and uppercase ASCII.
- `host`: trim, lowercase ASCII, strip a trailing `:443` default HTTPS port if present, and then strip any trailing `.` characters.
- `path`: keep verbatim (no trimming or path rewriting).
- `query`: default omitted or `null` to `""`; otherwise strip leading `?` characters.
- `lease_id`: trim leading and trailing whitespace while preserving exact case.
- `accept_encoding`: default omitted or `null` to `""`; otherwise trim and lowercase ASCII.
- `has_unsafe_request_headers`: default omitted or `null` to `false`. Set `true` by the proxy whenever the request carries any method-override or conditional/range header (`X-HTTP-Method-Override`, `X-HTTP-Method`, `X-Method-Override`, `Range`, `If-None-Match`, `If-Modified-Since`, `If-Match`, `If-Range`, matched case-insensitively).

Set `purge_cache` to `true` when `is_gateway_route` is `true` and normalized `(host, path)` targets a gateway mutation RPC on `daily-cloudcode-pa.googleapis.com` or `cloudcode-pa.googleapis.com` (`/v1internal:onboardUser`, `/v1internal:setUserSettings`, or `/v1internal:claimBankedQuotaReset`); otherwise `purge_cache` is `false`.

Check these rules from top to bottom and return the first match:

| # | Condition | `eligible` | `bypass_reason` |
|---|---|---|---|
| 1 | `is_gateway_route` is `false` | `false` | `not_gateway_route` |
| 2 | `lease_id` is omitted, `null`, or blank after trimming | `false` | `missing_lease_id` |
| 3 | `has_unsafe_request_headers` is `true` | `false` | `unsafe_request_headers` |
| 4 | Normalized `(method, host, path)` is not in the allowlist table below | `false` | `rpc_not_allowlisted` |
| 5 | Normalized `query` length exceeds `4096` bytes | `false` | `query_too_long` |
| 6 | Normalized `query` (split on `&`, percent-decoded key and value) has a parameter with key `alt` and value `sse` (case-insensitive) | `false` | `streaming_query` |
| 7 | `method` is `GET` and `req_body_bytes` is provided and not `0` | `false` | `get_with_body` |
| 8 | `method` is `POST` and `req_body_bytes` is omitted or `null` | `false` | `missing_body_size` |
| 9 | `method` is `POST` and `req_body_bytes < 0` | `false` | `invalid_body_size` |
| 10 | `method` is `POST` and `req_body_bytes > 65536` | `false` | `request_body_too_large` |
| 11 | Resolved `req_body_sha256` is missing or not exactly `64` hexadecimal characters | `false` | `missing_body_hash` |
| 12 | Otherwise | `true` | `null` |

When `eligible` is `false`, both `cache_key` and `ttl_seconds` are `null`. For `GET`, omitting `req_body_sha256` (or passing `null` or blank) defaults `req_body_sha256` to the empty-body SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`; when supplied, trim and lowercase it before checking the `64`-hex rule. For `POST`, `req_body_sha256` must be supplied and valid `64`-hex after trimming and lowercasing, and `req_body_bytes` must be explicitly provided in `0` to `65536` inclusive.

Strict read-only startup allowlist and TTLs:

| Method | Host | Path | `ttl_seconds` |
|---|---|---|---|
| `GET` | `aicode.googleapis.com` | `/v1alpha:fetchConfig` | `60` |
| `GET` | `aicode.googleapis.com` | `/v1alpha:fetchLicenses` | `60` |
| `GET` | `www.googleapis.com` | `/oauth2/v2/userinfo` | `60` |
| `POST` | `daily-cloudcode-pa.googleapis.com` or `cloudcode-pa.googleapis.com` | `/v1internal:fetchUserInfo` | `30` |
| `POST` | `daily-cloudcode-pa.googleapis.com` or `cloudcode-pa.googleapis.com` | `/v1internal:fetchAvailableModels` | `30` |
| `POST` | `daily-cloudcode-pa.googleapis.com` or `cloudcode-pa.googleapis.com` | `/v1internal:fetchAdminControls` | `30` |
| `POST` | `daily-cloudcode-pa.googleapis.com` or `cloudcode-pa.googleapis.com` | `/v1internal:loadCodeAssist` | `15` |

Never allowlist or cache `streamGenerateContent`, `generateContent`, `countTokens`, `claimBankedQuotaReset`, `setUserSettings`, `onboardUser`, or any other streaming, inference, or mutation RPC. Requiring `req_body_bytes` in `0` to `65536` on `POST` prevents buffering large or unbounded request bodies just to hash them. For example: `POST daily-cloudcode-pa.googleapis.com/v1internal:loadCodeAssist` with `req_body_bytes: 38` and valid SHA-256 returns `eligible: true`, `ttl_seconds: 15`, and `purge_cache: false`, while `POST daily-cloudcode-pa.googleapis.com/v1internal:onboardUser` returns `eligible: false`, `bypass_reason: "rpc_not_allowlisted"`, and `purge_cache: true`.

## Looking up cache hits and coalescing singleflight callers

### `lookup_or_begin_flight`

For an eligible request, the proxy prunes expired entries at `now_ms`, serves an exact fresh cache hit, joins an active in-flight leader for the exact same key, bypasses if `32` keys are already in flight, or registers itself as the new leader.

**An entry is fresh only while `now_ms < expires_at_ms`, concurrent identical misses coalesce onto one in-flight leader up to a `15`-second wait cap, and waiters always wake cleanly rather than hanging.**

```mermaid
flowchart TD
  A["Eligible request arrives"] --> B{"Fresh cache match?"}
  B -- Yes --> H["Serve cached reply"]
  B -- No --> C{"Same key in flight?"}
  C -- Yes --> W["Join singleflight leader"]
  C -- No --> D{"In-flight table full?"}
  D -- Yes --> X["Bypass to upstream"]
  D -- No --> L["Register as fetch leader"]
```

When `cache` is omitted or `null`, start from the empty cache state (`generation: 0`, `entries: []`, `in_flight: []`, `entry_count: 0`, `total_bytes: 0`). Follow these steps in order:

1. Prune every entry in `cache.entries` where `now_ms >= entry.expires_at_ms`, subtracting each removed entry's `response_bytes` from `total_bytes` and updating `entry_count`.
2. If an entry in `cache.entries` matches all six fields of `cache_key` exactly, update that entry's `last_accessed_ms` to `now_ms` and return `decision: "cache_hit"`, `generation: cache.generation`, `cached_response: { status: 200, headers: entry.headers, body: entry.body, response_bytes: entry.response_bytes }`, and the updated `cache`.
3. Otherwise, if an active record in `cache.in_flight` matches all six fields of `cache_key` and `cache.generation`, increment its `waiter_count` by `1` and return `decision: "join_singleflight"`, `generation: cache.generation`, `cached_response: null`, and the updated `cache`.
4. Otherwise, if `cache.in_flight` already holds `32` or more entries, leave `cache.in_flight` unchanged and return `decision: "bypass_in_flight_full"`, `generation: cache.generation`, `cached_response: null`, and the updated `cache`.
5. Otherwise, append `{ cache_key, generation: cache.generation, ttl_seconds, waiter_count: 0 }` to `cache.in_flight` and return `decision: "fetch_leader"`, `generation: cache.generation`, `cached_response: null`, and the updated `cache`.

Singleflight waiter lifecycle in the live proxy:
- If the leader completes with `stored: true` within `15` seconds, every waiter receives a clone of the stored HTTP `200` response.
- If the leader completes without storing (`non_200_status`, `response_too_large`, `scan_unsafe`, `unsafe_response_headers`, upstream error, leader disconnect), if `purge_dedupe_cache` runs while waiting, or if `15` seconds elapse before leader completion, waiters are released immediately to forward their request directly upstream under the active lease rather than hanging or replaying stale data.

Keep `lease_id` exact and case-sensitive so a cached entry stored for `ls-1` is never returned to `ls-2`. For example: a `fetchConfig` entry stored at `1000150` with `ttl_seconds: 60` has `expires_at_ms: 1060150`; a lookup at `1030000` returns `cache_hit`, while a lookup at `1060150` prunes the expired entry and returns `fetch_leader`.

## Completing leader fetches and enforcing bounds

### `complete_flight`

When a leader request receives its upstream reply and finishes scanning, the proxy validates its generation fence, purges immediately on any lease-invalidation signal, refuses non-200, scan-unsafe, header-unsafe, or oversized replies, strips disallowed headers, and stores valid HTTP `200` entries within the `32`-entry and `2097152`-byte (`2 MiB`) limits.

**Non-200 and scan-unsafe replies are never cached, lease-invalidating responses purge the entire cache immediately, and stale-generation replies finishing after a purge or rotation never modify the new cache.**

Check these rules from top to bottom and return the first match:

| # | Condition | `stored` | `purged` | `store_reason` | Cache effect |
|---|---|---|---|---|---|
| 1 | `flight_generation != cache.generation` | `false` | `false` | `stale_generation` | Leave `cache` untouched |
| 2 | `lease_invalid_header` is `true`, `low_credit_detected` is `true`, or `status` is `401` or `429` | `false` | `true` | `lease_invalidated` | Clear all `entries` and `in_flight`, set `entry_count: 0` and `total_bytes: 0`, increment `generation` by `1` |
| 3 | `status != 200` (for example `403`, `404`, `500`, `503`, `304`, `204`, or `0`) | `false` | `false` | `non_200_status` | Remove this `cache_key` from `in_flight` if present; leave `entries` intact |
| 4 | `scan_unsafe` is `true` (`decode-error` or `decode-cap-exceeded` during stream scan) | `false` | `false` | `scan_unsafe` | Remove this `cache_key` from `in_flight` if present; leave `entries` intact |
| 5 | `ttl_seconds <= 0` | `false` | `false` | `invalid_ttl` | Remove this `cache_key` from `in_flight` if present; leave `entries` intact |
| 6 | `response_bytes < 0` or `response_bytes > 2097152` | `false` | `false` | `response_too_large` | Remove this `cache_key` from `in_flight` if present; leave `entries` intact without evicting |
| 7 | `headers` has a `connection` header naming `content-encoding` while `content-encoding` is also present | `false` | `false` | `unsafe_response_headers` | Remove this `cache_key` from `in_flight` if present; leave `entries` intact |
| 8 | Otherwise (`status == 200`, scan-safe, within budget) | `true` | `false` | `null` | Remove from `in_flight` if present, prune expired, sanitize headers, evict LRU if needed, store entry |

Missing `lease_invalid_header`, `low_credit_detected`, and `scan_unsafe` default to `false`. Missing or `null` `headers` default to `{}`; missing or `null` `body` defaults to `""`. On rows 1 through 7, `evicted_count` is `0`. Checking `flight_generation != cache.generation` first prevents a late `200`, `401`, `429`, or `X-PDD-Lease-Invalid: 1` from an already-rotated old lease from corrupting or wiping the new lease's cache.

On row 8 (storing HTTP `200`):

1. Remove the matching `cache_key` from `cache.in_flight` if present.
2. Remove all expired entries (`now_ms >= entry.expires_at_ms`) and any prior entry with the exact same `cache_key`, adjusting `entry_count` and `total_bytes` without incrementing `evicted_count`.
3. Normalize header names to lowercase ASCII, keep remaining response header values verbatim, and strip hop-by-hop headers (`connection`, `keep-alive`, `proxy-connection`, `proxy-authenticate`, `proxy-authorization`, `te`, `trailer`, `transfer-encoding`, `upgrade`, plus any header named in `connection`), framing header `content-length` (recomputed from raw wire body length on replay), and sensitive headers (`authorization`, `set-cookie`, `alt-svc`, `www-authenticate`).
4. While `entry_count >= 32` or `total_bytes + response_bytes > 2097152`, evict the least-recently-used entry (lowest `last_accessed_ms`, breaking ties by lowest `stored_at_ms`, then earliest item in `entries`), adjust `entry_count` and `total_bytes`, and increment `evicted_count`.
5. Append `{ cache_key, status: 200, headers, body, response_bytes, stored_at_ms: now_ms, last_accessed_ms: now_ms, expires_at_ms: now_ms + ttl_seconds * 1000 }`, increment `entry_count` by `1`, and add `response_bytes` to `total_bytes`.

For example: when `cache` holds two `1048576`-byte entries (`2097152` bytes total) and a new `1024`-byte entry arrives, the proxy evicts the older `last_accessed_ms` entry (`evicted_count: 1`), leaving `entry_count: 2` and `total_bytes: 1049600`; a `2097153`-byte reply returns `stored: false`, `store_reason: "response_too_large"`, `evicted_count: 0`, and evicts nothing.

## Purging immediately on lease changes, mutations, or shutdown

### `purge_dedupe_cache`

On lease invalidation, lease rotation or heartbeat seat `account_id` change, an explicit `X-PDD-Lease-Invalid: 1` signal, a gateway mutation RPC, or proxy shutdown, the proxy wipes the entire dedupe cache and advances the generation fence immediately.

**Every purge clears all cached entries and in-flight slots immediately regardless of whether the session is pinned and increments `generation` even when the cache was already empty, fencing out any late in-flight write.**

Record `cleared_entries` as the prior `entry_count` and `cleared_in_flight` as the prior length of `cache.in_flight`. Return `purged: true`, `cleared_entries`, `cleared_in_flight`, `generation: cache.generation + 1`, `reason`, and the cleared `cache` (`generation: cache.generation + 1`, `entries: []`, `in_flight: []`, `entry_count: 0`, `total_bytes: 0`). For example: purging a cache at `generation: 3` with `1` entry and `1` in-flight leader for `reason: "lease_rotated"` returns `purged: true`, `cleared_entries: 1`, `cleared_in_flight: 1`, `generation: 4`, and an empty `cache` with `total_bytes: 0`.
