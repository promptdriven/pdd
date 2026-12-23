# Reuse Codex catalog metadata safely and honor telemetry opt-out

As a developer running consecutive `pdd codex` commands, I want the launcher to deduplicate and conditionally reuse `/codex/models` and safe `/ps/plugins/installed` responses per account while passing through explicit `analytics.enabled` settings, so that repeated runs stop re-downloading full catalogs and never leak cached seats or fake telemetry.

## Acceptance criteria

1. **dedupe-and-reuse-models-catalog** When `pdd codex` fetches `/codex/models?client_version=0.179.0` for seat `acc_alpha` on plan `pro`, an in-run concurrent duplicate coalesces, a follow-up run `17` seconds later serves the cached catalog locally with zero upstream transfer, and a stale run after `300` seconds sends `If-None-Match` and turns an upstream HTTP `304` into a `200` catalog reply while refreshing cache freshness.
2. **isolate-cache-across-accounts-and-changes** Switching seats from `acc_alpha` to `acc_beta` on the same `pro` plan, changing plan, owner-solo mode, or `client_version`, or observing a newer upstream `X-Models-Etag` never serves the prior cached catalog (fetching fresh on key mismatch and marking models stale on `X-Models-Etag` change).
3. **purge-cache-on-auth-failure-and-reject-local-spoofing** An upstream HTTP `401` or `403` immediately purges cached entries for that account and returns the real status without serving cached data, and any loopback request failing a single guard (wrong session nonce, mismatched bearer grant, non-loopback `Host`, or browser `Origin` header) is rejected with HTTP `403`.
4. **safe-plugins-installed-cache-and-signed-url-bypass** Safe `GET /ps/plugins/installed?limit=200` requests reuse the `120`-second per-account cache, while `GET /ps/plugins/installed` with `includeDownloadUrls=true` (plain or percent-encoded), any `200` response carrying signed download URLs or secret credentials, or any `POST`/`DELETE` under `/ps/plugins/*` bypasses caching and plugin mutations purge cached plugin entries.
5. **respect-explicit-analytics-opt-out-and-opt-in** Setting `PDD_CODEX_ANALYTICS=false` prepends `-c analytics.enabled=false`, an explicit CLI `-c analytics.enabled=true` overrides `PDD_CODEX_ANALYTICS=0` without emitting a conflicting override, and an unset `PDD_CODEX_ANALYTICS` preserves `~/.codex/config.toml` and native defaults untouched.
6. **never-cache-or-fake-telemetry-and-inference** `POST /codex/analytics-events/events`, `/responses` SSE or WebSocket upgrade requests, and requests with an invalid lease or `PDD_CODEX_CATALOG_CACHE=0` always pass through directly without caching or faking HTTP `200` responses.

## What must not change

- Personal `~/.codex/auth.json` stays untouched and `/responses` SSE and WebSocket streams pass through without buffering.
- Unpinned shared lease acquisition, revocation invalidation, and `exec` failover keep existing behavior.

## Rules to check

- Cached catalogs never cross accounts, plans, owner-solo modes, or CLI versions. Forbidden: reusing a cached catalog when `account_id` differs, when the lease is invalid, on negative clock skew, or after an upstream `401`/`403`.
- Signed download URLs and secrets are never cached. Forbidden: caching `includeDownloadUrls=true` requests (plain or percent-encoded) or `200` responses containing signed URLs or secret fields.
- Telemetry opt-out works strictly through Codex's native `analytics.enabled` configuration. Forbidden: faking HTTP `200` responses for `/codex/analytics-events/events` or overriding an explicit user CLI `-c analytics.enabled=true`.
