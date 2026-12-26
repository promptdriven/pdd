# Cache gh auth tokens in memory across Cloud Accounts calls

As a developer running `pdd claude`, `pdd codex`, or `pdd accounts` commands, I want PDD to cache the resolved `gh auth token` in process memory and refresh it once on HTTP `401`, so that sequential Cloud Accounts API calls avoid repeated `gh` subprocess startups without storing tokens on disk.

## Acceptance criteria

1. **cache-reuses-gh-token** Calling `cloud_accounts_request` twice in the same process without an explicit token environment variable invokes `credentials.read_token` only on the first call (`1` total read across both calls) and sends `Authorization: Bearer gh-cached-tok-1` on both requests.
2. **invalidate-and-refresh-on-401** When a request authenticated with the cached `gh` token receives HTTP `401`, `cloud_accounts_request` invalidates the cached token, calls `credentials.read_token` once to fetch `"gh-refreshed-tok-2"`, registers it with `secret-redaction.rememberSecrets`, retries the request once with the new bearer token, and returns status `200`.
3. **no-401-refresh-loop** When the refreshed token from `credentials.read_token` is unchanged or also receives HTTP `401`, `cloud_accounts_request` stops immediately with `http_error` (HTTP `401`) without retrying again.
4. **env-token-bypasses-gh-cache** When `PDD_TOKEN` is set in `env`, `cloud_accounts_request` never calls `credentials.read_token` (`0` calls), and an HTTP `401` returns `http_error` in `1` HTTP call without refreshing or retrying.

## Rules to check

- The cached `gh` token stays strictly in process memory and is registered for redaction before sending. Forbidden: writing the cached token to disk (`fs.write` = `0`) or looping on repeated `401` replies.
