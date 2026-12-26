# Compress Cloud Accounts API responses safely

As a developer running PDD Cloud seat commands, I want Cloud Accounts API calls to request and safely decode gzip responses within a strict decoded size limit, so that account listings and lease operations use far less bandwidth without risking memory exhaustion or silent corruption.

## Acceptance criteria

1. **list-advertises-and-decodes-gzip** Calling `cloud_accounts_request` for `GET /v1/accounts` sends `Accept-Encoding: gzip` with the bearer token and machine ID, transparently decodes a `Content-Encoding: gzip` JSON seat list within the 4194304-byte cap, and returns status 200 with the parsed `accounts` payload.
2. **lease-lifecycle-and-status-use-gzip** Calling `POST /v1/accounts/lease`, `POST /v1/accounts/leases/ls-9/heartbeat`, `POST /v1/accounts/leases/ls-9/release`, and `GET /v1/accounts/acc-1` each send `Accept-Encoding: gzip` and transparently decode `gzip` and `x-gzip` JSON replies while registering leased tokens for redaction.
3. **plain-uncompressed-fallback-works** Calling `GET /v1/accounts` when Cloud replies with uncompressed JSON ("identity" `Content-Encoding`) still sends `Accept-Encoding: gzip` and returns status 200 with the parsed JSON payload.
4. **gzip-cap-boundary-allows-exact-limit** A gzipped `GET /v1/accounts` reply decoding to exactly 4194304 bytes succeeds with status 200 and returns the parsed payload.
5. **oversized-gzip-bomb-rejected-without-retry** A `GET /v1/accounts` reply whose decoded body reaches 4194305 bytes (exceeding the 4194304-byte cap) fails immediately with `response_too_large` in 1 HTTP call without retrying or registering secrets from the rejected payload.
6. **corrupt-gzip-rejected-without-retry** A `GET /v1/accounts` reply with `Content-Encoding: gzip` that fails decompression fails immediately with `decode_error` in 1 HTTP call without retrying or returning an empty JSON object.

## Rules to check

- Every Cloud Accounts API call advertises `Accept-Encoding: gzip`. Forbidden: omitting `Accept-Encoding: gzip` on account list, lease, heartbeat, release, or status requests.
- Oversized responses and gzip bombs never retry, register response secrets, or allocate past 4194304 decoded bytes. Forbidden: returning status 200 or making a second HTTP call when decoded bytes exceed 4194304.
- Corrupt gzip replies never fail open as empty JSON. Forbidden: returning `{}` or retrying when gzip decompression fails.
