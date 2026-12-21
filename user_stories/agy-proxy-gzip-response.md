# Stream gzipped AGY gateway responses safely

As a developer using `pdd agy`, I want the local proxy to opt into gzipped gateway responses and peek inside streamed gzip chunks safely without buffering delay or retry storms, so that bandwidth drops while low-credit and terminal lease signals still invalidate stale leases reliably.

## Acceptance criteria

1. **gateway-advertises-gzip-opt-in** Gateway-routed requests with omitted `Accept-Encoding` set `Accept-Encoding` to "gzip" and advertise `X-PDD-Agy-Gzip-Response: 1`, requests with "deflate, br" append ", gzip" and advertise gzip, and requests already allowing "gzip, deflate" preserve the header and advertise gzip.
2. **explicit-identity-and-passthrough-respected** A gateway request with explicit "identity" or "gzip;q=0" keeps the caller's `Accept-Encoding` and does not advertise `X-PDD-Agy-Gzip-Response: 1`, and a direct passthrough request never injects the header or rewrites `Accept-Encoding`.
3. **no-retry-blocks-terminal-reacquire-storm** HTTP 403 carrying both `X-PDD-Lease-Invalid: 1` and `X-PDD-No-Retry: 1` invalidates the lease without triggering re-acquisition, HTTP 403 carrying only `X-PDD-Lease-Invalid: 1` invalidates and re-acquires once, and HTTP 403 carrying only `X-PDD-No-Retry: 1` keeps the lease intact.
4. **content-encoding-selects-scan-mode** Responses with `Content-Encoding` "gzip" or "x-gzip" select "gzip" scan mode, omitted or "identity" select "plain", and unsupported or chained encodings like "br" or "gzip, br" select "passthrough-only".
5. **gzip-stream-detects-low-credit-without-buffering** A decoded gzip chunk containing a structured low-credit error within the 4194304-byte cap invalidates the lease while passing raw compressed bytes through untouched.
6. **gzip-bomb-and-corrupt-stream-fail-safe** Exceeding the 4194304-byte decoded cap ("decode-cap-exceeded") or hitting corrupt gzip ("decode-error") disables scanning without invalidating the lease and keeps passing raw bytes through untouched.

## Rules to check

- Direct passthrough and explicit `identity` requests never advertise `X-PDD-Agy-Gzip-Response: 1`. Forbidden: rewriting `Accept-Encoding` to gzip when the caller refused gzip or bypassed the gateway.
- Terminal `X-PDD-No-Retry: 1` responses never trigger mid-session re-acquisition loops. Forbidden: setting `reacquire_lease` to true when `no_retry_header` is true.
- Corrupt gzip or bomb-cap overflows never stall or alter raw bytes sent to `agy`. Forbidden: returning `pass_through_raw_bytes` false or invalidating a lease on decode errors.
