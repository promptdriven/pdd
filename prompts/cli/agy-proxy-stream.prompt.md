# AGY proxy compression and stream scan policy

Decides when the `pdd agy` local proxy requests gzipped gateway responses, classifies gateway lease-control and encoding headers, and bounds streaming decompression peeks so compressed bytes flow straight to `agy` without buffering delay.

Without explicit opt-in headers and a bounded streaming gunzip peek, compressed gateway responses either hide structured low-credit errors from the scanner or risk blowing up memory on a gzip bomb, while terminal lease errors can trigger tight retry storms against PDD Cloud.

**In short**
- Starts on every gateway-routed `pdd agy` request, upstream gateway response header, and streamed body chunk.
- Limits: scans at most `4194304` decoded bytes (`4 MiB`) and `65536` bytes (`64 KiB`) per line per response, and passes raw response bytes through untouched in every mode.
- When it says no: explicit `identity` or `gzip;q=0` requests never advertise `X-PDD-Agy-Gzip-Response: 1`, `X-PDD-No-Retry: 1` blocks mid-session re-acquisition loops, and decode errors or cap overflows disable scanning while keeping passthrough intact.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/agy-proxy-stream](../../.pdd/cards/cli/agy-proxy-stream.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `prepare_gateway_gzip_headers` | `{ is_gateway_route: bool, accept_encoding?: text \| null }` | `{ accept_encoding: text \| null, advertise_gzip_response: bool }` | — | — |
| `classify_gateway_response_headers` | `{ status: int, lease_invalid_header: bool, no_retry_header: bool, content_encoding?: text \| null }` | `{ invalidate_lease: bool, reacquire_lease: bool, stream_scan_mode: "plain" \| "gzip" \| "passthrough-only" }` | — | — |
| `evaluate_stream_scan_event` | `{ scan_mode: "plain" \| "gzip" \| "passthrough-only", decoded_bytes_so_far: int, incoming_decoded_bytes: int, max_decoded_bytes: int, decode_error: bool, structured_low_credit_match: bool }` | `{ invalidate_lease: bool, disable_scanner: bool, pass_through_raw_bytes: bool, stop_reason: text \| null }` | — | — |

## Dependencies

- [SeatLease](../../contracts/accounts.md#seatlease)

</details>

## One compressed gateway turn with Sam

Sam runs `pdd agy` and sends a streaming chat request to `daily-cloudcode-pa.googleapis.com` with `Accept-Encoding: gzip, deflate`. Because the call goes to the PDD AGY gateway and allows gzip, the proxy keeps `Accept-Encoding: gzip, deflate` and adds `X-PDD-Agy-Gzip-Response: 1`. The gateway replies HTTP `200` with `Content-Encoding: gzip` and streams `Z_SYNC_FLUSH` chunks; the proxy selects `stream_scan_mode: "gzip"`, forwards every compressed byte directly to `agy` without waiting for EOF, and peeks at the inflated lines under a `4194304`-byte cap. When a split SSE chunk finishes a structured `RESOURCE_EXHAUSTED` JSON error, the scanner invalidates the shared lease immediately while letting the compressed stream reach `agy` intact. **Raw upstream bytes always stream straight through to `agy`, and scanning fails safe on bad gzip or cap overflow without stalling the response.**

## Advertising gzip on gateway requests

### `prepare_gateway_gzip_headers`

A proxy request handler checks whether the call targets the PDD AGY gateway and inspects the child's `Accept-Encoding` header to decide whether to advertise `X-PDD-Agy-Gzip-Response: 1` and ensure `Accept-Encoding` permits `gzip`.

**Only gateway-routed requests whose caller has not explicitly refused gzip advertise `X-PDD-Agy-Gzip-Response: 1` and ensure `gzip` is present in `Accept-Encoding`.**

Check these rules from top to bottom and return the first match:

| # | Condition | `accept_encoding` | `advertise_gzip_response` |
|---|---|---|---|
| 1 | `is_gateway_route` is `false` (direct passthrough) | incoming `accept_encoding` unchanged (`null` if omitted or `null`) | `false` |
| 2 | `accept_encoding` is omitted, `null`, or blank after trimming | `gzip` | `true` |
| 3 | `accept_encoding` explicitly forbids `gzip` (a `gzip` or `x-gzip` token has `q=0`, or the header lists only `identity`, or `*` has `q=0` with no non-zero `gzip` token) | incoming `accept_encoding` unchanged | `false` |
| 4 | `accept_encoding` already allows `gzip` or `x-gzip` with non-zero weight (case-insensitive) | incoming `accept_encoding` unchanged | `true` |
| 5 | Otherwise (for example `deflate, br`) | `<trimmed accept_encoding>, gzip` | `true` |

Direct passthrough calls never inject PDD headers so third-party traffic stays untouched. The resolved `accept_encoding` is also the encoding key used by startup RPC deduplication so gzipped cached replies are never replayed to an `identity`-only caller. For example: a gateway call with `accept_encoding: "identity"` keeps `accept_encoding: "identity"` and returns `advertise_gzip_response: false`, while a gateway call with `accept_encoding: "deflate, br"` returns `accept_encoding: "deflate, br, gzip"` and `advertise_gzip_response: true`.

## Classifying gateway response headers

### `classify_gateway_response_headers`

When the PDD AGY gateway returns HTTP response headers, the proxy decides whether to invalidate the local shared lease, whether to trigger a single mid-session lease re-acquisition, and how to scan the streamed body.

**`X-PDD-No-Retry: 1` always blocks mid-session lease re-acquisition to stop retry storms, while `X-PDD-Lease-Invalid: 1` still invalidates the dead lease immediately.**

```mermaid
flowchart TD
  A["Gateway headers arrive"] --> B{"Status 429 or 401?"}
  B -- Yes --> I["Invalidate lease"]
  B -- No --> C{"Lease invalid header set?"}
  C -- Yes --> I
  C -- No --> K["Keep lease active"]
  I --> D{"Re-acquire allowed without no-retry?"}
  D -- Yes --> R["Re-acquire fresh lease once"]
  D -- No --> S["Stop without re-acquiring"]
```

Compute `invalidate_lease` and `reacquire_lease` from the first matching row:

| # | Condition | `invalidate_lease` | `reacquire_lease` |
|---|---|---|---|
| 1 | `lease_invalid_header` is `true` and `no_retry_header` is `true` | `true` | `false` |
| 2 | `lease_invalid_header` is `true` and `no_retry_header` is `false` | `true` | `true` |
| 3 | `status` is `429` or `401` (with `lease_invalid_header` `false`) | `true` | `false` |
| 4 | Otherwise (including `403` without `lease_invalid_header`, or `200`) | `false` | `false` |

Independently classify `stream_scan_mode` from `content_encoding` (trimmed, case-insensitive, split by `,`):

- Omitted, `null`, blank, or single token `identity` → `plain`
- Single token `gzip` or `x-gzip` → `gzip`
- Any other encoding or multi-encoding chain (such as `br`, `deflate`, or `gzip, br`) → `passthrough-only`

For example: HTTP `403` with `lease_invalid_header: true`, `no_retry_header: true`, and `content_encoding: "gzip"` returns `invalidate_lease: true`, `reacquire_lease: false`, and `stream_scan_mode: "gzip"`; HTTP `403` with `lease_invalid_header: false` and `no_retry_header: true` (policy denial) returns `invalidate_lease: false` and `reacquire_lease: false`. Whenever `invalidate_lease` is `true` here or in `evaluate_stream_scan_event`, the proxy also purges its startup RPC dedupe cache immediately.

## Bounding streaming scan peeks

### `evaluate_stream_scan_event`

As each streamed response chunk is inspected in parallel with raw passthrough, this check enforces the decoded-byte bomb cap, handles corrupt gzip safely, and reports whether a structured low-credit JSON error triggered lease invalidation.

**Every chunk returns `pass_through_raw_bytes: true` so corrupt gzip or a bomb cap overflow disables scanning without ever dropping, altering, or stalling bytes bound for `agy`.**

Check these rules from top to bottom and return the first match:

| # | Condition | `invalidate_lease` | `disable_scanner` | `pass_through_raw_bytes` | `stop_reason` |
|---|---|---|---|---|---|
| 1 | `scan_mode` is `passthrough-only` | `false` | `true` | `true` | `unsupported-encoding` |
| 2 | `decode_error` is `true` | `false` | `true` | `true` | `decode-error` |
| 3 | `decoded_bytes_so_far + incoming_decoded_bytes > max_decoded_bytes` | `false` | `true` | `true` | `decode-cap-exceeded` |
| 4 | `structured_low_credit_match` is `true` | `true` | `true` | `true` | `low-credit-detected` |
| 5 | Otherwise | `false` | `false` | `true` | `null` |

The default `max_decoded_bytes` cap is `4194304` (`4 MiB`). The proxy's upstream HTTP transport keeps automatic client-side gzip injection and auto-decompression disabled so `prepare_gateway_gzip_headers` controls `Accept-Encoding` and `X-PDD-Agy-Gzip-Response: 1` and raw compressed wire bytes plus `Content-Encoding` headers reach this scanner and `agy` untouched. For example: a gzip chunk decoding `65536` bytes when `decoded_bytes_so_far` is `4190000` and `max_decoded_bytes` is `4194304` returns `invalidate_lease: false`, `disable_scanner: true`, `pass_through_raw_bytes: true`, and `stop_reason: "decode-cap-exceeded"`.
