# AGY proxy session-ended latch policy

Decides when the `pdd agy` local loopback proxy stops forwarding gateway requests after PDD Cloud definitively ends a session, answers subsequent polls locally with HTTP `403`, and emits one clear notice telling the user to start a new session.

Without a per-lease session-ended latch, stock `agy`'s internal 1-minute background timers (`listExperiments`, `loadCodeAssist`, `fetchAvailableModels`, `fetchUserInfo`) keep hammering PDD Cloud with thousands of doomed `403` requests per day after a lease is revoked or expired, while overly broad latching would break healthy sessions on transient `403` replies, policy denials, or network glitches.

**In short**
- Starts on every gateway-routed `pdd agy` request before dedupe or upstream dialing and on every completed gateway response or transport error.
- Limits: parses at most `16384` bytes (`16 KiB`) of structured JSON from a `403` error body, recognizes `7` definitive session-ended `403` error codes plus the `X-PDD-Lease-Invalid: 1` and `X-PDD-No-Retry: 1` header pair, and prints `1` `stderr` notice per ended lease.
- When it says no: direct passthrough calls, `403` policy denials without lease invalidation, single transient `403` replies without a revocation code, rotatable `X-PDD-Lease-Invalid: 1` replies without `X-PDD-No-Retry: 1` or a definitive code, stale `403` replies from an already-rotated lease, network errors, non-`403` statuses, and successful mid-session lease rotations never latch the session.

![Inputs, outputs and dependencies of cli/agy-proxy-session-end](../../.pdd/cards/cli/agy-proxy-session-end.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `extract_gateway_error_code` | `{ body_text?: text \| null, body_bytes?: int \| null }` | `{ error_code: text \| null }` | — | — |
| `record_gateway_response` | `{ state?: object \| null, is_gateway_route: bool, lease_id?: text \| null, active_lease_id?: text \| null, status?: int \| null, network_error?: bool, lease_invalid_header?: bool, no_retry_header?: bool, error_code?: text \| null, reacquire_succeeded?: bool }` | `{ latched_now: bool, session_ended: bool, invalidate_lease: bool, purge_dedupe_cache: bool, stop_heartbeat: bool, emit_stderr_notice: bool, stderr_notice: text \| null, reason_code: text \| null, state: object }` | — | — |
| `check_session_gate` | `{ state?: object \| null, is_gateway_route: bool, lease_id?: text \| null, method: text, host: text, path: text }` | `{ action: "forward_upstream" \| "respond_local_ended", forward_upstream: bool, local_response: object \| null, state: object }` | — | — |

## Dependencies

- [SeatLease](../../contracts/accounts.md#seatlease)

</details>

## One ended session burst with Sam

At `10:00` Sam leaves `pdd agy` open under lease `ls-1`, and at `14:00` the server ends lease `ls-1`. One minute later, stock `agy`'s background timer fires four concurrent gateway polls (`listExperiments`, `loadCodeAssist`, `fetchAvailableModels`, and `fetchUserInfo`). The first reply comes back HTTP `403` with `{"code": "gateway_grant_revoked", "detail": {"error": "gateway_grant_revoked"}}`; `extract_gateway_error_code` extracts `gateway_grant_revoked`, and `record_gateway_response` latches lease `ls-1` as ended, invalidates the local lease, purges the dedupe cache, stops heartbeats, and prints one line on `stderr`: `pdd agy: this session has ended on the server. Start a new pdd agy session.`. When the second already-in-flight poll returns `403` milliseconds later, the proxy sees `ls-1` is already latched and suppresses any duplicate notice. On every subsequent 1-minute tick, `check_session_gate` answers all four background polls locally with HTTP `403` and zero upstream requests while leaving direct passthrough calls untouched; when Sam opens a fresh `pdd agy` session under lease `ls-2`, gateway forwarding resumes normally. **Only a definitive gateway `403` session revocation latches a lease, it prints the user notice exactly once, and every subsequent gateway poll for that ended lease stays local with zero upstream traffic.**

## Session-ended latch state

An unlatched starting state has `ended: false`, `ended_lease_id: null`, `reason_code: null`, `notice_emitted: false`, and `blocked_request_count: 0`. Whenever an operation receives `state` omitted or `null`, start from that unlatched state. Every state field is scoped to one local proxy instance and bound to the exact trimmed `lease_id` that ended, so a fresh session or a genuinely new non-blank `lease_id` never inherits an older lease's ended latch, while a cleared `null` or blank `lease_id` never accidentally unlatches an ended session.

## Extracting structured gateway error codes

### `extract_gateway_error_code`

A proxy response handler inspects a bounded slice of an HTTP `403` response body to pull out the structured gateway error code without ever matching free-form prose or HTML error pages.

**Only structured JSON string error fields inside a body of at most `16384` bytes (`16 KiB`) produce an error code; prose, HTML, integer codes, and oversized bodies always return `null`.**

Check these rules from top to bottom and return the first match:

| # | Condition | `error_code` |
|---|---|---|
| 1 | `body_bytes` is provided and `> 16384`, or `body_text` is omitted, `null`, blank after trimming, or longer than `16384` UTF-8 bytes | `null` |
| 2 | `body_text` is not valid JSON or its top-level value is not a JSON object | `null` |
| 3 | Top-level `code` is a non-empty string after trimming | trimmed ASCII-lowercased `code` |
| 4 | Top-level `error` is a non-empty string after trimming | trimmed ASCII-lowercased `error` |
| 5 | `error` is an object and `error.code` is a non-empty string after trimming | trimmed ASCII-lowercased `error.code` |
| 6 | `detail` is an object and `detail.error` is a non-empty string after trimming | trimmed ASCII-lowercased `detail.error` |
| 7 | `detail` is an object and `detail.code` is a non-empty string after trimming | trimmed ASCII-lowercased `detail.code` |
| 8 | Otherwise | `null` |

Never inspect `message`, string `detail` text, or numeric `code` values (such as Google's `{"error": {"code": 403, "message": "..."}}`). When an earlier candidate field is non-string or blank, continue checking later rows in order. For example: `{"code": 403, "error": {"code": " LEASE_REVOKED "}}` at `body_bytes: 16384` skips numeric `code` and returns `error_code: "lease_revoked"`, while `{"detail": "gateway_grant_revoked"}` or a body with `body_bytes: 16385` returns `error_code: null`.

## Recording gateway responses and latching ended leases

### `record_gateway_response`

When a forwarded request finishes or hits a transport error, the proxy decides whether PDD Cloud definitively ended the active lease, whether to clean up local lease state and stop heartbeats, and whether to emit the single `stderr` notice.

**Only a gateway-routed HTTP `403` for the active lease carrying either a definitive session-ended error code or both `X-PDD-Lease-Invalid: 1` and `X-PDD-No-Retry: 1` (without a successful mid-session re-acquisition) latches the lease and prints the `stderr` notice once.**

```mermaid
flowchart TD
  A["Response or error arrives"] --> B{"Gateway route for active lease?"}
  B -- No --> K["Keep current state"]
  B -- Yes --> C{"Mid-session re-acquire succeeded?"}
  C -- Yes --> R["Reset to active state"]
  C -- No --> D{"HTTP 403 with revocation code or terminal headers?"}
  D -- No --> K
  D -- Yes --> E{"Already latched for this lease?"}
  E -- Yes --> S["Stay ended without duplicate notice"]
  E -- No --> L["Latch lease ended and emit notice once"]
```

Normalize inputs before evaluating rules:
- Omitted or `null` `state` starts from the unlatched starting state `{ ended: false, ended_lease_id: null, reason_code: null, notice_emitted: false, blocked_request_count: 0 }`.
- Omitted or `null` boolean flags (`network_error`, `lease_invalid_header`, `no_retry_header`, `reacquire_succeeded`) default to `false`.
- `lease_id` and optional `active_lease_id` are trimmed (`null` when omitted, `null`, or blank).
- `normalized_code` is trimmed and ASCII-lowercased `error_code` (`null` when omitted, `null`, or blank).

The `7` definitive session-ended `403` error codes are:
- `gateway_grant_revoked`
- `gateway_grant_expired`
- `lease_expired`
- `lease_revoked`
- `lease_not_found`
- `invalid_lease`
- `share_revoked`

The fixed single-line user notice (containing zero lease IDs, grant tokens, or raw upstream text) is:
`pdd agy: this session has ended on the server. Start a new pdd agy session.`

First, if `is_gateway_route` is `true`, `lease_id` is non-null, (`active_lease_id` is `null` or `active_lease_id == lease_id`), `state.ended` is `true`, and `state.ended_lease_id != lease_id`, reset `state` to the unlatched starting state so an older ended lease never taints a new lease.

Then evaluate these rules from top to bottom and return the first match:

| # | Condition | Outcome |
|---|---|---|
| 1 | `is_gateway_route` is `false`, or `lease_id` is `null`, or (`active_lease_id` is non-null and `active_lease_id != lease_id`) | `latched_now: false`, `session_ended: state.ended`, `invalidate_lease: false`, `purge_dedupe_cache: false`, `stop_heartbeat: false`, `emit_stderr_notice: false`, `stderr_notice: null`, `reason_code: state.reason_code`, `state` unchanged |
| 2 | `reacquire_succeeded` is `true` | Reset `state` to unlatched starting state; return `latched_now: false`, `session_ended: false`, `invalidate_lease: false`, `purge_dedupe_cache: false`, `stop_heartbeat: false`, `emit_stderr_notice: false`, `stderr_notice: null`, `reason_code: null` |
| 3 | `network_error` is `true`, or `status` is omitted/`null`, or `status != 403` | `latched_now: false`, `session_ended: state.ended`, `invalidate_lease: false`, `purge_dedupe_cache: false`, `stop_heartbeat: false`, `emit_stderr_notice: false`, `stderr_notice: null`, `reason_code: state.reason_code`, `state` unchanged |
| 4 | `normalized_code` is NOT one of the `7` definitive codes AND (`lease_invalid_header` is `false` or `no_retry_header` is `false`) | `latched_now: false`, `session_ended: state.ended`, `invalidate_lease: false`, `purge_dedupe_cache: false`, `stop_heartbeat: false`, `emit_stderr_notice: false`, `stderr_notice: null`, `reason_code: state.reason_code`, `state` unchanged |
| 5 | Definitive `403` matches and `state.ended` is already `true` for this `lease_id` | Keep `state` completely unchanged (preserving original `reason_code` and `blocked_request_count`); return `latched_now: false`, `session_ended: true`, `invalidate_lease: false`, `purge_dedupe_cache: false`, `stop_heartbeat: false`, `emit_stderr_notice: false`, `stderr_notice: null`, `reason_code: state.reason_code` |
| 6 | Definitive `403` matches for the first time on this `lease_id` | Resolve `effective_reason` to `normalized_code` if it is one of the `7` definitive codes, else `gateway_grant_revoked`; set `state` to `{ ended: true, ended_lease_id: lease_id, reason_code: effective_reason, notice_emitted: true, blocked_request_count: 0 }`; return `latched_now: true`, `session_ended: true`, `invalidate_lease: true`, `purge_dedupe_cache: true`, `stop_heartbeat: true`, `emit_stderr_notice: true`, `stderr_notice: "pdd agy: this session has ended on the server. Start a new pdd agy session."`, `reason_code: effective_reason` |

Policy denials such as `403` `gateway_request_rejected` or `owner_only_endpoint` (even with `X-PDD-No-Retry: 1`, because `X-PDD-Lease-Invalid: 1` is absent), rotatable `403` replies with `X-PDD-Lease-Invalid: 1` and `no_retry_header: false` without a definitive code, single transient `403` errors such as `permission_denied` or empty bodies, stale in-flight `403` replies whose `lease_id != active_lease_id`, network errors (`network_error: true`), `401`, `429`, `5xx`, and `200` replies fall through Rules 1, 3, and 4 and leave a healthy session active. For example: a first `403` with `error_code: "gateway_grant_revoked"` on `ls-1` returns `latched_now: true`, `emit_stderr_notice: true`, and `stop_heartbeat: true`; a second concurrent `403` on `ls-1` (even with `error_code: "lease_expired"`) matches Rule 5 and preserves `reason_code: "gateway_grant_revoked"` with `emit_stderr_notice: false` and `stderr_notice: null`.

## Gating outgoing requests after session end

### `check_session_gate`

Before running startup RPC deduplication or dialing the PDD Cloud gateway, the proxy checks whether the active `lease_id` is already latched as ended so background timers and further gateway calls stay strictly local.

**Once a lease is latched as ended, every gateway-routed call under that same `lease_id` (or when `lease_id` has been cleared to `null`/blank) receives a local HTTP `403` response with zero upstream requests, while direct passthrough calls and any genuinely new non-blank `lease_id` continue forwarding normally.**

Normalize `state` (omitted/`null` starts unlatched) and normalize `lease_id` by trimming whitespace (`null` when omitted, `null`, or blank). Check these rules from top to bottom and return the first match:

| # | Condition | `action` | `forward_upstream` | `local_response` | `state` change |
|---|---|---|---|---|---|
| 1 | `is_gateway_route` is `false` | `forward_upstream` | `true` | `null` | unchanged |
| 2 | `state.ended` is `true` and (`lease_id` is `null` or `lease_id == state.ended_lease_id`) | `respond_local_ended` | `false` | local `403` ended response below | increment `blocked_request_count` by `1` |
| 3 | `state.ended` is `true`, `lease_id` is non-null, and `lease_id != state.ended_lease_id` | `forward_upstream` | `true` | `null` | reset to unlatched starting state |
| 4 | Otherwise | `forward_upstream` | `true` | `null` | unchanged |

When Rule 2 fires, resolve `safe_code` to `state.reason_code` if it is one of the `7` definitive codes, else `gateway_grant_revoked`. Never interpolate `lease_id`, `host`, `path`, or `method` into `local_response`. Build `local_response` as:
- `status: 403`
- `headers`: `{ "content-type": "application/json", "cache-control": "no-store", "x-pdd-lease-invalid": "1", "x-pdd-no-retry": "1" }`
- `body` (matching the PDD Cloud dual JSON error envelope with fixed static message `Your PDD Antigravity session has ended. Start a new pdd agy session.`):
  `{ "code": "<safe_code>", "message": "Your PDD Antigravity session has ended. Start a new pdd agy session.", "error": { "code": "<safe_code>", "message": "Your PDD Antigravity session has ended. Start a new pdd agy session." }, "detail": { "error": "<safe_code>", "message": "Your PDD Antigravity session has ended. Start a new pdd agy session." } }`

Because Rule 2 applies to every gateway-routed `method`, `host`, and `path` under the latched `lease_id` (including after local lease invalidation clears `lease_id` to `null` or blank), recurring background polls (`listExperiments`, `loadCodeAssist`, `fetchAvailableModels`, `fetchUserInfo`, `fetchAdminControls`, `fetchConfig`, `userinfo`) and any later gateway RPCs stop immediately with zero upstream calls, while Rule 1 guarantees direct passthrough traffic (`is_gateway_route: false`) is never blocked or altered. For example: after `ls-1` latches with `reason_code: "gateway_grant_revoked"`, `POST daily-cloudcode-pa.googleapis.com/v1internal:listExperiments` on `ls-1` (or with `lease_id: null`) returns `action: "respond_local_ended"`, `forward_upstream: false`, `local_response.status: 403`, and increments `blocked_request_count`, while the same call under new non-blank lease `ls-2` resets the latch and returns `action: "forward_upstream"` and `forward_upstream: true`.
