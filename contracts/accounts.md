# Cloud accounts, seat leases, and agent wrappers

Owner: accounts

## Entity map

```mermaid
erDiagram
    AccountPool {
        string machine_id PK "anonymous host id"
        string updated_at "RFC 3339 UTC timestamp"
    }
    AccountSeat {
        string account_id PK "PDD Cloud UUID"
        string provider "codex claude agy"
        string label "sanitized seat label"
        string status "ready cooling paused reauth_required revoked"
    }
    SeatLease {
        string lease_id PK "Cloud lease id"
        string account_id FK "leased AccountSeat"
        string provider "codex claude agy"
        string holder_id "pdd-codex pdd-claude pdd-agy pdd-step"
    }
    CooldownWindow {
        string account_id FK "cooling AccountSeat"
        string reason "five_hour_limit weekly_limit rate_limited manual_skip"
        string cooling_until "RFC 3339 UTC reset time"
    }
    AgentWrapperConfig {
        string provider PK "codex claude agy"
        string isolated_home FK "PDD-managed home path"
        bool auto_rotate "rotate on exhaustion"
    }
    LeaseRequest {
        string provider "codex claude agy"
        string preferred_label "nullable seat label"
        string holder_id "caller holder token"
    }
    LeaseResponse {
        bool ok "lease granted flag"
        string error_code "nullable all_cooling reauth_required timeout offline"
    }
    SeatVisibilityReport {
        string provider "codex claude agy"
        string label "ANSI-stripped label"
        string status "active cooling reauth_required unassigned"
    }
    UsageLimitWindow {
        string state "ok limit_reached unknown"
        float used_percent "nullable 0 to 100"
        bool limit_reached "triggers CooldownWindow"
    }

    AccountPool ||--o{ AccountSeat : "caches seats"
    AccountPool ||--o{ SeatLease : "tracks active lease"
    AccountSeat ||--o| CooldownWindow : "attaches cooldown"
    AccountSeat ||..o{ SeatLease : "materialized by"
    SeatLease ||..o{ AgentWrapperConfig : "sets isolated home"
    LeaseRequest ||..|| LeaseResponse : "requests lease"
    LeaseResponse ||..o| SeatLease : "grants lease"
    LeaseResponse ||..o| AccountSeat : "identifies seat"
    AccountSeat ||..o{ SeatVisibilityReport : "displays seat"
    SeatVisibilityReport ||--o| UsageLimitWindow : "embeds quota"
    UsageLimitWindow ||..o| CooldownWindow : "reports limit"
```

## Records

### AccountPool
Writer: prompts/cli/login-pool.prompt.md. Local PDD Cloud account state in `~/.local/state/pdd/accounts-state.json` across Codex, Claude Code, and Antigravity (`agy`).

| Field | Type | Req | Rules |
|---|---|---|---|
| machine_id | text | yes | Stable anonymous machine ID sent with Cloud lease requests. |
| machine_label | text | yes | Sanitized single-line host label for Cloud lease audit logs. |
| active_by_provider | object | yes | Embedded map (`codex`, `claude`, `agy`) holding active [SeatLease](#seatlease) metadata. |
| reauth_required | object | yes | Map of locally revoked `account_id` values skipped automatically until re-enrolled. |
| seats | array | yes | Embedded cached [AccountSeat](#accountseat) summaries. |
| updated_at | text | yes | RFC 3339 UTC timestamp of last atomic `0600` write. |

### AccountSeat
Writer: prompts/cli/login-pool.prompt.md. One enrolled PDD Cloud seat for Codex, Claude Code, or Antigravity (`pdd agy`).

| Field | Type | Req | Rules |
|---|---|---|---|
| account_id | text | yes | Opaque PDD Cloud account UUID. |
| provider | text | yes | `codex`, `claude`, or `agy`. |
| label | text | yes | Seat label stripped of ANSI CSI sequences and control chars. |
| is_owner | bool | yes | True when owned by the signed-in user; false when borrowed via share. |
| provider_email | text | no | Normalized lowercase owner email (`<= 254` chars); always null for borrowed or revoked seats. |
| status | text | yes | `ready`, `cooling`, `paused`, `reauth_required`, or `revoked`. |
| runtime_permission | text | no | Codex Prompt Interpreter access mode: `disabled`, `owner_only`, or `pooled` (defaults to `disabled` on new seats, independent of teammate sharing). Older servers omit this field and send `interpreter_enabled` only. |
| interpreter_enabled | bool | yes | Compatible boolean matching `runtime_permission != "disabled"` for Codex Prompt Interpreter calls (defaults to `false` on new seats). |
| cooldown | object | no | Embedded [CooldownWindow](#cooldownwindow) while `status` is `cooling`. |
| quota_as_of | text | no | RFC 3339 UTC time of Cloud's last successful quota check for the seat. A quota timestamp carries no credential generation or rejection ordering. |
| last_refresh_at | text | no | RFC 3339 UTC time of Cloud's last successful sign-in renewal; older replies send `refreshed_at` instead. |
| access_token_expires_at | text | no | RFC 3339 UTC expiry of the seat's current provider access token; always printed as `[redacted]`. |
| last_refresh_error | text | no | Current sign-in renewal error code, such as `agy_oauth_invalid_grant` or `refresh_token_invalidated`. Null when the last renewal worked. |
| quota_checked_at | text | no | Last successful quota check as UTC ISO with milliseconds, or null when unknown. For older list and detail responses that omit the field, the CLI uses `quota_as_of`. |
| quota_age_seconds | int | no | Added with `quota_checked_at`: whole seconds since that time (`>= 0`), or null when unknown. |
| signin_verified_at | text | no | Last successful sign-in verification as UTC ISO with milliseconds, or null when unknown. For older list and detail responses that omit the field, the CLI uses `last_refresh_at` (else `refreshed_at`). |
| signin_age_seconds | int | no | Added with `quota_checked_at`: whole seconds since `signin_verified_at` (`>= 0`), or null when unknown. |
| stale | bool | no | On list and detail, true when the quota check is more than 15 minutes old or the sign-in check is old (token expiry passed, or more than 24 hours with no known expiry). On verification, true when Cloud used a prior quota observation after a failed or skipped live check. |
| verify_status | text | no | Present on verification. One of `verified`, `cooldown`, `unverifiable`, or `refused`. |
| verify_error_code | text | no | Present on verification. A stable diagnostic code, or null. |
| verify_error_message | text | no | Present on verification. A static diagnostic message, or null. |

### SeatLease
Writer: prompts/cli/login-pool.prompt.md. Active materialized credential lease binding one [AccountSeat](#accountseat) to an isolated PDD home or step overlay.

| Field | Type | Req | Rules |
|---|---|---|---|
| lease_id | text | yes | Opaque PDD Cloud lease ID. |
| account_id | text | yes | References [AccountSeat](#accountseat) `account_id`. |
| provider | text | yes | `codex`, `claude`, or `agy`. |
| label | text | yes | Sanitized seat label from [AccountSeat](#accountseat). |
| holder_id | text | yes | `pdd-codex`, `pdd-claude`, `pdd-agy`, or `pdd-step`. |
| isolated_home | text | yes | PDD-managed home (`codex-home`, `claude-home`, or ephemeral `agy` session dir); personal homes stay untouched. |
| expires_at | text | yes | RFC 3339 UTC lease expiry timestamp. |
| pinned | bool | yes | True when pinned via `pdd accounts use` or `pdd agy --account`. |

### CooldownWindow
Writer: prompts/cli/login-pool.prompt.md. Rate-limit cooldown excluding an exhausted [AccountSeat](#accountseat) until quota resets.

| Field | Type | Req | Rules |
|---|---|---|---|
| account_id | text | yes | References [AccountSeat](#accountseat) `account_id`. |
| reason | text | yes | `five_hour_limit`, `weekly_limit`, `rate_limited`, or `manual_skip`. |
| cooling_until | text | yes | RFC 3339 UTC timestamp when seat re-enters the ready pool. |
| reset_credits_available | integer | yes | Available usage-reset credits; PDD never spends credits automatically (only explicit `pdd accounts reset --yes`). |
| reported_at | text | yes | RFC 3339 UTC timestamp when exhaustion was reported. |

### AgentWrapperConfig
Writer: prompts/cli/pdd-agy.prompt.md. Isolated launch settings for `pdd codex`, `pdd claude`, and `pdd agy` keeping personal profiles untouched.

| Field | Type | Req | Rules |
|---|---|---|---|
| provider | text | yes | `codex`, `claude`, or `agy`. |
| binary_path | text | yes | Resolved native `codex`, `claude`, or `agy` executable path. |
| isolated_home | text | yes | PDD-managed home or session directory from [SeatLease](#seatlease). |
| pinned_label | text | no | Explicit label from `pdd agy --account LABEL` (before Antigravity flags) or `pdd accounts use`. |
| auto_rotate | bool | yes | Rotate to next ready seat sorted by soonest weekly reset on mid-session exhaustion. |
| proxy_port | integer | no | Loopback-only (`127.0.0.1`) proxy or gateway port. |
| session_pid | integer | no | Owning wrapper PID stored in ephemeral `agy` `session.json` metadata. |

## Messages

### LeaseRequest
Sent by wrappers (`pdd-codex`, `pdd-claude`, `pdd-agy`), `pdd accounts`, or isolated step runners to PDD Cloud; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| provider | text | yes | `codex`, `claude`, or `agy`. |
| current_account_id | text | no | Sticky [AccountSeat](#accountseat) ID retained while healthy. |
| preferred_label | text | no | Explicit requested label; disables automatic reauth skip retries. |
| skip_account_ids | array | yes | Exhausted or locally revoked [AccountSeat](#accountseat) IDs to bypass. |
| holder_id | text | yes | Caller identity (`pdd-codex`, `pdd-claude`, `pdd-agy`, `pdd-step`). |
| auto_rotate | bool | no | Allow Cloud to pick the next ready seat sorted by soonest weekly reset. |
| allow_cooling | bool | yes | Permits cooling seat only when `preferred_label` is set. |
| allow_paid_credits | bool | no | Optional explicit opt-in (`true`) or veto (`false`) for extra-credits fallback. |
| timeout_ms | integer | yes | Bounded request timeout in ms (default `15000`). |

### LeaseResponse
Returned by PDD Cloud for a [LeaseRequest](#leaserequest); raw credentials materialize directly to `0600` files and are never logged.

| Field | Type | Req | Rules |
|---|---|---|---|
| ok | bool | yes | True when a usable seat lease was granted. |
| lease | object | no | Granted [SeatLease](#seatlease) metadata when `ok` is true. |
| seat | object | no | Resolved [AccountSeat](#accountseat) metadata without raw secrets. |
| rotated_from | text | no | Prior `account_id` when automatic rotation switched seats. |
| error_code | text | no | `all_cooling`, `reauth_required`, `account_unavailable`, `timeout`, or `offline`. |
| next_ready_at | text | no | Soonest RFC 3339 UTC `cooling_until` when `error_code` is `all_cooling`. |
| billing_mode | text | no | Optional funding mode (`included` or `paid_credits`) when granted. |
| preferred_unavailable_fallback | object | no | Optional `{ label, reason }` when a preferred seat was unavailable and Cloud auto-rotated. |

### SeatVisibilityReport
Produced by `codex-seat-visibility` and `pdd accounts status`/`list` to show active seat identity safely; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| provider | text | yes | `codex`, `claude`, or `agy`. |
| label | text | yes | ANSI-stripped seat label from [AccountSeat](#accountseat). |
| owner_login | text | no | GitHub handle of seat owner when borrowed. |
| provider_email | text | no | Owner email; always null for borrowed seats. |
| status | text | yes | `active`, `cooling`, `reauth_required`, or `unassigned`. |
| suppressed | bool | yes | True for non-interactive subcommands (`exec`, `review`, `mcp`) or machine flags (`--json`, `-q`, `--output-format`). |
| usage | object | no | Embedded [UsageLimitWindow](#usagelimitwindow) telemetry when available. |

### UsageLimitWindow
Returned by `codex-limits` over bounded stdio JSON-RPC (`1 MiB` cap) for Codex 5-hour and weekly quota windows; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| state | text | yes | `ok`, `limit_reached`, or `unknown`. |
| used_percent | number | no | Highest active window utilization (`0..100`), or null when `unknown`. |
| five_hour_used_percent | number | no | 5-hour window utilization (`0..100`). |
| five_hour_reset_at | text | no | RFC 3339 UTC 5-hour reset time. |
| weekly_used_percent | number | no | 7-day window utilization (`0..100`). |
| weekly_reset_at | text | no | RFC 3339 UTC 7-day reset time. |
| limit_reached | bool | yes | True at 100%, triggering [CooldownWindow](#cooldownwindow) reporting and rotation. |

### UploadPublicKey
Returned by `GET /v1/accounts/upload-public-key` before uploading credentials; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| enabled | bool | yes | True when the server requires client-side encrypted credential upload. Plaintext (`enabled: false`) is permitted only on loopback origins (`127.0.0.1`, `localhost`, `[::1]`) and is unconditionally refused on non-loopback/production origins. |
| key_id | text | no | Non-empty server key identifier required when `enabled` is true. |
| public_key_pem | text | no | PEM-encoded RSA-4096 SubjectPublicKeyInfo public key required when `enabled` is true. |
| key_fingerprint_sha256 | text | no | 64 lowercase hex SHA-256 digest of the SPKI DER bytes; must match the verified public key when `enabled` is true. |
| algorithm | text | no | Key-wrapping algorithm; must be `RSAES_OAEP_SHA_256` when `enabled` is true. |
| cipher | text | no | Payload cipher; must be `AES-256-GCM` when `enabled` is true. |
| owner_github_id | integer | no | Positive GitHub user ID bound into canonical AAD; required when `enabled` is true. |

### EncryptedUploadBundle
Schema 1 hybrid-encrypted credential envelope sent as `encrypted_bundle` (omitting plaintext `bundle`) to `POST /v1/accounts` and `POST /v1/accounts/{account_id}/credentials`; never logged. AES-256-GCM sealing binds the canonical compact JSON AAD `{"key_fingerprint_sha256":"<lower64>","owner_github_id":<int>,"provider":"<lower>","schema":1}` without sending `aad` as an extra wire field.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema | integer | yes | Always `1`. |
| key_id | text | yes | Verified `key_id` from [UploadPublicKey](#uploadpublickey). |
| key_fingerprint_sha256 | text | yes | Verified 64 lowercase hex SPKI SHA-256 digest matching the RSA-4096 key. |
| algorithm | text | yes | Always `RSAES_OAEP_SHA_256`. |
| cipher | text | yes | Always `AES-256-GCM`. |
| wrapped_key | text | yes | Base64 `RSAES_OAEP_SHA_256` ciphertext wrapping a fresh 32-byte `AES-256-GCM` DEK. |
| nonce | text | yes | Base64 fresh 12-byte `AES-256-GCM` nonce. |
| ciphertext | text | yes | Base64 `AES-256-GCM` ciphertext and authentication tag over the UTF-8 credential bundle JSON using the canonical AAD. |
