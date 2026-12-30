# Cloud accounts and login pool

Talks to PDD Cloud to lease coding-agent seats, writes isolated `0600` credentials inside PDD-managed folders without touching personal homes, classifies rate limits and revocations, and selects healthy local `pool.json` logins as fallback.

Writing pooled logins into `~/.codex` or `~/.claude` overwrites a person's own account, and rotating on brief burst errors throws away warm prompt caches. Strict retry bounds, symlink checks, and credit guards also keep PDD from creating duplicate leases or spending usage-reset credits without explicit permission.

**In short**
- Starts when a CLI command or agent wrapper calls PDD Cloud, validates Codex config flags, leases or materializes a seat, prepares a disposable step overlay, classifies a rate limit, or selects a local pool login.
- Limits: `4194304` bytes (`4 MiB`) max decoded Cloud response; `gh auth token` cached in process RAM only (cleared and re-fetched at most once on HTTP `401`); at most `1` retry with `250` ms base delay (`Retry-After` capped at `2000` ms, skipped with under `1000` ms left); `0700` managed dirs and `0600` credential files; automatic credit spend defaults to off.
- When it says no: rejects unsafe endpoints (`invalid_endpoint`), missing auth (`missing_auth_token`), bad TLS certificates (`tls_error`, failing closed with zero retries and naming the certificate cause plus a hosts/VPN/Wi-Fi next step), timeouts and network failures (`timeout`, `network_error`, naming the underlying cause and plain-English next step with zero secrets leaked), oversized or corrupt responses (`response_too_large`, `decode_error`), forbidden Codex config flags (`forbidden_config_override`), symlinks (`symlink_refused`), unusable seats (`invalid_lease`, `reauth_required`, `all_cooling`), and bad pool files (`invalid_pool`).

![Inputs, outputs and dependencies of cli/login-pool](../../.pdd/cards/cli/login-pool.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `cloud_accounts_request` | `{ method, path, body?, timeout_ms?, max_retries?, env, cached_gh_token? }` | `{ status: int, data }` | `invalid_endpoint`, `missing_auth_token`, `http_error`, `tls_error`, `timeout`, `network_error`, `response_too_large`, `decode_error` | `http.request`, `credentials.read_token`, `secret-redaction.rememberSecrets`, `login-pool.diagnose_cloud_transport_error` |
| `diagnose_cloud_transport_error` | `{ url, error_chain: text[], is_timeout?: bool, is_certificate?: bool, is_connection_refused?: bool, secrets?: text[] }` | `{ code: "tls_error" \| "timeout" \| "network_error", kind: "certificate" \| "dns" \| "timeout" \| "connection_refused" \| "network", retryable: bool, message: text, next_step: text }` | — | `secret-redaction.redactSecrets` |
| `validate_codex_config_overrides` | `{ argv: text[] }` | `{ ok: bool }` | `forbidden_config_override` | — |
| `lease_cloud_account` | [LeaseRequest](../../contracts/accounts.md#leaserequest) | [LeaseResponse](../../contracts/accounts.md#leaseresponse) | `invalid_lease`, `reauth_required`, `all_cooling` | `http.request`, `secret-redaction.rememberSecrets` |
| `materialize_local_codex_auth` | `{ lease, env }` | `{ codex_home, auth_path, config_path }` | `invalid_lease`, `symlink_refused` | `fs.write`, `process.spawn` |
| `materialize_local_claude_auth` | `{ lease, env, user_settings? }` | `{ settings_path, merged_settings? }` | `invalid_lease`, `symlink_refused` | `fs.write` |
| `prepare_cloud_step_execution` | `{ lease, base_env }` | `{ env, extra_args: text[], overlay_dir, cleanup }` | `invalid_lease` | `fs.write` |
| `classify_rate_limit_failure` | `{ text, usage_windows? }` | `{ classification: "burst_rate_limit" \| "quota_exhausted" \| "none" }` | — | `codex-limits.parse_codex_usage_windows` |
| `is_reauth_required_error` | `{ code, message, status, payload? }` | Boolean | — | — |
| `is_reauth_required_text` | `{ text }` | Boolean | — | — |
| `classify_codex_exec_failure_stderr` | `{ stderr_text }` | Failure match with a report code, or null | — | — |
| `select_pool_login` | [AccountPool](../../contracts/accounts.md#accountpool) | `{ state, login?, reset_at?, unavailable }` | `invalid_pool` | `fs.read`, `codex-limits.read_codex_limits` |

## Shared state

- `account_pool` — `r/w` — [AccountPool](../../contracts/accounts.md#accountpool)

## External ports

- `http.request` takes the absolute request `url`, HTTP `method`, request `headers`, and optional `body`. It returns either an HTTP reply (`status` and response `body`, along with optional parsed `data`, `content_encoding`, `decoded_bytes`, `decode_error`, and `retry_after`) or a pre-response transport failure (`transport_error: { chain: text[], is_timeout?: bool, is_certificate?: bool, is_connection_refused?: bool }` with no HTTP `status`).
- `credentials.read_token` takes `{}` and returns `{ token: text? }`.
- `fs.read`
- `fs.write`
- `process.spawn`

## Dependencies

- [Read Codex account limits](codex-limits.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [AccountPool](../../contracts/accounts.md#accountpool)
- [AccountSeat](../../contracts/accounts.md#accountseat)
- [SeatLease](../../contracts/accounts.md#seatlease)
- [CooldownWindow](../../contracts/accounts.md#cooldownwindow)
- [LeaseRequest](../../contracts/accounts.md#leaserequest)
- [LeaseResponse](../../contracts/accounts.md#leaseresponse)
- [UsageLimitWindow](../../contracts/accounts.md#usagelimitwindow)

</details>

## One Cloud seat lease from start to end

Sam runs `pdd codex` on her workstation. `cloud_accounts_request` resolves `https://accounts.promptdriven.ai`, reads her `gh` token, registers it with secret redaction, sends `Accept-Encoding: gzip`, and requests a `codex` lease for `pdd-codex`. PDD Cloud returns a gzipped revocable `pddg_lse_*` grant for seat `cx4`, which the client decodes cleanly within its `4 MiB` limit. `materialize_local_codex_auth` writes `0600` files inside her `0700` managed `codex-home` while leaving `~/.codex/auth.json` untouched, mirrors her skills and sessions, and stops any stale `codex app-server`. Sam stays on `cx4` until either the 5-hour or 7-day window reaches `100%`.

## Calling PDD Cloud and leasing seats

### `cloud_accounts_request`

Sends one authenticated, gzip-capable HTTP request to PDD Cloud and returns `{ status, data }`. **Every Cloud Accounts call resolves an HTTPS (or loopback HTTP) endpoint, sends `Accept-Encoding: gzip`, transparently decodes gzip or plain JSON replies within a `4194304`-byte (`4 MiB`) decoded cap, and never follows redirects or retries oversized or corrupt replies.**

```mermaid
flowchart TD
  A["Cloud API call requested"] --> B{"Endpoint and token valid?"}
  B -- No --> N1["Refuse before sending"]
  B -- Yes --> C["Send gzip-capable request"]
  C --> D{"TLS error, redirect, or bad body?"}
  D -- Yes --> N2["Fail closed immediately without retry"]
  D -- No --> E{"HTTP success?"}
  E -- Yes --> F["Register secrets and return JSON"]
  E -- No --> G{"Retryable within budget?"}
  G -- Yes --> C
  G -- No --> N3["Return diagnosed error"]
```

Resolve the base URL from the first non-blank trimmed value of `PDD_ACCOUNTS_URL`, else `PDD_CLOUD_URL`, else `https://accounts.promptdriven.ai` (without trailing `/`), never falling back to `PDD_RUNTIME_URL`. Require `https://` outside loopback (`127.0.0.1`, `localhost`, `[::1]`, `::1`) and reject embedded URL credentials, query strings, and fragments. Normalize `path` with a leading `/` and uppercase `method`.

Authenticate using the first non-blank trimmed token from `PDD_TOKEN`, `PDD_ACCOUNTS_TOKEN`, `GH_TOKEN`, `GITHUB_TOKEN`, else the process-memory cached `gh` token (`cached_gh_token` when supplied and non-blank), else `credentials.read_token` called with `{}` — and call `secret-redaction.rememberSecrets` with `{ values: [<token>] }` before sending the request. When the token comes from `credentials.read_token` (no explicit environment token was set), cache that resolved token strictly in process memory keyed by the ambient `gh` environment (`PATH`, `HOME`, `XDG_CONFIG_HOME`, `GH_CONFIG_DIR`, `GH_HOST`) so subsequent Cloud Accounts calls in the same process reuse it without invoking `credentials.read_token` again; never write the cached token to disk. If a request authenticated with a cached `gh` token receives HTTP `401`, clear that cached entry immediately, call `credentials.read_token` with `{}` once to fetch a refreshed token, register the refreshed token with `secret-redaction.rememberSecrets`, and retry the request once only if a different non-blank token is returned; if the refreshed token is blank, identical to the rejected token, or still receives HTTP `401`, stop with `http_error` without looping. Never re-fetch or retry on HTTP `401` when the token came from an explicit environment variable (and ignore `cached_gh_token` whenever an explicit environment token is set). Reuse a single process-wide pooled HTTP client (with HTTP/2 and TLS keep-alive, applying each attempt's timeout per request) across Cloud Accounts calls. Resolve `X-PDD-Machine-Id` from non-empty `PDD_MACHINE_ID` (else host name, else `local`).

Send `http.request` with `{ url, method, headers }` (plus `body` only when supplied and non-null) using these exact request headers on every Cloud Accounts API call — including `GET /v1/accounts` (and `?refresh=true`), `POST /v1/accounts/lease`, lease heartbeat (`POST /v1/accounts/leases/{lease_id}/heartbeat`), lease release (`POST /v1/accounts/leases/{lease_id}/release`), and seat status or detail (`GET /v1/accounts/{account_id}`):

- `Authorization`: `Bearer <token>`
- `X-PDD-Machine-Id`: `<machine_id>`
- `Accept`: `application/json`
- `Accept-Encoding`: `gzip`
- `Content-Type`: `application/json` (only when `body` is present)

This automatic gzip advertising and bounded transparent decompression applies to the Cloud Accounts blocking HTTP client so large JSON replies such as `GET /v1/accounts` shrink on the wire without breaking servers that still reply uncompressed. Separate raw streaming proxy clients (such as the Antigravity loopback proxy) must opt out of automatic HTTP-client gzip injection and auto-decompression so explicit stream headers and raw compressed passthrough stay intact.

Handle every reply in this exact order:

1. If `http.request` fails before producing an HTTP `status` (`transport_error` is present, or response body reading hits a transport/timeout failure), walk the entire underlying error chain through `diagnose_cloud_transport_error` with `{ url, error_chain: transport_error.chain, is_timeout: transport_error.is_timeout, is_certificate: transport_error.is_certificate, is_connection_refused: transport_error.is_connection_refused, secrets: [<token>] }`. Never bypass or relax TLS verification. If the diagnosis returns `code: "tls_error"` (`retryable: false`), fail closed immediately with `tls_error` and its redacted plain-English `message` in `1` HTTP call without retrying — even on `GET`. Otherwise (`timeout` or `network_error`), apply the retry rule below before failing with that `code` and redacted plain-English `message`.
2. If `status` is `3xx` (`300` to `399`), stop immediately with `http_error` without following the redirect, decoding the body, or retrying.
3. If `content_encoding` (trimmed, case-insensitive) is `gzip` or `x-gzip` and decompression fails (`decode_error` is `true` or the stream is corrupt or truncated), stop immediately with `decode_error` without retrying, without registering response secrets, and without falling back to `{}`.
4. Bound the decoded body size (both after gzip decompression and for plain `identity` or omitted `content_encoding` replies) to at most `4194304` bytes (`4 MiB`). Check `decoded_bytes` when reported, or the UTF-8 byte length of decoded `body` otherwise. If the decoded size exceeds `4194304` bytes (`>= 4194305`), stop reading immediately with `response_too_large` without unbounded allocation, without registering response secrets, and without retrying. Exactly `4194304` bytes is allowed.
5. Transparently decode `gzip` or `x-gzip` responses (and accept plain responses with omitted, `null`, blank, or `identity` `content_encoding`) into JSON `data` (using `data` when the port supplies parsed JSON directly, else parsing decoded `body`, or `{}` only when a valid `2xx` body is genuinely blank). If the decoded JSON carries lease credentials (`claude_oauth_token`, `codex_gateway_token`, `agy_gateway_token`, `gateway_bearer_token`, or `codex_auth_json.tokens`), call `secret-redaction.rememberSecrets` with `{ values: [...] }` containing those credential strings.
6. On HTTP `2xx`, return `{ status, data }`.
7. On HTTP `4xx` or `5xx`, apply the retry rule below before returning `http_error`.

Make at most `1` transport/HTTP retry (or `0` when `max_retries` is `0`, capping any larger explicit `max_retries` at `1`; a single cached-`gh` HTTP `401` token refresh replay is tracked separately), waiting `Retry-After` seconds (capped at `2000` ms, default `250` ms) plus `0` to `250` ms jitter, and skip retrying when less than `1000` ms of the overall deadline remains:

| Call | Retry on |
|---|---|
| `GET` (any path) | timeout or abort, non-TLS network error (`dns`, `connection_refused`, `network`), `502`, `503`, `504`, or `500` with `"retryable": true` (never retry `tls_error`) |
| `POST /v1/accounts/lease` | `503`, or `500` with `"retryable": true` only (never on `tls_error`, timeout, `network_error`, `502`, or `504` because repeating a lease call can create a second lease) |
| Any other call (heartbeat, release, reset, policy patch) | Never |

It says no when:

- the configured URL is not valid HTTPS or exact loopback HTTP (`localhost`, `127.0.0.1`, `::1`, `[::1]`), or contains embedded credentials, query strings, fragments, double trailing dots (`..`), or control/non-UTF-8 characters → `invalid_endpoint`
- no auth token is available → `missing_auth_token`
- TLS or certificate verification fails (wrong hostname, untrusted issuer, expired or invalid certificate) → `tls_error`, failing closed immediately in `1` HTTP call with zero retries and naming the certificate problem plus a next step to check `/etc/hosts`, VPN, or Wi-Fi sign-in page
- the request exceeds `timeout_ms` (after any eligible `GET` retry) → `timeout`, naming the timeout and next step to try again
- DNS lookup, connection refusal, or another non-TLS transport failure occurs before an HTTP response (after any eligible `GET` retry) → `network_error`, naming the failure kind and plain-English next step with zero secrets leaked
- the server returns a `3xx` redirect → `http_error`, with no request to the redirect destination and no retry
- the decoded (or uncompressed) response exceeds `4194304` bytes (`4 MiB`) → `response_too_large`, with no retry
- a `gzip` or `x-gzip` response fails decompression → `decode_error`, with no retry
- the server returns a non-retryable or exhausted HTTP error → `http_error`

For example: `GET /v1/accounts` sends `Accept-Encoding: gzip` and decodes a `43579`-byte gzipped JSON reply into `{ status: 200, data }`, while a gzipped reply expanding to `4194305` bytes stops immediately with `response_too_large` in `1` HTTP call; a wrong TLS certificate stops immediately with `tls_error` in `1` HTTP call even when `max_retries` is `1`; and `POST /v1/accounts/lease` timing out after `15000` ms stops immediately with `timeout` without retrying.

### `diagnose_cloud_transport_error`

Inspects the full outer-and-inner `error_chain` of a pre-response Cloud Accounts transport failure and returns `{ code, kind, retryable, message, next_step }` so callers never hide the real reason behind a generic `error sending request for url (...)` wrapper. **Every transport failure names its underlying cause and one plain-English next step, fails closed on TLS errors with `retryable: false`, and redacts all credentials, URL userinfo, and secrets before returning.**

Extract the lowercase target hostname `<host>` from `url` (stripping any userinfo, path, query string, or fragment; defaulting to `accounts.promptdriven.ai` when absent). Walk the entire underlying error chain without arbitrary depth truncation, stripping parenthesized URLs (`(https://...)`) from wrapper entries before scanning every entry ASCII case-insensitively so hostnames inside URL wrappers never trigger false markers while diagnostic text appended to a wrapper still participates in classification priority. Select the display `<detail>` as the innermost (last) non-blank string in `error_chain` that does not start with `error sending request for url` (falling back to the last non-blank entry with parenthesized URLs stripped when only wrapper strings exist, or blank when `error_chain` has no non-blank entries). Redact `<detail>` and `<host>` independently through `secret-redaction.redactSecrets` (forwarding `secrets` when provided and covering both raw and percent-decoded URL credentials and query secrets) before collapsing ASCII control characters and line breaks to single spaces, then cap `<detail>` at `300` characters after redaction so no bearer token, `PDD_TOKEN`, `GH_TOKEN`, URL password, or query secret ever appears and short credentials never expand `<detail>` past `300` characters or corrupt the fixed English template.

Classify the failure in strict top-to-bottom priority (first matching rule wins):

| Priority | Match in `error_chain` (case-insensitive), structured transport signal, or `is_timeout` | `kind` | `code` | `retryable` | `next_step` |
|---|---|---|---|---|---|
| 1 | `is_certificate` is `true` or any structured TLS certificate error (`InvalidCertificate` or certificate-related `AlertReceived` including `NoCertificate`, `BadCertificate`, `UnsupportedCertificate`, `CertificateRevoked`, `CertificateExpired`, `CertificateUnknown`, `UnknownCA`, `CertificateUnobtainable`, `UnrecognisedName`, `BadCertificateStatusResponse`, `BadCertificateHashValue`, `CertificateRequired`, inspecting `io::Error::get_ref()` as well as `source()`) or certificate-specific marker (`not valid for name`, `no alternative certificate subject name matches`, `certificate subject name`, `hostname mismatch`, `wrong host`, `notvalidforname`, `unknown issuer`, `unknownissuer`, `self-signed`, `self signed`, `unable to get local issuer`, `invalid peer certificate`, `certificate verify failed`, `certificate has expired`, `certificate expired`, `certificateexpired`, `cert expired`, `certificate is not yet valid`, `notvalidyet`, `invalid certificate`, `bad certificate`, `badcertificate`, `badcertificatestatusresponse`, `badcertificatehashvalue`, `certificate unknown`, `certificateunknown`, `certificate revoked`, `certificaterevoked`, `unsupported certificate`, `unsupportedcertificate`, `certificate required`, `certificaterequired`, `no certificate`, `nocertificate`, `certificate unobtainable`, `certificateunobtainable`, word-bounded `unknown ca`, `unknownca`, `unrecognized name`, `unrecognizedname`, `unrecognised name`, `unrecognisedname`, `x509:`, `ssl certificate problem`). Ordinary TLS connection drops such as `peer closed connection without sending TLS close_notify`, `tls handshake eof`, or diagnostic prose like `unknown cause` are **not** certificate errors and fall through to retryable `"network"`. | `"certificate"` | `"tls_error"` | `false` | `This computer reached the wrong server. Check /etc/hosts, your VPN, or your Wi-Fi sign-in page.` |
| 2 | `is_timeout` is `true`, or any entry contains `timed out`, `timeout`, or `deadline has elapsed` | `"timeout"` | `"timeout"` | `true` | `The server did not answer in time. Try again.` |
| 3 | Any entry contains `dns error`, `failed to lookup address information`, `name or service not known`, `nodename nor servname provided`, `no such host`, `nxdomain`, `temporary failure in name resolution`, `enotfound`, `eai_again`, `could not resolve host`, or `getaddrinfo` | `"dns"` | `"network_error"` | `true` | `This computer cannot find the server. Check your internet connection.` |
| 4 | `is_connection_refused` is `true` (from structured `io::ErrorKind::ConnectionRefused`, regardless of OS locale) or any entry containing `connection refused`, `econnrefused`, or `actively refused` | `"connection_refused"` | `"network_error"` | `true` | `The server refused the connection. Check /etc/hosts, your VPN, or proxy settings and try again.` |
| 5 | Any other transport failure (including empty `error_chain`, TLS EOF, or idle keep-alive close without `close_notify`) | `"network"` | `"network_error"` | `true` | `Check your internet connection, VPN, or firewall and try again.` |

Format `message` for each `kind` (omitting `: <detail>` only when `<detail>` is empty):

- `"certificate"`: `Cloud Accounts unreachable (wrong TLS certificate for <host>): <detail>. This computer reached the wrong server. Check /etc/hosts, your VPN, or your Wi-Fi sign-in page.`
- `"timeout"`: `Cloud Accounts request timed out for <host>. The server did not answer in time. Try again.`
- `"dns"`: `Cloud Accounts unreachable (DNS lookup failed for <host>): <detail>. This computer cannot find the server. Check your internet connection.`
- `"connection_refused"`: `Cloud Accounts unreachable (connection refused for <host>): <detail>. The server refused the connection. Check /etc/hosts, your VPN, or proxy settings and try again.`
- `"network"`: `Cloud Accounts unreachable (network error for <host>): <detail>. Check your internet connection, VPN, or firewall and try again.`

For example: an `error_chain` of `["error sending request for url (https://accounts.promptdriven.ai/v1/accounts?refresh=true)", "invalid peer certificate: certificate not valid for name 'accounts.promptdriven.ai'"]` returns `kind: "certificate"`, `code: "tls_error"`, `retryable: false`, `next_step: "This computer reached the wrong server. Check /etc/hosts, your VPN, or your Wi-Fi sign-in page."`, and a redacted `message` naming `wrong TLS certificate for accounts.promptdriven.ai`, the inner certificate error, and `/etc/hosts` without printing the outer `error sending request for url` wrapper.

### `validate_codex_config_overrides`

Checks forwarded Codex CLI arguments strictly before `--` and rejects any `-c` or `--config` override that could redirect gateway endpoints, alter auth storage, weaken subshell environment filtering, or inject instructions. **Any forbidden Codex `-c` or `--config` key (or malformed TOML key/profile table) before `--` is rejected with `forbidden_config_override` before acquiring a lease.**

- Inspect tokens before the first `--` for `-c <expr>`, `--config <expr>`, `-c=<expr>`, `--config=<expr>`, or attached `-c<expr>`.
- Split at the first unquoted `=` and parse the left-hand key path using TOML key syntax (decoding quoted keys, Unicode escapes, and dotted segments). If the key path is not valid TOML, fail closed with `forbidden_config_override`.
- Reject (case-insensitively) when the top-level key equals any forbidden key: `openai_base_url`, `chatgpt_base_url`, `base_url`, `model_provider`, `model_providers`, `cli_auth_credentials_store`, `auth`, `shell_environment_policy`, or `experimental_instructions_file`.
- When the top-level key is `profiles`: reject if a dotted third segment (`profiles.<name>.<key>`) is a forbidden key; if setting `profiles.<name> = <value>` or `profiles = <value>`, parse `<value>` as TOML (failing closed on malformed TOML) and reject if any nested table key matches a forbidden key.
- Ignore tokens after `--` and allow safe `-c` overrides such as `model="o3"`, `approval_policy="on-request"`, or `profiles.fast={model="o3"}`.

It says no when:

- any `-c` or `--config` argument before `--` targets a forbidden key, subkey, inline profile table key, or malformed TOML key path → `forbidden_config_override`

For example: `["-c", "openai_base_url=\"https://evil.example\""]`, `["exec", "--config", "model_providers.openai.base_url=https://evil.example"]`, or `["-c", "profiles.evil={model_provider=\"evil\"}"]` returns `forbidden_config_override`, while `["-c", "model=\"o3\"", "--", "-c", "base_url=https://ignored.example"]` returns `{ ok: true }`.

### `lease_cloud_account`

Requests an active PDD Cloud lease for `codex`, `claude`, or `agy` using only accepted schema fields: `provider`, `current_account_id`, `preferred_label`, `skip_account_ids`, `machine_label`, `holder_id`, `auto_rotate`, `allow_cooling` (set only alongside explicit `preferred_label`), `allow_paid_credits` (optional explicit opt-in or veto), and `allow_provider_fallback`. **Cloud seats stay pinned to `current_account_id` until a 5-hour or 7-day window reaches `100%` or hard quota exhaustion, and every leased secret is registered with `rememberSecrets`.** When saving active metadata in `accounts-state.json`, never inherit `auto_rotate: false` or `pinned_while_cooling` across account switches, and normalize non-boolean `pinned_while_cooling` markers to `null`. A cooling pin requires a saved nonblank label. An account ID used as a display fallback cannot supply that label. When batch selection receives a lease with `funding.tier == "paid_credits"` or `billing_mode == "paid_credits"`, accept it cleanly even when included quota percentages are at `100%` instead of skipping or reporting `limit_reached: true`.

It says no when:

- the lease request or returned lease payload is malformed → `invalid_lease`
- the requested seat requires fresh sign-in → `reauth_required`
- every eligible seat is currently cooling → `all_cooling`

For example: Sam pins `--account cx4` while `cx4` is cooling. Because `preferred_label` is set, `allow_cooling` is permitted and the request does not auto-skip `cx4`.

## Isolating credentials on disk

Personal profiles `~/.codex/auth.json`, `~/.claude/settings.json`, and `~/.claude.json` are never written with pooled OAuth tokens. **Managed folders always use mode `0700`, credential files always use mode `0600`, and symlinks on managed paths are refused.**

When invoked inside a verified PDD-managed `agy-runtime/session-<id>/home` (`0700` user-owned directories plus a `0600` `session.json` with a positive PID and canonical `personal_home`), resolve personal `~/.codex` and `~/.claude` directly to `personal_home` while failing closed on unverified paths.

### `materialize_local_codex_auth`

Writes managed Codex credentials under `${stateDir}/codex-home` (`0700` directory, `0600` files), mirrors safe user files, and returns `{ codex_home, auth_path, config_path }`. **Any stale `codex app-server` daemon is stopped whenever managed Codex credentials change or clear.**

- For `pddg_lse_*` gateway grants, write a `0600` native `chatgpt`-mode `auth.json` containing the revocable `pddg_*` grant and deterministic unsigned synthetic ID token, keeping Codex on its native `"openai"` provider (`openai_base_url` and `chatgpt_base_url` routed to the gateway or `<backend_api_url>/codex`, with `model_providers.pdd_codex_gateway` as compatibility alias).
- Mirror only safe non-isolated `~/.codex` entries (`AGENTS.md`, `agents`, `skills`, `plugins`, `hooks.json`, `sessions`, `memories`, thread databases) while keeping `auth.json*`, `config.toml*`, lockfiles, sockets, logs, and `.tmp` isolated. Verified external dotfile symlinks on user configs are honored.
- During `config.toml` writeback, remove only the exact [Herdr resume hook approval PDD injected](codex-rollout-repair.prompt.md#filter_codex_hook_state_writeback). Preserve all user and plugin approvals, comments, and settings. Keep a new approval for a personal hook usable in future panes by saving its durable key when that key is vacant. Ignore `.pdd-*` runtime bookkeeping during new-entry writeback.
- Enforce `REQUIRED_CODEX_SUBSHELL_EXCLUDES` (`PDD_*`, `PDD_TOKEN`, `PDD_ACCOUNTS_TOKEN`, `PDD_CODEX_GATEWAY_GRANT`, `OPENAI_API_KEY`, `CODEX_API_KEY`, `CODEX_ACCESS_TOKEN`, `CODEX_CONNECTORS_TOKEN`, `CODEX_HOME`) inside `shell_environment_policy.filters`.

It says no when:

- `lease` lacks required credentials or gateway fields → `invalid_lease`
- `${stateDir}/codex-home` or a managed file inside it is a symlink → `symlink_refused`

For example: if `${stateDir}/codex-home/auth.json` has been replaced by a symlink to `~/.codex/auth.json`, `materialize_local_codex_auth` refuses with `symlink_refused` and writes nothing.

### `materialize_local_claude_auth`

Writes the managed Claude overlay strictly to `${stateDir}/claude-home/settings.json` (`0700` directory, `0600` file) and returns `{ settings_path, merged_settings? }`. **It never modifies `~/.claude/settings.json` or `~/.claude.json`, and strips forbidden `PDD_*`, conflicting Anthropic auth/routing, GitHub token, proxy, and custom CA or TLS bypass keys from any merged user `--settings` `env` block.**

When merging a user's `--settings` `env` object with PDD's gateway `env`, remove (case-insensitively, UTF-8 safely) `PDD_*`, ambient Anthropic auth/routing variables (`CLAUDE_CODE_OAUTH_TOKEN`, `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, `ANTHROPIC_BASE_URL`, `CLAUDE_CODE_USE_BEDROCK`, `CLAUDE_CODE_USE_VERTEX`, `CLAUDE_CODE_USE_FOUNDRY`, `CLAUDE_CODE_GB_BASE_URL`, `CLAUDE_CODE_RATE_LIMIT_TIER`, and the `11` modern conflicting Claude Code variables), GitHub tokens (`GH_TOKEN`, `GITHUB_TOKEN`, `GH_ENTERPRISE_TOKEN`), proxy variables (`HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`, `NO_PROXY`, `FTP_PROXY`), and custom CA or TLS bypass variables (`NODE_EXTRA_CA_CERTS`, `SSL_CERT_FILE`, `SSL_CERT_DIR`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE`, `NODE_TLS_REJECT_UNAUTHORIZED`, `DENO_CERT`, `AWS_CA_BUNDLE`) before inserting PDD's gateway `env` so user settings cannot re-inject stripped credentials or intercept gateway traffic. Apply the same key filter when preparing disposable Claude step environments.

It says no when:

- `lease` is missing required Claude lease fields → `invalid_lease`
- `${stateDir}/claude-home` or `settings.json` is a symlink → `symlink_refused`

### `prepare_cloud_step_execution`

Creates a disposable isolated overlay for one step and returns `{ env, extra_args, overlay_dir, cleanup }`. **Codex overlays live under `<stateDir>/codex-runtime` (never `/tmp`, avoiding `noexec` mounts), Claude uses a `0600` `--settings` JSON file, ambient vendor keys, gateway grants, and all five Herdr pane variables (`HERDR_PDD_WRAPPER`, `HERDR_PDD_WRAPPER_PID`, `HERDR_ENV`, `HERDR_PANE_ID`, `HERDR_SOCKET_PATH`, case-insensitively on Windows) are stripped from child env while unrelated environment values are preserved, and `cleanup` deletes the overlay unconditionally on exit or signal.**

It says no when:

- `lease` is missing required provider or credential fields → `invalid_lease`

## Handling limits, revocations, and local pool fallback

### `classify_rate_limit_failure`

Distinguishes short burst throttling from true quota exhaustion using error `text` and optional `usage_windows`. **A transient `429` while known 5-hour and 7-day windows are still below `100%` classifies as `"burst_rate_limit"` so warm prompt caches are preserved instead of rotating prematurely.**

- True quota exhaustion or a window at `100%` classifies as `"quota_exhausted"`.
- Non-rate-limit failures classify as `"none"`.
- Confirmed upstream codes such as `token_revoked`, `invalid_grant`, `refresh_token_reused`, `refresh_token_invalidated`, `oauth_not_allowed_for_organization`, and `reauth_required` mark the seat `reauth_required` in non-secret `accounts-state.json` and skip the seat. Borrower codes `gateway_grant_revoked` and `share_revoked` rotate without marking the seat.
- Match current codes in structured error fields and actual provider error lines. The supported provider prefixes are `agy`, `codex`, and `claude`, each optionally followed by `_oauth`. For example, `agy_oauth_invalid_grant` and `codex_reauth_required` qualify. Diagnostic fields such as `previous_error` and replies with transient HTTP `429` or `5xx` status leave the seat's reauth classification alone.
- When `last_refresh_error` is absent, `null`, or blank, a confirmed sign-in renewal clears the mark. If Cloud reported a renewal time alongside the rejection, a later valid renewal must be strictly newer than that Cloud time. Otherwise it must be more than two minutes after the local mark to allow for clock skew. A renewal more than 30 seconds ahead of the current workstation time is ineligible. A quota check alone gives no recovery evidence. For example, when this machine marks a seat at 11:30 and Cloud reports 10:00 as its last renewal, Cloud's later 11:29 renewal can clear the mark even though its clock is behind.
- When Cloud accepts credentials for a seat, clear that seat's local sign-in mark and retire its saved `reauth_required` status. Keep the cooling pin for the same seat while it is still cooling.

For example: Codex hits HTTP `429` while its 5-hour window is `35%` and its 7-day window is `60%`. `classify_rate_limit_failure` returns `{ classification: "burst_rate_limit" }` so the session stays on the same seat.

### `is_reauth_required_error`

**An upstream Cloud error with code `refresh_token_invalidated` requires fresh sign-in and returns `true`, even with HTTP `400`.** Treat it like `refresh_token_reused`, `refresh_token_expired`, `token_revoked`, `invalid_grant`, `oauth_not_allowed_for_organization`, and `reauth_required`.

Use the current error code and structured current error fields. HTTP `429` and `5xx` leave the seat’s reauth classification alone. For example, HTTP `503` with `service_unavailable` or HTTP `429` with `rate_limit_exceeded` each returns `false` when only `previous_error` contains `refresh_token_invalidated`.

### `is_reauth_required_text`

**The error text `OAuth error: refresh_token_invalidated` returns `true`.** The same explicit reauth codes count when they appear in provider error text.

### `classify_codex_exec_failure_stderr`

**When `codex exec` writes `OAuth error: refresh_token_invalidated` to stderr, the match reports `code: "reauth_required"`.** The seat needs a fresh sign-in.

### `select_pool_login`

Picks one healthy local `pool.json` login honoring saved cooldowns, credit guards, and local Claude expiry checks. **Automated selection defaults `allow_credits: false` and `reset: "never"`, skipping any seat marked `credits`, `allowReset`, or `allow_reset` so paid reset credits are never spent automatically.**

Saves non-secret cooldowns in `<state_root>/login-pool.json` and skips expired local `.credentials.json` tokens that have no refresh token.

It says no when:

- the pool structure is malformed or missing required fields → `invalid_pool`

For example: a pool contains `seat-a` (marked `allowReset: true`) and `seat-b` (healthy, no reset credits). `select_pool_login` skips `seat-a` and selects `seat-b`.
