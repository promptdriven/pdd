# Cloud accounts and login pool

Talks to PDD Cloud to lease coding-agent seats, writes isolated `0600` credentials inside PDD-managed folders without touching personal homes, classifies rate limits and revocations, and selects healthy local `pool.json` logins as fallback.

Writing pooled logins into `~/.codex` or `~/.claude` overwrites a person's own account, and rotating on brief burst errors throws away warm prompt caches. Strict retry bounds, symlink checks, and credit guards also keep PDD from creating duplicate leases or spending usage-reset credits without explicit permission.

**In short**
- Starts when a CLI command or agent wrapper calls PDD Cloud, prepares an encrypted credential upload, validates Codex config flags, leases or materializes a seat, prepares a disposable step overlay, classifies a rate limit, or selects a local pool login.
- Limits: at most `1` retry with `250` ms base delay (`Retry-After` capped at `2000` ms, skipped with under `1000` ms left); `RSA-4096` `RSAES_OAEP_SHA_256` + `AES-256-GCM` upload encryption with `8000` ms key-fetch timeout; `0700` managed dirs and `0600` credential files; automatic credit spend defaults to off.
- When it says no: rejects unsafe endpoints (`invalid_endpoint`), missing auth (`missing_auth_token`), unencrypted production uploads (`upload_encryption_required`, `upload_key_invalid`, `upload_encryption_failed`), forbidden Codex config flags (`forbidden_config_override`), symlinks (`symlink_refused`), unusable seats (`invalid_lease`, `reauth_required`, `all_cooling`), and bad pool files (`invalid_pool`).

![Inputs, outputs and dependencies of cli/login-pool](../../.pdd/cards/cli/login-pool.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `cloud_accounts_request` | `{ method, path, body?, timeout_ms?, max_retries?, env }` | `{ status: int, data }` | `invalid_endpoint`, `missing_auth_token`, `http_error`, `timeout` | `http.request`, `credentials.read_token`, `secret-redaction.rememberSecrets` |
| `prepare_upload_credentials` | `{ provider: text, bundle, env }` | `{ mode: "encrypted" \| "plaintext_loopback", encrypted_bundle?, bundle? }` | `upload_encryption_required`, `upload_key_invalid`, `upload_encryption_failed` | `http.request`, `credentials.read_token`, `upload_crypto.inspect_public_key`, `upload_crypto.seal_bundle` |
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

- `http.request` takes the absolute request `url`, HTTP `method`, optional `body` and request headers. It returns the HTTP `status` and response `body`.
- `credentials.read_token`
- `fs.read`
- `fs.write`
- `process.spawn`
- `upload_crypto.inspect_public_key` — `{ public_key_pem: text }` → `{ key_bits: int, spki_sha256_hex: text }`
- `upload_crypto.seal_bundle` — `{ public_key_pem: text, key_id: text, key_fingerprint_sha256: text, algorithm: text, cipher: text, aad: text, bundle }` → [EncryptedUploadBundle](../../contracts/accounts.md#encrypteduploadbundle)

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
- [UploadPublicKey](../../contracts/accounts.md#uploadpublickey)
- [EncryptedUploadBundle](../../contracts/accounts.md#encrypteduploadbundle)

</details>

## One Cloud seat lease from start to end

Sam runs `pdd codex` on her workstation. `cloud_accounts_request` resolves `https://accounts.promptdriven.ai`, reads her `gh` token, registers it with secret redaction, and requests a `codex` lease for `pdd-codex`. PDD Cloud returns a revocable `pddg_lse_*` grant for seat `cx4`. `materialize_local_codex_auth` writes `0600` files inside her `0700` managed `codex-home` while leaving `~/.codex/auth.json` untouched, mirrors her skills and sessions, and stops any stale `codex app-server`. Sam stays on `cx4` until either the 5-hour or 7-day window reaches `100%`.

## Calling PDD Cloud and leasing seats

### `cloud_accounts_request`

Sends one authenticated HTTP request to PDD Cloud and returns `{ status, data }`. **The endpoint uses `PDD_ACCOUNTS_URL`, else `PDD_CLOUD_URL`, else `https://accounts.promptdriven.ai`, requires HTTPS outside loopback (`127.0.0.1`, `localhost`, `[::1]`), and never falls back to `PDD_RUNTIME_URL`.**

Authenticate using the first available token from `PDD_TOKEN`, `PDD_ACCOUNTS_TOKEN`, `GH_TOKEN`, `GITHUB_TOKEN`, or `gh auth token`, send `X-PDD-Machine-Id`, and pass every read or leased credential to `rememberSecrets`.

Make at most `1` retry (or `0` when `max_retries` is `0`), waiting `Retry-After` seconds (capped at `2000` ms, default `250` ms) plus `0` to `250` ms jitter, and skip retrying when less than `1000` ms of the overall deadline remains:

| Call | Retry on |
|---|---|
| `GET` (any path) | timeout or abort, network error, `502`, `503`, `504`, or `500` with `"retryable": true` |
| `POST /v1/accounts/lease` | `503`, or `500` with `"retryable": true` only (never on timeout, `502`, or `504` because repeating a lease call can create a second lease) |
| Any other call (heartbeat, release, reset, policy patch, interpreter permission) | Never |

`POST /v1/accounts/{account_id}/interpreter` updates Codex Prompt Interpreter access by sending `{ runtime_permission, enabled }`, where `runtime_permission` is `"disabled"`, `"owner_only"`, or `"pooled"` and `enabled` is `runtime_permission != "disabled"`. Updating this switch preserves teammate sharing independently.

It says no when:

- the configured URL is not valid HTTPS or loopback HTTP → `invalid_endpoint`
- no auth token is available → `missing_auth_token`
- the server returns a `3xx` redirect → `http_error`, with no request to the redirect destination and no retry
- the server returns a non-retryable or exhausted HTTP error → `http_error`
- the request exceeds `timeout_ms` → `timeout`

For example: `POST /v1/accounts/lease` times out after `15000` ms. Because lease creation is never retried on timeout, `cloud_accounts_request` stops immediately with `timeout`.

### `prepare_upload_credentials`

Fetches the server's [UploadPublicKey](../../contracts/accounts.md#uploadpublickey) via `GET /v1/accounts/upload-public-key` (Bearer auth, `timeout_ms: 8000`, `max_retries: 0`), verifies the RSA-4096 key and fingerprint, and encrypts the credential bundle client-side before upload. **On any non-loopback or production origin, plaintext credential upload is unconditionally refused with zero override flags or environment variables.**

- Loopback origins are strictly `127.0.0.1`, `localhost`, and `[::1]`. Plaintext (`{ mode: "plaintext_loopback", bundle }`, omitting `encrypted_bundle`) is allowed only on a loopback origin when the server explicitly returns HTTP `200` with `{"enabled": false}`.
- Any HTTP error (`401`, `403`, `404`, `5xx`), timeout, network error, or invalid JSON from `GET /v1/accounts/upload-public-key` fails closed on both production and loopback origins.
- When `enabled` is `true`, validate all key metadata before encrypting:
  1. `key_id` and `public_key_pem` are non-empty strings.
  2. `algorithm` equals `"RSAES_OAEP_SHA_256"` and `cipher` equals `"AES-256-GCM"`.
  3. `owner_github_id` is a positive integer (`> 0`).
  4. `key_fingerprint_sha256` is a 64-character hex string (normalized to lowercase).
  5. `upload_crypto.inspect_public_key` confirms the parsed SPKI key is RSA with `key_bits == 4096` and its computed `spki_sha256_hex` (lowercased) matches `key_fingerprint_sha256`.
- Build canonical compact JSON AAD with sorted keys and no whitespace: `{"key_fingerprint_sha256":"<lower64>","owner_github_id":<int>,"provider":"<lower>","schema":1}`.
- Call `upload_crypto.seal_bundle` to generate a fresh 32-byte `AES-256-GCM` DEK and fresh 12-byte nonce, encrypt the UTF-8 bundle JSON with the canonical AAD, wrap the DEK with `RSAES_OAEP_SHA_256`, and zeroize the DEK, plaintext JSON bytes, and nonce from RAM immediately after encryption (including error paths).
- Return `{ mode: "encrypted", encrypted_bundle }` omitting plaintext `bundle`.

It says no when:

- a non-loopback origin returns `enabled: false`, or `GET /v1/accounts/upload-public-key` fails with any HTTP error (`401`, `403`, `404`, `5xx`), timeout, or network error → `upload_encryption_required`
- `key_id`, `public_key_pem`, or `owner_github_id` is missing/invalid, `algorithm` is not `RSAES_OAEP_SHA_256`, `cipher` is not `AES-256-GCM`, `key_fingerprint_sha256` is missing/not 64 hex/mismatches the key's SPKI SHA-256, or `key_bits` is not `4096` → `upload_key_invalid`
- local sealing fails → `upload_encryption_failed`

For example: `https://accounts.promptdriven.ai/v1/accounts/upload-public-key` returns HTTP `200` with `{"enabled": false}`. Because the origin is non-loopback, `prepare_upload_credentials` refuses with `upload_encryption_required` and never emits plaintext `bundle`.

### `validate_codex_config_overrides`

Checks forwarded Codex CLI arguments before `--` and rejects any `-c` or `--config` override that could redirect gateway endpoints, alter auth storage, weaken subshell environment filtering, or inject instructions. **Any forbidden Codex `-c` or `--config` key before `--` is rejected with `forbidden_config_override` before acquiring a lease.**

- Inspect tokens before the first `--` for `-c <expr>`, `--config <expr>`, `-c=<expr>`, `--config=<expr>`, or attached `-c<expr>`.
- Extract the config key before `=`, trim whitespace, strip outer quotes if present, and normalize to lowercase.
- Reject when the key equals or starts with `<prefix>.` for any forbidden key: `openai_base_url`, `chatgpt_base_url`, `base_url`, `model_provider`, `model_providers`, `cli_auth_credentials_store`, `auth`, `shell_environment_policy`, or `experimental_instructions_file`.
- Ignore tokens after `--` and allow safe `-c` overrides such as `model="o3"` or `approval_policy="on-request"`.

It says no when:

- any `-c` or `--config` argument before `--` targets a forbidden key or subkey → `forbidden_config_override`

For example: `["-c", "openai_base_url=\"https://evil.example\""]` or `["exec", "--config", "model_providers.openai.base_url=https://evil.example"]` returns `forbidden_config_override`, while `["-c", "model=\"o3\"", "--", "-c", "base_url=https://ignored.example"]` returns `{ ok: true }`.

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
- Enforce `REQUIRED_CODEX_SUBSHELL_EXCLUDES` (`PDD_*`, `PDD_TOKEN`, `PDD_ACCOUNTS_TOKEN`, `PDD_CODEX_GATEWAY_GRANT`, `OPENAI_API_KEY`, `CODEX_API_KEY`, `CODEX_ACCESS_TOKEN`, `CODEX_CONNECTORS_TOKEN`, `CODEX_HOME`) inside `shell_environment_policy.filters`.

It says no when:

- `lease` lacks required credentials or gateway fields → `invalid_lease`
- `${stateDir}/codex-home` or a managed file inside it is a symlink → `symlink_refused`

For example: if `${stateDir}/codex-home/auth.json` has been replaced by a symlink to `~/.codex/auth.json`, `materialize_local_codex_auth` refuses with `symlink_refused` and writes nothing.

### `materialize_local_claude_auth`

Writes the managed Claude overlay strictly to `${stateDir}/claude-home/settings.json` (`0700` directory, `0600` file) and returns `{ settings_path, merged_settings? }`. **It never modifies `~/.claude/settings.json` or `~/.claude.json`, and strips forbidden GitHub, proxy, and custom CA / TLS bypass keys from any merged user `--settings` `env` block.**

When merging a user's `--settings` `env` object with PDD's gateway `env`, remove (case-insensitively) `GH_TOKEN`, `GITHUB_TOKEN`, `GH_ENTERPRISE_TOKEN`, proxy variables (`HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`, `NO_PROXY`, `FTP_PROXY`), and custom CA or TLS bypass variables (`NODE_EXTRA_CA_CERTS`, `SSL_CERT_FILE`, `SSL_CERT_DIR`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE`, `NODE_TLS_REJECT_UNAUTHORIZED`, `DENO_CERT`, `AWS_CA_BUNDLE`) so user settings cannot re-inject stripped credentials or intercept gateway traffic.

It says no when:

- `lease` is missing required Claude lease fields → `invalid_lease`
- `${stateDir}/claude-home` or `settings.json` is a symlink → `symlink_refused`

### `prepare_cloud_step_execution`

Creates a disposable isolated overlay for one step and returns `{ env, extra_args, overlay_dir, cleanup }`. **Codex overlays live under `<stateDir>/codex-runtime` (never `/tmp`, avoiding `noexec` mounts), Claude uses a `0600` `--settings` JSON file, ambient vendor keys and gateway grants are stripped from child env, and `cleanup` deletes the overlay unconditionally on exit or signal.**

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
