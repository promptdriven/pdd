# Cloud accounts and login pool

Own `src/login-pool.mjs` and its modular helpers under `src/accounts/`
(`toml-codec.mjs`, `cloud-error.mjs`, `cloud-client.mjs`, `cloud-state.mjs`,
`codex-mirror.mjs`, `codex-config.mjs`, `codex-home.mjs`, `claude-config.mjs`,
`claude-args.mjs`, `step-overlay.mjs`, `cloud-leases.mjs`, `pool-env.mjs`,
`local-pool.mjs`, `runtime-session.mjs`). Export the Cloud Accounts client, isolated `0700`
local Codex home and `0600` lease materializers, disposable `0700` Codex step
overlay, Stick-Until-100% and burst-`429` / `reauth_required` classifiers, and
internal multi-harness fallback helpers:
`resolveCloudAccountsEndpoint(env)`,
`resolveCloudAccountsToken({cwd, env}, ports)`,
`cloudAccountsRequest(method, path, options, ports)`,
`listCloudAccounts({refresh, cwd, env, timeoutMs}, ports)`,
`accountsStatePath(env)`,
`pddManagedCodexHome(env)`,
`managedCodexAuthPath(env)`,
`managedCodexConfigPath(env)`,
`pddManagedClaudeHome(env)`,
`managedClaudeSettingsPath(env)`,
`claudeTokenFingerprint(token)`,
`readCloudAccountsState({env}, ports)`,
`writeCloudAccountsState(state, {env}, ports)`,
`isCloudAccountsActive({env, poolPath, provider}, ports)`,
`isReauthRequiredAccount(entry)`,
`isReauthRequiredFailure(errorOrText)`,
`isExplicitReauthCodeFailure(errorOrText)`,
`isGatewayGrantRevokedFailure(errorOrText)`,
`markLocalAccountReauthRequired(accountId, {env}, ports)`,
`stripCodexAuthBundle(authJson)`,
`localCodexHome(env)`,
`localCodexAuthPath(env)`,
`localCodexConfigPath(env)`,
`isIsolatedCodexHomeEntry(name)`,
`isSafeCodexSourceEntry(fs, src, targetRoot)`,
`buildSyntheticGatewayIdToken({planType})`,
`stopCodexAppServerDaemon(codexHome, options)`,
`materializeLocalCodexAuth(authOrLease, {env, previousManagedCodexGateway, previousCodexModelProvider}, ports)`,
`restoreLocalCodexGatewayConfig({env, previousModelProvider, removeAuthFile}, ports)`,
`materializeLocalClaudeAuth(lease, {env, previousManagedBaseUrl}, ports)`,
`restoreLocalClaudeGatewayConfig({env, managedTokenHashes}, ports)`,
`buildClaudeGatewaySettingsOverlay(lease, {env, userSettings}, ports)`,
`createClaudeStepSettingsOverlay(lease, {env, tmpRoot, userSettings}, ports)`,
`REQUIRED_CODEX_SUBSHELL_EXCLUDES`,
`createCodexStepOverlay(authOrLease, {env, tmpRoot}, ports)`,
`buildClaudeStepEnv(baseEnv, lease, ports)`,
`prepareCloudStepExecution(lease, baseEnv, ports)`,
`classifyRateLimitFailure(text, usageWindows)`,
`extractRateLimitReport(text, accountOrWindows)`,
`reportCloudAccountUsage(accountId, report, {cwd, env, timeoutMs}, ports)`,
`resetCloudAccountUsage(accountId, options, {cwd, env, timeoutMs}, ports)`,
`leaseCloudAccount(request, {cwd, env, timeoutMs, maxRetries}, ports)`,
`isCreditOrResetAccount(entry)`,
`selectCloudPoolLogin(options, ports)`,
`exhaustCloudPoolLogin(options, ports)`,
`resolvePoolPath({env, poolPath})`,
`loadLoginPool({cwd, env, poolPath, fallbackAgent}, ports)`,
`loginEnvironment(baseEnv, login)`, `isQuotaExhaustionMessage(text)`, `isAuthFailureMessage(text)`,
`readPoolCooldowns({stateRoot, now}, ports)`,
`markLoginExhausted({stateRoot, loginId, resetAt, reason, now}, ports)`,
`clearPoolCooldowns({stateRoot}, ports)` and
`selectPoolLogin({cwd, env, poolPath, pool, fallbackAgent, stateRoot, allowLimited, allowCredits, allowedKinds}, ports)`.

## Domain decisions

- **Isolated PDD-managed Codex home (`pddManagedCodexHome`):** Local Codex lease materialization writes exclusively inside `${PDD_STATE_DIR || join(XDG_STATE_HOME, "pdd") || ~/.local/state/pdd}/codex-home` (mode `0700`), never reading from or writing to `~/.codex/auth.json`. Plain `codex logout` or `codex login` against `~/.codex` cannot revoke PDD Cloud tokens or mutate credentials under running `codex app-server` processes, and legacy `[model_providers.pdd_codex_gateway]` entries in `~/.codex/config.toml` are cleaned up safely without touching `~/.codex/auth.json`.
- **Zero-plaintext local Codex keys (`gateway_grant` + native `"openai"` provider routing):** Both owner and shared Codex leases materialize `gateway_grant` passes (`delivery_mode: "gateway_grant"`) with zero real OpenAI `access_token`, `id_token` or `refresh_token` written to disk. Both `pddManagedCodexHome(env)` and `createCodexStepOverlay` (for `pddg_lse_*` grants, with `prepareCloudStepExecution` forwarding account `plan_type` / `plan`) keep Codex on its native `"openai"` provider (`openai_base_url` and `chatgpt_base_url` pointed at the gateway, no top-level `model_provider`, and `[model_providers.pdd_codex_gateway]` retained solely as a compatibility alias for older saved sessions) alongside a `0600` native `chatgpt`-mode `auth.json` (`tokens.access_token` set to the short-lived revocable `pddg_*` grant, `tokens.refresh_token: ""`, `tokens.account_id: "acct_pdd_gateway"`, and a deterministic unsigned `id_token` from `buildSyntheticGatewayIdToken`), falling back to `model_provider = "pdd_codex_gateway"` with `PDD_CODEX_GATEWAY_GRANT` and no `<overlay>/auth.json` only for legacy non-`pddg_lse_*` grants. Keeping local sessions on native `"openai"` with `chatgpt` auth lets `codex resume` and `codex fork` resume sessions saved under `"openai"` (as well as older `"pdd_codex_gateway"` sessions) without sending `pddg_*` grants to `api.openai.com`, and lets `codex app-server` `account/rateLimits/read` (`/status`) read usage windows through the gateway. When the grant token embeds its lease ID (`pddg_lse_<hex>_<secret>`), normalize `codex_gateway_url` by stripping any trailing `/lse_<id>` segment to the constant `<origin>/v1/codex-gateway` base URL and omit static `http_headers` in `managedCodexConfigPath(env)` so `config.toml` stays constant across syncs and account switches. Whenever local Codex credentials in a `CODEX_HOME` are mutated or cleaned up, `stopCodexAppServerDaemon` stops any stale background `app-server-daemon` caching prior OAuth state in memory. Preserve backward compatibility for legacy non-`pddg_lse_` `pddg_*` grants and legacy `direct_stripped` responses (`tokens.refresh_token: ""` so only PDD Cloud refreshes single-use OpenAI refresh tokens).
- **Cold-start resilience and opt-in live refresh:** `cloudAccountsRequest` defaults `timeoutMs` to `20_000` ms (`gh auth token` budget up to `10_000` ms) and `listCloudAccounts` defaults `timeoutMs` to `30_000` ms, `leaseCloudAccount` defaults `timeoutMs` to `15_000` ms (enforcing `timeoutMs` as an overall wall-clock deadline across bounded `reauth_required` skip retries and `maxRetries: 0` on `--quiet` shell-hook sync), and `listCloudAccounts({refresh = false})` appends `?refresh=true` only when `refresh === true`.
- **One retry rule for short server failures (`shouldRetryCloudFailure` and `cloudRetryDelayMs` in `cloud-client.mjs`):** The Cloud runs on an always-on host, so a short failure is a `5xx` reply, not a cold-start timeout. `cloudAccountsRequest` makes at most `1` retry (unless the caller passes `maxRetries`; `0` turns retries off) and only for these calls and failures:

  | Call | Retry on |
  |---|---|
  | `GET` (any path) | timeout/abort, network error, `502`, `503`, `504`, and `500` only when the reply body (top level or `detail`) has `"retryable": true` |
  | `POST /v1/accounts/lease` | `503`, and `500` with `"retryable": true` |
  | any other call (including lease heartbeat and release) | never |

  A repeated lease request issues a new lease, and the server keeps no idempotency key. A `503` or a `500` marked retryable means the server did not issue a lease, so those retries are safe. A timeout, `502`, `504` or network error can arrive after the server issued a lease (gateway leases live up to 7 days), so the lease call does not retry them. Only a `GET` splits its time budget to leave room for a retry after a timeout; a lease attempt gets the whole budget. A `GET` timeout retries at once (the attempt already waited). Before any other retry, wait for `Retry-After` seconds (capped at `2000` ms; `250` ms when the header is missing or not a number) plus `0`–`250` ms of random jitter. Do not retry when less than `1000` ms of the overall deadline would remain after the wait; throw the last error instead. `test/fixtures/cloud-retry-cases.json` lists the cases; the JS and Rust tests both read it.

## Cloud Accounts transport and isolated local materialization

Cloud Accounts uses `PDD_ACCOUNTS_URL || PDD_CLOUD_URL ||
"https://accounts.promptdriven.ai"` (`https:` required except loopback `127.0.0.1`,
`localhost`, `[::1]`; never falls back to `PDD_RUNTIME_URL`),
`Authorization: Bearer <token>` (`PDD_TOKEN`, `PDD_ACCOUNTS_TOKEN`, `GH_TOKEN`,
`GITHUB_TOKEN`, or `gh auth token`), and `X-PDD-Machine-Id`. Unwrap FastAPI
`HTTPException` `detail` envelopes (`{"detail": {"error": ..., "message": ...}}`,
string `detail`, and validation-error arrays) alongside top-level `error`/`message`.
Every credential read or leased (including `codex_gateway_token` and `gateway_bearer_token`)
is registered with `rememberSecrets` from `src/secret-redaction.mjs` and is never printed or
logged. `leaseCloudAccount` accepts optional `allowCooling` (forwarded as `allow_cooling: true`
only when `preferredLabel` is explicitly supplied, never during automatic pool rotation) and sends only the strict `POST /v1/accounts/lease` schema fields (`provider`, `current_account_id`, `preferred_label`, `skip_account_ids`, `machine_label`, `holder_id`, `auto_rotate`, `allow_cooling`, `allow_provider_fallback`).
`resetCloudAccountUsage` calls `POST /v1/accounts/{account_id}/reset` with optional `credit_id`,
`idempotency_key`, and read-only `dry_run` (`maxRetries: 0` so credit consumption is never
retried blindly). Automated Autopilot pool selection still defaults to `reset: "never"` and
`allowCredits: false`.

- Local cache (`${PDD_STATE_DIR || join(XDG_STATE_HOME, "pdd") || ~/.local/state/pdd}/accounts-state.json`,
  mode `0600`, atomic rename) stores only non-secret active lease metadata
  (`enrolled`, `providers`, per-provider `account_id`, `label`, `is_owner`, `state`, `lease_id`,
  `leased_at`, `expires_at`, `last_refresh_at`, `access_token_expires_at`,
  `delivery_mode`, `anthropic_base_url`, `managed_anthropic_base_url`,
  `codex_gateway_url`, `managed_codex_gateway`, `previous_codex_model_provider`,
  `five_hour_used_percent`, `five_hour_reset_at`, `weekly_used_percent`,
  `weekly_reset_at`, plus optional non-secret `plan`, `billing_status`,
  `billing_issue_message`, `reset_credits_available`, and
  `next_reset_credit_expires_at` when populated) — never `refresh_token`, `access_token`, OAuth tokens or `pddg_*` grants.
  `isCloudAccountsActive({env, poolPath, provider})` returns `false` when an explicit
  `poolPath` is supplied, when `provider` is outside `codex`, `claude`, and `agy`, when
  `!saved.enrolled`, or when `provider` is passed and absent from `saved.providers`;
  `selectCloudPoolLogin` only leases providers present in `saved.providers`.
- `localCodexHome(env)` resolves `~/.codex` (or custom `$CODEX_HOME` when distinct from
  `pddManagedCodexHome(env)`). Home-derived paths (`resolveHomeDir(env)`, `localCodexHome(env)`,
  `localClaudePaths(env)`, and `pdd accounts` / `pdd codex` / nested `pdd agy` wrappers) resolve the
  canonical personal home when `HOME` points to a verified PDD-managed
  `<pddStateBase>/agy-runtime/session-<id>/home` (`agy-runtime`, `session-<id>`, and
  `session-<id>/home` are `0700` non-symlink directories owned by the current user with safe
  ancestors, and `session-<id>/session.json` is a `0600` non-symlink user-owned regular file opened
  without following links recording a positive `pid` and an existing non-symlink canonical
  `personal_home` directory outside `agy-runtime`); unverified env vars, forged paths outside
  `agy-runtime`, and arbitrary symlinks at `<real_home>/.codex` continue to fail closed with
  `symlink_refused`. `pddManagedCodexHome(env)` resolves
  `join(dirname(accountsStatePath(env)), "codex-home")` (`0700`), with
  `managedCodexAuthPath(env)` and `managedCodexConfigPath(env)`.
  `materializeLocalCodexAuth` and `restoreLocalCodexGatewayConfig` strictly refuse symlinks on
  `pddManagedCodexHome(env)` and its `auth.json` and `config.toml`, while allowing a dotfile-symlinked
  user `~/.codex/config.toml` when `realpathSync` resolves to a regular file outside
  `pddManagedCodexHome(env)`:
  - `materializeLocalCodexAuth` creates `pddManagedCodexHome(env)` (`0700`), dynamically mirrors
    safe user entries from `~/.codex` (discovering entries via `fs.readdirSync(sourceHome)`, or
    falling back to baseline user entries when `readdirSync` is absent on minimal test doubles)
    except entries excluded by `isIsolatedCodexHomeEntry(name)` (`.`, `..`, `.DS_Store`,
    `auth.json*`, `auth.lock`, `config.toml*`, `.config.toml.merge-lock`, `model-switch-backups`,
    `.codex-global-state.json`, `version.json`, `vendor_imports`, `*.lock`, `*-lock`, `*.bak*`,
    `tmp`, `.tmp`, `.tmp*`, `*.tmp`, `*.tmp[._~-]*` (preserving `.tmpl` templates), `app-server-daemon`,
    `app-server-control`, `ipc`, `log`, `logs_*.sqlite*`, `models_cache.json`, `shell_snapshots`,
    `mcp-oauth-locks`, `.sqlite-maintenance.lock`, `installation_id`, and any `*-wal`, `*-shm` or
    `*-journal`, while allowing thread databases `state_5.sqlite` and `thread_history_1.sqlite`
    alongside `AGENTS.md`, `agents`, `skills`, `plugins`, `hooks.json`, `.hook-trust`, `browser`,
    `chrome-native-hosts-v2.json`, `computer-use`, `node_repl`, `packages`, and future user entries).
    `isSafeCodexSourceEntry(fs, src, targetRoot, options)` accepts regular non-symlink entries (unless
    named `auth.json*` or `config.toml*`) as well as symlinks in `~/.codex` whose `realpathSync`
    resolves to an existing path outside all forbidden roots (`[targetHome, pddManagedCodexHome(env), sourceHome]`,
    also rejecting symlinks resolving to an ancestor containing `sourceHome`) whose basename (and immediate
    link target basename) matches neither `auth.json*` nor `config.toml*`, rejecting dangling, self/parent/managed
    loop, and credential/config symlinks.
    Inside `pddManagedCodexHome(env)`, `syncManagedCodexHomeLinks` replaces pre-existing incomplete
    non-symlink bootstrap cache directories (`plugins`, `browser`, `computer-use`, `node_repl`,
    `cache`, `packages`), any empty auto-created non-symlink directory, or
    non-symlink `chrome-native-hosts-v2.json` with symlinks when `~/.codex/<name>` is valid (never
    deleting non-empty non-symlink `sessions` or `memories` and never modifying `~/.codex`), and
    prunes any symlink in `pddManagedCodexHome(env)` that is denylisted or whose `~/.codex` source
    was removed or became dangling. Keeping top-level `.tmp` isolated (never symlinking `~/.codex/.tmp`
    itself so temp clones and lock files stay isolated), when `~/.codex/.tmp` contains valid shared
    marketplace/plugin cache entries (`bundled-marketplaces`, `marketplaces`, `plugins`, `plugins.sha`),
    `syncManagedCodexHomeLinks` creates a real `0700` `<managedHome>/.tmp` directory and symlinks those
    safe entries (replacing stale non-symlink cache copies and pruning removed/dangling symlinks). It merges user settings (such as `[mcp_servers.pdd]`) from
    `~/.codex/config.toml` (reading via `realpathSync` + `statSync().isFile()` outside
    `pddManagedCodexHome(env)` when dotfile-symlinked) while stripping any legacy PDD
    gateway keys (`[model_providers.pdd_codex_gateway]`, `model_provider = "pdd_codex_gateway"`, and
    PDD-managed `/v1/codex-gateway` `openai_base_url` / `chatgpt_base_url`) from `~/.codex/config.toml`
    without ever reading or writing `~/.codex/auth.json`, and always sets `cli_auth_credentials_store = "file"`
    in `managedCodexConfigPath(env)` (`0600`, round-trip verified with `./vendor/smol-toml/parse.js`).
  - `buildSyntheticGatewayIdToken({planType})` builds a deterministic non-secret unsigned JWT
    (`<base64url({alg:"none",typ:"JWT"})>.<base64url(payload)>.sig`) with `exp: 4102444800`,
    `iat: 1700000000`, and `"https://api.openai.com/auth": {chatgpt_account_id: "acct_pdd_gateway", chatgpt_plan_type: normalizedPlanType || "pro", chatgpt_user_id: "user_pdd_gateway"}`.
  - `stopCodexAppServerDaemon(codexHome, {env, fs, spawnSync, codexBin})` is a bounded fail-open helper that skips
    subprocess execution when `fs !== nativeFs` and `spawnSync` is not a function (keeping virtual-fs
    tests hermetic), and otherwise invokes `codexBin || env.PDD_CODEX_BIN || 'codex'` with `['app-server', 'daemon', 'stop']` and
    `{env: {...env, CODEX_HOME: codexHome}, stdio: "ignore", timeout: 2500}` inside `try/catch`.
  - Export `resolvePddStateBase`, `resolveCodexBackendApiUrl`, `resolveCodexResponsesBaseUrl`, `resolveCodexGatewayEndpoints`, `resolveEffectiveSqliteHome`, `buildCodexHomeMirrorCliArgs`, `needsCodexConfigWritebackNormalization`, `normalizeCodexConfigWriteback`, `stripCodexCliEnvExcludeArgs`, `buildCodexGatewayCliArgs`, `buildGatewayAuthJson`, `ensureUserCodexHomeBaseline`, `syncManagedCodexHomeLinks`, `releaseCloudLease`, and `heartbeatCloudLease`. `src/accounts/codex-config.mjs` is the single builder (`resolveCodexGatewayEndpoints`) for Codex gateway URL normalization, native `/backend-api` vs fallback routing, and WebSocket configuration across `pdd-codex`, `materializeLocalCodexAuth`, and `createCodexStepOverlay`. Pass optional `auto_rotate` on `leaseCloudAccount` and persist `codex_backend_api_url` and `auto_rotate` in `accounts-state.json`. `localCodexHome(env)` treats `CODEX_HOME` paths at or inside `pddManagedCodexHome(env)`, `~/.local/state/pdd/codex-runtime`, or `env.PDD_CODEX_RUNTIME_ROOT` as managed runtime homes and falls back to `~/.codex`. `syncManagedCodexHomeLinks` accepts an optional `preserveLinks` set so shared runtime directories can preserve `<runtime>/config.toml` across concurrent launches without unlinking it, replaces existing symlinks atomically via temp-symlink + `renameSync` to prevent transient `ENOENT` windows, and `ensureUserCodexHomeBaseline` creates missing `~/.codex/config.toml` atomically (`wx`) plus baseline folders including `.tmp/{bundled-marketplaces,marketplaces,plugins}`. `resolveEffectiveSqliteHome` returns `userCodexHome` only when neither `CODEX_SQLITE_HOME` nor `sqlite_home` in user `config.toml` is already set. `buildCodexHomeMirrorCliArgs({userCodexHome, runtimeCodexHome, userConfigText, env, fs})` emits forward-compatible `-c allow_symlinked_codex_home=true` (unless explicitly `false`; User-layer `allow_symlinked_codex_home = true` is also set in materialized managed/overlay `config.toml`) plus non-persisted `-c` overrides mapping local `[marketplaces.<name>].source` (including `~/` paths) and `[hooks.state."<userCodexHome>/..."]` trust entries (including `.tmp/{bundled-marketplaces,marketplaces,plugins}` hooks and full TOML values via `formatTomlValue`) onto canonicalized `runtimeCodexHome` paths (using unquoted bare keys for bare marketplace names and inline table merge for non-bare marketplaces and `hooks.state`). `normalizeCodexConfigWriteback` resolves dotfile-symlinked `~/.codex/config.toml` targets before atomic rename and rewrites any newly persisted `<runtimeDir>` prefixes in `hooks.state` or `marketplaces.*.source` back to `userCodexHome` only when `config.toml` actually changed. `buildCodexGatewayCliArgs` accepts `runtimeCodexHome`, `userConfigText`, `codexArgs`, `cwd`, `env`, and `nativeBackendApi`, sets `model_provider="openai"` when user or active-profile config specifies a non-`"openai"` provider and `--oss`/`--local-provider` is absent, sets `sqlite_home` via `resolveEffectiveSqliteHome`, appends `buildCodexHomeMirrorCliArgs(...)`, and for `shell_environment_policy`: checks legacy `exclude`/`include_only` across user config, active profile, ancestor project `.codex/config.toml` files up to `.git` (honoring `-C`/`--cd`), and CLI `-c` flags (merging user and CLI exclusions with the shared `REQUIRED_CODEX_SUBSHELL_EXCLUDES` list — `PDD_*`, `PDD_TOKEN`, `PDD_ACCOUNTS_TOKEN`, `PDD_CODEX_GATEWAY_GRANT`, `OPENAI_API_KEY`, `CODEX_API_KEY`, `CODEX_ACCESS_TOKEN`, `CODEX_CONNECTORS_TOKEN`, `CODEX_HOME` — while `stripCodexCliEnvExcludeArgs` prevents user `-c shell_environment_policy.exclude` from overwriting them); otherwise emits a single TOML inline table `-c shell_environment_policy.filters={ "PDD_*" = "exclude", ..., CODEX_HOME = "exclude" }` so Codex parses wildcard keys properly, merges cleanly with user `[shell_environment_policy.filters]`, and keeps `$CODEX_HOME` unset in subshells like stock `codex`. When `nativeBackendApi` is `false`, `buildCodexGatewayCliArgs` emits `features.responses_websockets=false` and `supports_websockets=false` for older gateways.
  - When `authOrLease` has delivery mode `"gateway_grant"`, `materializeLocalCodexAuth` validates
    `codex_gateway_url` (`https:` or loopback `http:`) and `codex_gateway_token` (or `gateway_bearer_token`,
    requiring the `"pddg_"` prefix and throwing `code: "invalid_lease"` otherwise), normalizes `<gateway_url>`
    by stripping any trailing `/lse_[^/]+` segment when `<pddg_grant>` starts with `"pddg_lse_"`, writes `0600`
    `managedCodexAuthPath(env)` in native `chatgpt` shape (`{"auth_mode": "chatgpt", "OPENAI_API_KEY": null, "tokens": {"id_token": buildSyntheticGatewayIdToken({planType}), "access_token": "<pddg_grant>", "refresh_token": "", "account_id": "acct_pdd_gateway"}, "last_refresh": "<iso>"}`),
    and writes `0600` `managedCodexConfigPath(env)` with `cli_auth_credentials_store = "file"`, no top-level
    `model_provider` (recording any prior non-gateway user/managed `model_provider` in
    `previousCodexModelProvider`), remapped local `[marketplaces.*].source` and `[hooks.state]` paths pointing at `managedHome` (for both gateway and direct-stripped materialized configs), and `[model_providers.pdd_codex_gateway]` compatibility alias. When `authOrLease.codex_backend_api_url` is present, route `chatgpt_base_url` to `<backend_api_url>`, `openai_base_url` and `model_providers.pdd_codex_gateway.base_url` to `<backend_api_url>/codex`, set `sqlite_home = userHome`, `features.daemon_auto_start = false`, and `features.apps = false`, and keep native WebSockets enabled (omitting `responses_websockets = false` and `supports_websockets = false`). When `codex_backend_api_url` is absent, route `openai_base_url` and `chatgpt_base_url` to `<gateway_url>` and keep `responses_websockets = false` and `supports_websockets = false`. In `createCodexStepOverlay`, follow the same `codex_backend_api_url` capability switch and marketplace/hook-state remapping onto `overlayDir`, and enforce every key in `REQUIRED_CODEX_SUBSHELL_EXCLUDES` as `"exclude"` in `shell_environment_policy.filters` without creating an `empty-subshell` directory or setting `shell_environment_policy.set.CODEX_HOME`.
  - For legacy `direct_stripped` bundles, `materializeLocalCodexAuth` writes `0600`
    `managedCodexAuthPath(env)` with `tokens.refresh_token: ""` and `0600`
    `managedCodexConfigPath(env)` with `cli_auth_credentials_store = "file"` and user settings
    without PDD gateway `openai_base_url`, `chatgpt_base_url`, or `pdd_codex_gateway` (preserving
    any non-PDD user `openai_base_url` / `chatgpt_base_url`). `restoreLocalCodexGatewayConfig` strips
    PDD-managed `openai_base_url` and `chatgpt_base_url` (matching `/\/v1\/(?:accounts\/)?codex-gateway(?:\/|$)/i`),
    `[model_providers.pdd_codex_gateway]`, and `model_provider = "pdd_codex_gateway"` from
    `managedCodexConfigPath(env)` and legacy `~/.codex/config.toml` while preserving non-PDD URLs
    and restoring `previousModelProvider`, removes `managedCodexAuthPath(env)` when
    `removeAuthFile: true` without ever touching `~/.codex/auth.json`, and calls
    `stopCodexAppServerDaemon` on `pddManagedCodexHome(env)` whenever `restoredConfig || removedAuth`.
- **Isolated PDD-managed Claude settings (`pddManagedClaudeHome`, `materializeLocalClaudeAuth`, `restoreLocalClaudeGatewayConfig`):**
  `pddManagedClaudeHome(env)` resolves to `${PDD_STATE_DIR || join(XDG_STATE_HOME, "pdd") || ~/.local/state/pdd}/claude-home` (mode `0700`), and `managedClaudeSettingsPath(env)` resolves to `<pddManagedClaudeHome>/settings.json` (`0600`). `buildClaudeGatewaySettingsOverlay` validates `anthropic_base_url` (`https://` or loopback `http://`, no embedded credentials; `code: "invalid_lease"`) when `delivery_mode === "gateway_grant"`, and in `direct_oauth` mode deletes `ANTHROPIC_BASE_URL` from `userSettings` and forces `ANTHROPIC_BASE_URL = "https://api.anthropic.com"` whenever `~/.claude/settings.json` has any non-empty `env.ANTHROPIC_BASE_URL` so leased OAuth tokens are never sent to third-party proxies. `materializeLocalClaudeAuth` writes the PDD Cloud Claude `env` overlay exclusively inside `managedClaudeSettingsPath(env)` (setting `CLAUDE_CODE_OAUTH_TOKEN`, `ANTHROPIC_BASE_URL`, and clearing `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, `CLAUDE_CODE_USE_BEDROCK`, `CLAUDE_CODE_USE_VERTEX`, `CLAUDE_CODE_USE_FOUNDRY`, and `apiKeyHelper: ""`) and **never writes to `~/.claude/settings.json` or `~/.claude.json`**. `restoreLocalClaudeGatewayConfig({env, managedTokenHashes, removeManagedFile = true}, ports)` removes `managedClaudeSettingsPath(env)` when `removeManagedFile` is true (including dangling symlinks), and also cleans any legacy PDD-written entries from `~/.claude/settings.json` (`0600`, failing soft on `EACCES`/`EROFS`/`EPERM` read-only stores; when `~/.claude/settings.json` is a symlink, validating via `realpathSync` + `statSync().isFile()` that its resolved target is a regular file outside `pddManagedClaudeHome(env)` before reading or rewriting): `pddg_*` `env.CLAUDE_CODE_OAUTH_TOKEN`, managed `/v1/(?:accounts/)?claude-gateway` `env.ANTHROPIC_BASE_URL`, and any `sk-ant-oat*` `env.CLAUDE_CODE_OAUTH_TOKEN` whose `scryptSync` fingerprint (`claudeTokenFingerprint`) matches `managedTokenHashes` or `accounts-state.json` `managed_claude_token_hashes` (pruning an empty `"env": {}` object when all keys were removed, while preserving all other user settings and genuinely user-managed tokens).

## Disposable step isolation, `reauth_required` rotation and Stick-Until-100%

- **Codex step overlay (`createCodexStepOverlay` & `prepareCloudStepExecution`):** Allocates a
  disposable `0700` directory atomically via `mkdtempSync(join(rootDir, 'pdd-cx-'))` where
  `rootDir` defaults to `env.PDD_CODEX_RUNTIME_ROOT || join(resolvePddStateBase(env), 'codex-runtime')`
  (created `0700`, never `/tmp`, so Linux `noexec` `/tmp` mounts cannot break Codex helper binaries),
  registers in-process overlays in an `exit`/`SIGINT`/`SIGTERM` cleanup `Set`, and removes
  `<overlay>` on step exit (`0` tokens in `ps`, never clobbering concurrent terminal sessions):
  - Mirrors existing safe non-isolated entries from `~/.codex` into `<overlay>` using the same
    dynamic `syncManagedCodexHomeLinks` denylist mirror (`AGENTS.md`, `agents`, `skills`,
    `memories`, `sessions`, `rules`, `plugins`, `hooks.json`, `.hook-trust`, `browser`,
    `chrome-native-hosts-v2.json`, `computer-use`, `node_repl`, `packages`, `<profile>.config.toml`,
    and future non-isolated entries, never `auth.json*`, `config.toml*`, or symlinks into
    `<overlay>`, `pddManagedCodexHome(env)`, or `sourceCodexHome`). For owner `direct_stripped` passes, also
    symlinks `~/.codex/config.toml` when it exists as a regular file or valid external dotfiles
    symlink outside `[<overlay>, pddManagedCodexHome(env)]`, writes leased stripped `auth.json` (`0600`, `refresh_token: ""`),
    and sets `CODEX_HOME=<overlay>`.
  - For `gateway_grant` leases, validates the `"pddg_"` grant prefix (`code: "invalid_lease"`),
    normalizes `base_url` by stripping any trailing `/lse_[^/]+` segment when the grant starts with
    `"pddg_lse_"`, parses `~/.codex/config.toml` (regular file or valid external dotfiles symlink
    resolved via `realpathSync` + `statSync().isFile()`, stripped of legacy PDD gateway keys) to
    preserve user settings such as `[mcp_servers.pdd]`, merges `[features]` with
    `shell_snapshot = false` and `responses_websockets = false`, normalizes `[shell_environment_policy]`
    by migrating string entries from legacy `exclude` (`"exclude"`) and `include_only` (`"include"`)
    arrays into `filters` when absent, deleting `exclude` and `include_only`, removing any
    case-insensitive entry matching `REQUIRED_CODEX_SUBSHELL_EXCLUDES` from `filters` and `set`, and setting
    every key in `REQUIRED_CODEX_SUBSHELL_EXCLUDES` (`PDD_*`, `PDD_TOKEN`, `PDD_ACCOUNTS_TOKEN`,
    `PDD_CODEX_GATEWAY_GRANT`, `OPENAI_API_KEY`, `CODEX_API_KEY`, `CODEX_ACCESS_TOKEN`,
    `CODEX_CONNECTORS_TOKEN`, `CODEX_HOME`) to `"exclude"` in `filters` (never creating an
    `empty-subshell` directory or setting `set.CODEX_HOME`). `prepareCloudStepExecution` forwards
    `plan_type: leaseReply?.lease?.plan_type ?? leaseReply?.account?.plan_type ?? leaseReply?.account?.plan`
    into `createCodexStepOverlay`. When the grant starts with `"pddg_lse_"`, writes
    `0600` `<overlay>/auth.json` in native `chatgpt` shape (`buildSyntheticGatewayIdToken`,
    `tokens.access_token = <grant>`, `tokens.refresh_token = ""`) and `0600` `<overlay>/config.toml`
    on native `"openai"` (`cli_auth_credentials_store = "file"`, `openai_base_url`, `chatgpt_base_url`,
    no top-level `model_provider`, and `[model_providers.pdd_codex_gateway]` compatibility alias);
    for legacy non-`"pddg_lse_"` grants, keeps `<overlay>/auth.json` absent (`authPath: null`) and
    sets `model_provider = "pdd_codex_gateway"` with
    `env_http_headers = {"x-pdd-gateway-grant": "PDD_CODEX_GATEWAY_GRANT"}`. For `provider === "codex"`,
    `prepareCloudStepExecution` sets `CODEX_HOME=<overlay>`, unconditionally deletes ambient
    `OPENAI_API_KEY`, `CODEX_API_KEY`, `CODEX_ACCESS_TOKEN`, `CODEX_CONNECTORS_TOKEN`,
    `OPENAI_BASE_URL`, and `PDD_CODEX_GATEWAY_GRANT`, and injects `PDD_CODEX_GATEWAY_GRANT=<grant>` into `step.env`
    only for legacy non-`"pddg_lse_"` grants.
- **Claude step isolation (`buildClaudeStepEnv`, `createClaudeStepSettingsOverlay`, `prepareCloudStepExecution`, & `loginEnvironment`):** `loginEnvironment`
  strips ambient `CLAUDE_CODE_OAUTH_TOKEN`, `PDD_CODEX_GATEWAY_GRANT` and managed
  `/v1/(?:accounts/)?claude-gateway` `ANTHROPIC_BASE_URL` before applying profile settings so
  other profiles never inherit ambient grants; `buildClaudeStepEnv` deletes ambient
  `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, `CLAUDE_CODE_USE_BEDROCK`, `CLAUDE_CODE_USE_VERTEX`, and `CLAUDE_CODE_USE_FOUNDRY` whenever a Cloud Claude lease is active, injects leased
  `CLAUDE_CODE_OAUTH_TOKEN`, validates and sets `ANTHROPIC_BASE_URL` when `delivery_mode === "gateway_grant"`,
  and in `direct_oauth` mode deletes ambient `ANTHROPIC_BASE_URL` and sets `ANTHROPIC_BASE_URL = "https://api.anthropic.com"` if
  `~/.claude/settings.json` has any non-empty `env.ANTHROPIC_BASE_URL`. Because Claude Code's
  `~/.claude/settings.json` `env` block overrides process environment variables, `prepareCloudStepExecution`
  for `provider === "claude"` also allocates a disposable `0700` overlay directory via
  `createClaudeStepSettingsOverlay(lease, { env, tmpRoot, userSettings }, ports)` writing a `0600`
  `settings.json` overlay (from `buildClaudeGatewaySettingsOverlay`) and returns
  `extraArgs: ["--settings", overlay.settingsPath]`, `settingsPath: overlay.settingsPath`,
  `cleanupDirs: [overlay.overlayDir]`, and `cleanup: overlay.cleanup` so stale tokens in `~/.claude/settings.json`
  never hijack PDD or Autopilot steps.
- **Stick-Until-100% and `reauth_required` skip (`selectCloudPoolLogin`, `leaseCloudAccount`, `exhaustCloudPoolLogin`, `reportCloudAccountUsage`):**
  Cloud accounts never stop at `97%`. They stay on `current_account_id` (`0` switches)
  until `five_hour_used_percent >= 100` or `weekly_used_percent >= 100` (or a quota
  exhaustion error), skip local `readCodexUsageWindows` / `readCodexLimits` probes when
  `lease.delivery_mode === "gateway_grant"`, normalize reported usage percents to integers `0..100`
  (`v >= 100 ? 100 : Math.max(0, Math.floor(v))`), POST `/v1/accounts/{account_id}/usage-report`
  with `limit_reached: true`, and lease the next ready account (`soonest weekly_reset_at`)
  with `0` issue strikes. Accounts or account-attributed lease/refresh failures matching `reauth_required`
  (`token_revoked`, `invalid_grant`, `refresh_token_reused`, `oauth_not_allowed_for_organization`, `oauth_org_not_allowed`, `disabled Claude subscription access for Claude Code`, `state === "reauth_required"`, or account-attributed `401`, while unattributed Cloud bearer `401` errors and borrower gateway-grant revocations matching `isGatewayGrantRevokedFailure` such as `gateway_grant_revoked`, `share_revoked`, `Gateway grant was revoked`/`expired`, or `Shared account is not active`/`authorization epoch changed` — guarded against test-assertion diagnostics and never overriding explicit upstream `isExplicitReauthCodeFailure` or quota exhaustion — never taint provider accounts)
  are classified as `"reauth_required"` (and `isAuthFailureMessage` also matches `oauth_not_allowed_for_organization`, `oauth_org_not_allowed`, `disabled Claude subscription access for Claude Code`, and `isGatewayGrantRevokedFailure` so revoked borrower shares rotate cleanly with zero issue strikes, while `exhaustCloudPoolLogin` prioritizes quota exhaustion and explicit upstream reauth codes before rotating past revoked borrower grants or borrowed-account generic `401` failures without calling `markLocalAccountReauthRequired` or reporting fake quota exhaustion), persisted in `accounts-state.json` `reauth` across state reconciliations until a newer `last_refresh_at` succeeds or the account is re-enrolled/removed, added to `skip_account_ids`,
  and skipped automatically during pool rotation without masking `reauth_required` as `ready`. `active[provider]` also tracks `materialized_local` so step-only overlay leases never masquerade as locally materialized `codex-home` / `claude-home` credentials, and `cloudAccountsRequest` / `leaseCloudAccount` share a single wall-clock `deadlineMs` across token resolution, cold-start transport retry, and reauth skips.
- **Burst `429` vs quota exhaustion (`classifyRateLimitFailure`):** A transient
  burst rate limit (`429 Too Many Requests`, `rate_limit_exceeded`, RPM/TPM) with no
  hard quota-exhaustion marker while known `5h < 100%` and `7d < 100%` returns
  `"burst_rate_limit"` so callers retry briefly on the same account to keep the
  prompt cache warm before rotating. Hard window/quota exhaustion returns
  `"quota_exhausted"`.
- **`all_cooling`:** When `/v1/accounts/lease` returns `{state: "all_cooling", wake_at}`,
  `selectCloudPoolLogin` returns `{state: "exhausted", cloud: true, resetAt, wakeAt: wake_at}`
  so Autopilot reports `Waiting on AI quota until <wake_at>` and auto-wakes at `wake_at`.
- **Credit and reset-flagged account guard (`isCreditOrResetAccount`):** Both
  `selectCloudPoolLogin` and `selectPoolLogin` default `allowCredits = false` for
  automated Autopilot steps and skip any account or `pool.json` login entry explicitly
  flagged `credits: true`, `allowReset: true` or `allow_reset: true` (recording reason
  `"credit_or_reset_guarded"` in `unavailable`), unless a human CLI command explicitly
  passes `allowCredits: true`.

## Internal local-folder pool fallback

For internal test fixtures and explicit local `pool.json` configurations, preserve
`resolvePoolPath`, `loadLoginPool` (`reset` local policy defaulting to `"never"` and
accepting `"never"`, `"manual"`, or `"allow"` while rejecting `"auto"` and unknown values;
`weeklyStopPercent` default `97`; optional boolean `credits`, `allowReset` / `allow_reset`),
`loginEnvironment`, `isAuthFailureMessage` (matching `401`, `OAuth access token is invalid`,
`Failed to authenticate`, `Failed to refresh token`, `authentication_error`, `invalid_api_key`,
and signed-out prompts while ignoring test assertion diagnostics), `readPoolCooldowns`,
`markLoginExhausted`, `clearPoolCooldowns` and `selectPoolLogin` (whose default Claude probe
rejects on-disk `.credentials.json` files with an expired `expiresAt` and no `refreshToken`
as `reason: "expired"` even if `claude auth status --json` reports `loggedIn: true`).

## Dependencies

- [Read Codex account limits](codex-limits.prompt.md) supplies the read-only
  primary/weekly rate-limit and usage-window checks.
- [Secret redaction](secret-redaction.prompt.md) supplies `rememberSecrets` and
  `knownSecretValues`.

- Cloud provider metadata, filters and lease responses recognize `agy`. Redact its gateway grant like a Codex or Claude grant. The native `pdd-agy` launcher owns client-side agy session routing. Legacy in-process Cloud step materialization continues to handle only providers with step overlays.
