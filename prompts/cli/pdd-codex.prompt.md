# PDD Codex launcher

Provides a dedicated `pdd-codex` command that launches the user's installed `codex` binary through the PDD Cloud `/v1/codex-gateway/backend-api` gateway without touching stock `codex` or `~/.codex/auth.json`. Manages PID ref-counted shared and pinned runtime homes, gateway CLI routing, subshell isolation, startup seat notices, and lease heartbeats.

## Dependencies

- [Codex active seat visibility](codex-seat-visibility.prompt.md) supplies interactive startup notice classification and single-line seat notice formatting.
- [Cloud accounts and login pool](login-pool.prompt.md) supplies Cloud Accounts transport, gateway CLI arguments, and Codex home symlink helpers.
- [Secret redaction](secret-redaction.prompt.md) supplies secret registration and redaction.

## Domain decisions

### CLI entry, argument parsing, and route dispatch

```mermaid
flowchart TD
    A["Parse leading PDD flags and Codex args"] --> B{"Route type?"}
    B -->|Version, help, completion, or bare mcp| R1["Pass straight to stock codex"]
    B -->|Login| R2["Print enrollment and stock login instructions"]
    B -->|Logout| R3["Clear shared auth and lease, stop daemon, revoke"]
    B -->|Offline-safe local subcommand| R4["Run in temp mirrored dir and normalize writeback"]
    B -->|Cloud Codex session| S1["Acquire shared or pinned runtime session"]
    S1 -->|Transient failure in auto fail-open| R1
    S1 -->|Lease ready| S2["Emit startup seat notice if eligible"]
    S2 --> S3["Spawn codex with gateway flags and heartbeat"]
    S3 --> S4["Normalize config writeback and release on exit"]
```

- **Executable entry (`bin/pdd-codex.mjs`):** Verify `process.versions.node` major version is at least `22` before dynamically importing `../src/pdd-codex.mjs` with `.then(...)` and setting `process.exitCode` (zero static imports before check, zero top-level `await`, zero hard `process.exit`).
- Forward `stdin`, `stdout`, `stderr`, `cwd`, and `env`; return exit code `127` when spawning `codex` fails with `ENOENT`.
- **Leading flags (`parsePddCodexArgs`):** Parse optional leading `--account <label>` / `--account=<label>` (reject empty, whitespace-only, or dash-prefixed labels on both forms with exit `2`) and `--pdd-help` before `--` and before the first non-option argument.
- Consume `--` only when separating leading PDD flags from non-dash args or known Codex/wrapper options; preserve `--` when at index `0` or followed by an unknown dash token (e.g. `pdd-codex -- -prompt`, `pdd-codex --account a -- -prompt`), forwarding remaining args verbatim to `codex`.
- **Subcommand inspection:** Scan `codexArgs` past leading global Codex flags (`-c`/`--config`, `-m`/`--model`, `-p`/`--profile`, `-C`/`--cd`, `--no-daemon`, etc.) to resolve the real subcommand and detect `--help`/`-h`/`--version`/`-V` before `--`.

| Route / subcommand | Behavior |
|---|---|
| `--version`, `-V`, `--help`, `-h` (top-level or any subcommand, incl. `logout --help`, `login --help`), `help`, `completion`, bare `mcp` (or `mcp help`) | Pass straight to `codex` without Cloud lease or mutating shared leases |
| `logout` (without `--help`/`-h`, even after leading global flags) | Delete `<runtime>/auth.json` and `<runtime>/lease.json` in shared runtime dir, stop runtime app-server daemon, and revoke via `releaseCloudLease` without touching `~/.codex/auth.json` |
| `login` (without `--help`/`-h`, even after leading global flags) | Print instructions to enroll with `pdd accounts add --provider codex` (or use stock `codex login` for personal accounts) without touching `~/.codex/auth.json` |
| Offline-safe local subcommands (`mcp add`, `mcp remove`, `mcp list`, `mcp get` incl. flags before subcommand, `features`, `apply`/`a`, `archive`, `unarchive`, `delete`, `migrate-rollouts`, `migrate-nfs-db`) | Run in a temp dir whose `config.toml` symlinks to `~/.codex/config.toml` (with `syncManagedCodexHomeLinks`, `resolveEffectiveSqliteHome`, `buildCodexHomeMirrorCliArgs`, and lock-serialized post-exit `normalizeCodexConfigWriteback`) so edits write straight to `~/.codex/config.toml` and `mcp list`/`get` includes plugin servers (`cua_repl`, `codex_app`) without Cloud lease or distorting feature flags |

### Shared and pinned runtime folders, locking, and read-only status

- **Shared runtime dir:** One `0700` dir per user under `join(resolvePddStateBase(env), 'codex-runtime')` (`~/.local/state/pdd/codex-runtime/pdd-codex-<uid>`, never `/tmp` so Linux stock Codex creates helper binaries cleanly; overridable via `PDD_CODEX_RUNTIME_ROOT`).
- **Path safety:** Validate ancestor dirs (refusing symlinks owned by other non-root users), check `lstatSync` before and after `mkdirSync` to refuse symlinks or foreign-owned dirs, and refuse `userCodexHome` at or inside the runtime dir (lexically and via `realpathSync`).
- **Locking:** Serialize acquisition, release, and lease updates via an atomic `mkdir` `lockDir` (`owner.json` storing PID, unique lock token, acquisition time); fast dead-owner recovery after grace; atomic stale-lock rename-and-remove after 30 s; jittered backoff; ownership-verified unlock before removing `lockDir`.
- **Baseline and mirroring:** Prepare `~/.codex` baseline only after lease acquisition or reusable-lease verification succeeds (leaving `~/.codex` untouched on fail-open).
- Auto-create `~/.codex/`, empty `~/.codex/config.toml`, baseline folders (`sessions`, `archived_sessions`, `plugins`, `skills`, `rules`, `memories`), and `.tmp/{bundled-marketplaces,marketplaces,plugins}` via `ensureUserCodexHomeBaseline`.
- Mirror user entries with `syncManagedCodexHomeLinks` while preserving `config.toml`, and atomically symlink `<runtime>/config.toml` directly to `~/.codex/config.toml` without an unlink window.
- **PID ref-counting and seat sharing:** Track live sessions in `pids/<pid>`, sweeping dead PIDs via `process.kill(pid, 0)` (treating `EPERM` as non-owned/dead). Forward `accounts-state.json` active `"ready"` Codex `account_id` as `currentAccountId` so `pdd accounts use`/`next` persists.
- Reuse a valid `auto_rotate: true` `lease.json` + `auth.json` (> 5 minutes left) across concurrent sessions (or unreferenced matching active seat) so 60–100 concurrent `pdd-codex` sessions share 1 runtime folder and 1 Cloud lease.
- **Seat metadata:** Persist non-secret `is_owner`, `owner_login` in `lease.json` alongside `lease_id`, `account_id`, `label`, and `auto_rotate` (inheriting `is_owner` from matching `accounts-state.json` `active.codex` when omitted; returning `isOwner`, `ownerLogin`, `autoRotate` on fresh and reused sessions).
- **Cleanup:** Register synchronous `process.on('exit')` plus `SIGINT`/`SIGTERM`/`SIGHUP` handlers so `pids/<pid>` (and `pinDir` in pinned mode) are removed on abrupt exits.
- When the last live `pdd-codex` process exits, unlink `<runtime>/auth.json` and `<runtime>/lease.json`, stop any runtime app-server daemon, and call `POST /v1/accounts/leases/{lease_id}/release`.
- **Pinned `--account <label>` (`acquirePinnedRuntimeSession`):** Allocate an isolated `0700` temp dir (`pdd-codex-pin-*`) under `resolveRuntimeRoot` with `auto_rotate: false`, recording launcher `pid`, `is_owner`, and `owner_login` in `<pinDir>/lease.json`.
- Pinned runs never disturb concurrent shared sessions, stay visible to `pdd accounts status` while alive, and delete the temp dir plus revoke the pinned lease on exit.
- **Read-only status (`readLiveCodexRuntimeLeases`):** Inspect live shared (`pdd-codex-<uid>`) and pinned (`pdd-codex-pin-*`) leases with zero dir creation, locking, PID mutation, symlink following, foreign-owned dir reads, or `auth.json` opens.
- Skip missing, symlinked, foreign-owned, or unreadable runtime roots, session dirs, and `lease.json` entries fail-closed (returning `[]` rather than throwing).

### Interactive startup notice and auto-wrapper fail-open

- **Startup seat notice:** Right after acquiring or reusing a Cloud lease (never on pass-through, offline subcommands, or auto fail-open), call `resolveCodexSeatNotice` with `codexArgs`, `isInteractiveTty` (`true` when both `stdin.isTTY` and `stdout.isTTY` are truthy), and `seat`.
- When `shouldPrint` is `true`, write `<redactSecrets(notice)>\n` to `stderr` before spawning `codex` so interactive users see the active seat, access type, and auto-rotate state while non-interactive or machine-output launches (`exec`, `exec --json`, `app-server`, `--json`, non-TTY pipes) stay silent.
- **Auto-wrapper fail-open (`PDD_CODEX_AUTO_FAIL_OPEN=1`):** Strip all `PDD_*` env vars (`PDD_TOKEN`, `PDD_ACCOUNTS_TOKEN`, `PDD_CODEX_AUTO_FAIL_OPEN`, etc.) on every pass-through and fail-open spawn. When `PDD_CODEX_AUTO_FAIL_OPEN=1` and `--account` is omitted, forward `logout` and `login` (without `status`) to stock `codex`.
- Throw `code: "reauth_required"` whenever a Cloud lease reply reports `state: "reauth_required"` or a reauth-required account.

| Category | Error codes / conditions | Behavior when `PDD_CODEX_AUTO_FAIL_OPEN=1` and `--account` omitted |
|---|---|---|
| Transient / unavailable lease | `timeout`, `network_error`, `missing_auth_token`, `no_ready_account`, `no_account_available`, `all_cooling`, `not_enrolled`, `offline`, `service_unavailable`, `rate_limited`, `lease_unavailable`, fetch codes `ECONNREFUSED`, `ENOTFOUND`, `ETIMEDOUT`, `EAI_AGAIN`, `ECONNRESET`, `UND_ERR_CONNECT_TIMEOUT`, HTTP `401`, `403`, `5xx` | Fall back cleanly to stock `codex` without touching `~/.codex` |
| Security, validation, reauth, or uncoded errors | `unsafe_runtime_dir`, `symlink_refused`, `invalid_settings`, `invalid_lease`, `invalid_codex_config`, `reauth_required`, `unsafe_path`, `invalid_args`, `unsupported_delivery_mode`, `lock_timeout`, `toml_parser_unregistered`, or uncoded non-network `Error`s | Fail closed; never fall back to stock `codex` |

### Gateway routing, subshell isolation, writeback, and heartbeat

- **Child env & connectors:** Strip `PDD_*`, `OPENAI_API_KEY`, `CODEX_API_KEY`, `CODEX_ACCESS_TOKEN`, `OPENAI_BASE_URL`, `PDD_CODEX_GATEWAY_GRANT`, and `CODEX_CONNECTORS_TOKEN`, and set `CODEX_HOME=<runtimeDir>`.
- Resolve endpoints via `resolveCodexGatewayEndpoints` and pass the revocable `pddg_*` grant via `CODEX_CONNECTORS_TOKEN` so Codex's `codex_apps` MCP client authenticates to `<backendApiUrl>/ps/mcp` without `401`.
- **Core `-c` flags (`buildCodexGatewayCliArgs`):** Pass `cli_auth_credentials_store="file"`, `chatgpt_base_url`, `openai_base_url`, `features.daemon_auto_start=false`, `features.shell_snapshot=false`, and `allow_symlinked_codex_home=true`.
- Also set `model_provider="openai"` (when user or active-profile config sets another provider and `--oss` is absent) and `sqlite_home` via `resolveEffectiveSqliteHome` without clobbering explicit user `sqlite_home` or `CODEX_SQLITE_HOME`.
- **Subshell env policy:** Merge cross-layer `shell_environment_policy` inline-table `filters` or legacy `exclude` across user config, profiles, ancestor repo `.codex/config.toml` (honoring `-C`/`--cd`), and CLI `-c` overrides.
- Strip raw CLI `shell_environment_policy.exclude` via `stripCodexCliEnvExcludeArgs` after merging so user flags cannot drop `REQUIRED_CODEX_SUBSHELL_EXCLUDES` (`PDD_*`, `CODEX_HOME`), keeping `$CODEX_HOME` unset like stock `codex` so built-in skills work normally.
- **Mirroring & rolling-deploy switch:** Pass `runtimeCodexHome`-mapped `marketplaces.<name>.source` and `hooks.state` entries via `buildCodexHomeMirrorCliArgs`; toggle `nativeBackendApi` from `codex_backend_api_url`; include `model_providers.pdd_pool` and `model_providers.pdd_codex_gateway`.
- **Post-exit writeback:** Run lock-serialized `normalizeCodexConfigWriteback` after `codex` exits (locking only when a runtime prefix appears in `config.toml`, resolving dotfile symlinks before atomic rename) so persisted runtime paths in `hooks.state` or `marketplaces.*.source` normalize back to `~/.codex`.
- Leave unchanged configs untouched and never leak gateway URLs into `~/.codex/config.toml`.
- **Background heartbeat:** Call `heartbeatCloudLease` (`POST /v1/accounts/leases/{lease_id}/heartbeat`) on a jittered `.unref()`'d timer, reading `lease.json` each tick and deduplicating via `last_heartbeat_at`.
- Persist refreshed expiries plus any rotated seat metadata (`account_id`, `label`, `is_owner`, `owner_login`) under the runtime lock while checking `stopped`.
- On HTTP `401`, `403`, or `404`, invalidate `lease.json`, `auth.json`, and the runtime app-server daemon under the lock only while not `stopped` and `lease.json`'s `lease_id` still matches `leaseId` before stopping cleanly.

## Operations

Owned modules: `bin/pdd-codex.mjs`, `src/pdd-codex.mjs`, `src/accounts/runtime-session.mjs`.

| Operation | Input | Output | Calls | Error codes |
|---|---|---|---|---|
| `bin/pdd-codex.mjs` | Process argv, stdio, `cwd`, `env` | Sets `process.exitCode` (`127` on `ENOENT`) | `runPddCodexCli` | `ENOENT` |
| `runPddCodexCli` | `{argv, cwd, env, stdin, stdout, stderr}`, `ports` (async) | Exit code (`0`, `2`, `127`, or child exit) | `resolveCodexSeatNotice`, `resolveCodexGatewayEndpoints`, `buildCodexGatewayCliArgs`, `stripCodexCliEnvExcludeArgs`, `buildCodexHomeMirrorCliArgs`, `resolveEffectiveSqliteHome`, `normalizeCodexConfigWriteback`, `releaseCloudLease`, `heartbeatCloudLease`, `stopCodexAppServerDaemon`, `redactSecrets` | See fail-closed table |
| `parsePddCodexArgs` | `argv` (`string[]`) | Parsed PDD flags, `codexArgs`, route info | None | `invalid_args` |
| `acquireSharedRuntimeSession` | Session options, `ports` (async) | Shared session handle (`isOwner`, `ownerLogin`, `autoRotate`) | `resolvePddStateBase`, `leaseCloudAccount`, `ensureUserCodexHomeBaseline`, `syncManagedCodexHomeLinks`, `buildGatewayAuthJson`, `rememberSecrets` | See fail-closed table |
| `releaseSharedRuntimeSession` | Session handle, `ports` (async) | Cleanup & conditional lease release | `stopCodexAppServerDaemon`, `releaseCloudLease` | None |
| `acquirePinnedRuntimeSession` | Pinned options, `ports` (async) | Pinned session handle (`pdd-codex-pin-*`) | `resolvePddStateBase`, `leaseCloudAccount`, `ensureUserCodexHomeBaseline`, `syncManagedCodexHomeLinks`, `buildGatewayAuthJson`, `rememberSecrets` | See fail-closed table |
| `readLiveCodexRuntimeLeases` | `{env}`, `ports` | Read-only live shared & pinned lease array | `resolvePddStateBase` | None |
