# PDD Claude launcher

Provides a dedicated `pdd-claude` command that launches the user's installed `claude` binary through the PDD Cloud `/v1/claude-gateway` gateway. Preserves `~/.claude/settings.json`, `~/.claude.json`, and the user's personal `claude` login while managing shared or pinned Cloud leases across concurrent sessions.

## Dependencies

- [Cloud accounts and login pool](login-pool.prompt.md) supplies Cloud Accounts transport, Claude settings overlay, and gateway cleanup helpers.
- [Secret redaction](secret-redaction.prompt.md) supplies secret registration and redaction.

## Domain decisions

### Isolation, settings overlay, and subshell hygiene

- **Preserve stock Claude home:** Leave `CLAUDE_CONFIG_DIR`, `~/.claude/settings.json`, and `~/.claude.json` untouched so chats, `--resume` (`~/.claude/projects`), plugins (`~/.claude/plugins`), skills, hooks, `CLAUDE.md`, `statusline.sh`, MCP servers, and `--chrome` work with zero mirroring or path rewriting.
- **Per-session `0600` `--settings` overlay:** Because `~/.claude/settings.json` `env` overrides process env vars and multiple `--settings` flags do not merge (last wins), extract user `--settings` flags and merge the last valid user value with PDD's gateway overlay into one `0600` file under `<runtimeDir>/sessions/`.
- Pass `--settings <path>` to `claude` (never inline JSON so tokens never appear in `ps`), and delete the session settings file immediately on exit.
- **Merged overlay keys:** Set `env` entries `CLAUDE_CODE_OAUTH_TOKEN`, `ANTHROPIC_BASE_URL`, `ANTHROPIC_API_KEY: ""`, `ANTHROPIC_AUTH_TOKEN: ""`, `CLAUDE_CODE_USE_BEDROCK: "0"`, `CLAUDE_CODE_USE_VERTEX: "0"`, `CLAUDE_CODE_USE_FOUNDRY: "0"`, and top-level `apiKeyHelper: ""`.
- **Subshell env scrubbing:** Strip `PDD_*` and ambient Anthropic auth/routing vars (`CLAUDE_CODE_OAUTH_TOKEN`, `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, `ANTHROPIC_BASE_URL`, `CLAUDE_CODE_USE_BEDROCK`, `CLAUDE_CODE_USE_VERTEX`, `CLAUDE_CODE_USE_FOUNDRY`) from the spawned `claude` env.
- Never set `CLAUDE_CODE_SUBPROCESS_ENV_SCRUB=1`: Claude Code disables bypass/auto permission modes when it is set and already strips `CLAUDE_CODE_OAUTH_TOKEN` from Bash subshells natively.
- **Legacy residue cleanup:** On session acquisition, call `restoreLocalClaudeGatewayConfig` with `removeManagedFile: false` (and `{ env }` on `logout`) to clear legacy `pddg_*` tokens, managed `claude-gateway` `ANTHROPIC_BASE_URL`, or PDD-fingerprinted `sk-ant-oat*` tokens from `~/.claude/settings.json` without touching user settings.

### CLI entry, argument parsing, and route dispatch

```mermaid
flowchart TD
    A["Parse leading PDD flags and Claude args"] --> B{"Route type?"}
    B -->|Detached background flag| R1["Reject launch immediately"]
    B -->|Version, help, or offline subcommand| R2["Pass straight to stock claude"]
    B -->|Login or setup-token| R3["Print enrollment or personal-login instructions"]
    B -->|Logout| R4["Clear shared lease and restore legacy config"]
    B -->|Chat session| S1["Acquire shared or pinned runtime session"]
    S1 -->|Transient failure in auto fail-open| R2
    S1 -->|Lease ready| S2["Write session settings and start heartbeat"]
    S2 --> S3["Run claude and unlink session settings first on exit"]
    S3 --> S4["Release lease when last live session exits"]
```

- **Executable entry (`bin/pdd-claude.mjs`):** Check `process.versions.node` major version is at least `22` before dynamically importing `../src/pdd-claude.mjs` with `.then(...)` and setting `process.exitCode` (zero static imports before check, zero top-level `await`, zero hard `process.exit`). Return exit `127` on `ENOENT`.
- **Leading flags (`parsePddClaudeArgs`):** Parse optional leading `--account <label>` / `--account=<label>` (reject empty, whitespace-only, or dash-prefixed labels with exit `2`) and `--pdd-help` before `--` and before the first non-option argument.
- Consume `--` only when separating leading PDD flags from non-dash args or known Claude/wrapper options; preserve `--` when at index `0` or followed by an unknown dash token (e.g. `pdd-claude -- -prompt`, `pdd-claude --account a -- -prompt`), forwarding remaining args to `claude`.
- **Subcommand resolution:** Scan `claudeArgs` past leading global Claude value, variadic, and boolean flags to resolve the subcommand and detect `--help`/`-h`/`--version`/`-v` before `--`. Never treat prompts after `-p`/`-r`/`-w`/`-c` as subcommands, or flag values after a prompt as top-level `--help`/`-v`/`--bare`.
- **User `--settings` extraction:** Extract `--settings <file-or-json>` / `--settings=<file-or-json>` before `--` (skipping other value flags' operands), validate and parse the last value (JSON object string or readable JSON file; exit `2` if unreadable/invalid), merge with PDD's overlay, and prepend `--settings <sessionSettingsPath>`.

| Route / flags | Behavior |
|---|---|
| `--bg`, `--background` | Reject with exit `2` (detached Claude exits immediately and revokes its leased session) |
| `--version`, `-v`, `--help`, `-h` (top-level or any subcommand, incl. `logout --help`, `auth --help`), or offline/non-session subcommands (`mcp`, `plugin`, `plugins`, `doctor`, `auto-mode`, `update`, `upgrade`, `install`, `import`, `purge`, `agents`, `attach`, `logs`, `stop`, `kill`, `rm`, `respawn`, `gateway`, `auth status`, `auth help`) | Pass straight to `claude` without Cloud lease or `--settings` |
| `logout` (without `--help`/`-h`) | Delete `<runtime>/lease.json` and stale session settings files in shared runtime dir, call `releaseCloudLease`, and run `restoreLocalClaudeGatewayConfig` without touching `~/.claude` credentials or Keychain |
| `login`, `auth login`, `auth logout`, `setup-token` (without `--help`/`-h`) | Print instructions (`pdd accounts add --provider claude`, `pdd-claude logout`, or `command claude auth login` / `command claude auth logout` for personal accounts) without mutating `~/.claude` or Keychain |

### Shared and pinned runtime sessions, locking, and heartbeat

- **Shared runtime dir:** One `0700` dir per OS user at `join(resolvePddStateBase(env), 'claude-runtime', 'pdd-claude-<uid>')` (overridable via `PDD_CLAUDE_RUNTIME_ROOT`).
- Validate ancestor symlinks, runtime root, runtime dir, `pids/`, and `sessions/` via `lstatSync` before and after `mkdirSync`, refusing symlinks (incl. non-root foreign ancestor symlinks) or foreign-owned directories.
- **Locking:** Serialize acquisition, release, and lease updates with an atomic `mkdir` lock dir (`owner.json` storing PID, unique lock token, and acquisition time); dead-owner recovery after grace; atomic stale-lock recovery after 30 s; ownership-verified unlock.
- **Ref-counting and reuse:** Track live sessions in `pids/<pid>`, sweeping dead PIDs (strict `/^\d+$/`) via `process.kill(pid, 0)`. Reuse an existing valid `auto_rotate: true` `lease.json` (> 5 minutes left) across concurrent windows so many sessions share 1 lease; fail fast if leased account is `reauth_required`.
- **Cleanup ordering:** Keep `exit` and `SIGINT`/`SIGTERM`/`SIGHUP` cleanup hooks active from acquisition through `finally` release. Unlink per-session `session.settingsPath` unconditionally FIRST (in `runPddClaudeCli` `finally` and at start of `releaseSharedClaudeRuntimeSession`, before dir checks or async release).
- When the last live `pdd-claude` process exits, also unlink `<runtime>/lease.json` and call `POST /v1/accounts/leases/{lease_id}/release`.
- **Pinned `--account <label>` mode:** Allocate an isolated `0700` temp dir (`pdd-claude-pin-*`) under the runtime root with `auto_rotate: false` and `currentAccountId: null` so pinned runs never disturb shared sessions or send a stale `current_account_id`. Fail fast on `reauth_required`; delete temp dir and revoke lease on exit.
- **Background heartbeat (`startClaudeLeaseHeartbeat`):** Call `heartbeatCloudLease` (`POST /v1/accounts/leases/{lease_id}/heartbeat`) on a jittered `.unref()`'d timer (no-op if `intervalMs` is `<= 0`), reading `lease.json` each tick, deduplicating via `last_heartbeat_at`, and saving refreshed expiries under the lock while checking `stopped`.
- Clear `lease.json` on HTTP `401`, `403`, or `404` only when not `stopped` and `lease.json`'s `lease_id` still matches `leaseId`.

### Auto-wrapper fail-open (`PDD_CLAUDE_AUTO_FAIL_OPEN=1`)

Strip all `PDD_*` env vars (`PDD_TOKEN`, `PDD_ACCOUNTS_TOKEN`, `PDD_CLAUDE_AUTO_FAIL_OPEN`, etc.) on every pass-through and fail-open child spawn so they never reach stock `claude`.

| Category | Error codes / conditions | Behavior when `PDD_CLAUDE_AUTO_FAIL_OPEN=1` and `--account` omitted |
|---|---|---|
| Transient / unavailable lease | `timeout`, `network_error`, `missing_auth_token`, `no_ready_account`, `no_account_available`, `all_cooling`, `not_enrolled`, `offline`, `service_unavailable`, `rate_limited`, `lease_unavailable`, network fetch error codes, HTTP `401`, `403`, `5xx` | Fall back cleanly to stock `claude` without mutating user settings |
| Security, validation, reauth, or uncoded errors | `unsafe_runtime_dir`, `symlink_refused`, `invalid_settings`, `invalid_lease`, `reauth_required`, `unsafe_path`, `invalid_args`, `unsupported_delivery_mode`, `lock_timeout`, or uncoded non-network `Error`s | Fail closed; never fall back to stock `claude` |

## Operations

Owned modules: `bin/pdd-claude.mjs`, `src/pdd-claude.mjs`.

| Operation | Input | Output | Calls | Error codes |
|---|---|---|---|---|
| `bin/pdd-claude.mjs` | Process argv, stdio, `cwd`, `env` | Sets `process.exitCode` (`127` on `ENOENT`) | `runPddClaudeCli` | `ENOENT` |
| `runPddClaudeCli` | `{argv, cwd, env, stdin, stdout, stderr}`, `ports` (async) | Exit code (`0`, `2`, `127`, or child exit) | `leaseCloudAccount`, `releaseCloudLease`, `restoreLocalClaudeGatewayConfig`, `buildClaudeGatewaySettingsOverlay`, `redactSecrets` | See fail-closed table |
| `parsePddClaudeArgs` | `argv` (`string[]`) | Parsed PDD flags, `claudeArgs`, route info | None | `invalid_args` |
| `acquireSharedClaudeRuntimeSession` | Session options, `ports` (async) | Shared runtime session + `settingsPath` | `resolvePddStateBase`, `leaseCloudAccount`, `buildClaudeGatewaySettingsOverlay`, `restoreLocalClaudeGatewayConfig`, `rememberSecrets` | See fail-closed table |
| `releaseSharedClaudeRuntimeSession` | Session handle, `ports` (async) | Cleanup & conditional lease release | `releaseCloudLease` | None |
| `acquirePinnedClaudeRuntimeSession` | Pinned options, `ports` (async) | Pinned runtime session + `settingsPath` | `resolvePddStateBase`, `leaseCloudAccount`, `buildClaudeGatewaySettingsOverlay`, `restoreLocalClaudeGatewayConfig`, `rememberSecrets` | See fail-closed table |
| `startClaudeLeaseHeartbeat` | `{runtimeDir, leaseId, intervalMs}`, `ports` | Stoppable `.unref()`'d heartbeat controller | `heartbeatCloudLease` | None |
