# Cloud accounts CLI

Provides the `pdd accounts` command family for enrolling, importing, sharing, inspecting, switching, and syncing PDD Cloud Codex and Claude accounts. Enforces isolated PDD-managed credential homes, single-use refresh-token scrubbing, remaining-quota visibility, shell auto-switch management, and structured legacy PTY auto-rotation with zero usage-reset credit commands, options, or calls.

## Dependencies

- [Codex active seat visibility](codex-seat-visibility.prompt.md) supplies `summarizeCodexRuntimeStatus` for normalizing and formatting live `pdd-codex` runtime leases in `pdd accounts status`.
- [PDD Codex launcher](pdd-codex.prompt.md) supplies read-only `readLiveCodexRuntimeLeases`.
- [Cloud accounts and login pool](login-pool.prompt.md) supplies `/v1/accounts*` transport, `accounts-state.json` persistence, `pddManagedCodexHome(env)`, and `0600` auth materializers.
- [Secret redaction](secret-redaction.prompt.md) supplies `redactSecrets` and `rememberSecrets`.

## Domain decisions

### Isolated homes, credential safety, and materialization

- **Disposable temp directories:** All temporary login and probe homes use mode `0700` under `env.PDD_CODEX_RUNTIME_ROOT` (else `join(resolvePddStateBase(env), "codex-runtime")`, never `/tmp`, so Linux `noexec` `/tmp` mounts cannot break CLI helpers).
- Delete temporary plaintext auth files immediately after Cloud upload and probing, and wipe temp directories in `finally`.
- **Personal home non-mutation:** Never read or write `~/.codex/auth.json` on `add`, `use`, `next`, `sync`, `status`, `codex`, `accept`, `leave`, `remove`, or `auto off`. Never write `~/.claude/settings.json` on `add` or touch genuinely user-managed `~/.claude/settings.json` tokens on cleanup.
- **No raw fallback on lease failure:** If post-enroll `/v1/accounts/lease` returns `all_cooling` or fails, never fall back to writing raw OAuth tokens to disk and keep unprobed offline fallback usage fields `null` (never fabricating `0%` used).
- **Scrubbed local Codex usage probe:** When server usage windows are unpopulated, probe Codex usage fail-open inside a disposable `0700` probe `CODEX_HOME` whose `auth.json` copy has `tokens.refresh_token` cleared to `""` so `codex app-server` uses only `access_token` and never spends the uploaded single-use `refresh_token`.
- **Managed lease materialization:** Post-enroll sync, `import`, `use`, `next`, `sync` (only when materializing or switching, never on the `0ms` cached fast path), `codex`, and `accept` write exclusively inside `pddManagedCodexHome(env)` (`${stateDir}/codex-home`) or `pddManagedClaudeHome(env)`.
- For Codex, write `0600` `auth.json` (forwarding account plan metadata into `materializeLocalCodexAuth`) and `0600` `config.toml` (`cli_auth_credentials_store = "file"`, mirroring safe non-isolated `~/.codex` entries and merging `~/.codex/config.toml`).
- Call `stopCodexAppServerDaemon` on `pddManagedCodexHome(env)` whenever credentials there are written or removed so no stale `app-server-daemon` holds old credentials.
- Both owner and shared `gateway_grant` leases write zero real OpenAI OAuth tokens on Codex's native `"openai"` provider (`openai_base_url` and `chatgpt_base_url` set to constant `<origin>/v1/codex-gateway` for `pddg_lse_` grants, retaining `[model_providers.pdd_codex_gateway]` as a session compatibility alias).
- **Reconciliation and cleanup:** On `pause` (active account), `remove`, `leave`, `auto off`, and `list` reconciliation, update `accounts-state.json` (`enrolled`, `providers`, pruning removed/revoked `active` and `cooling`).
- Call `restoreLocalCodexGatewayConfig` (removing managed `auth.json` and any legacy `~/.codex/config.toml` gateway block) when no active Codex remains, and call `restoreLocalClaudeGatewayConfig` when no active Claude remains.

### Enrollment, import, conflict recovery, and sharing

- **Pre-mutation guards:** Validate `--with` targets (`USER`, `ORG/TEAM`, `@ORG`) before sign-in or Cloud mutations, and reject `--device-auth` for Claude (`exitCode: 2`) before starting `claude`.
- Validate all four Codex OAuth token fields (`access_token`, `refresh_token`, `id_token`, `account_id`) locally before uploading to `POST /v1/accounts`.
- **Codex `add`:** Run `codex login -c 'cli_auth_credentials_store="file"'` (with `--device-auth` when passed) in a disposable `0700` `CODEX_HOME`, upload, probe fail-open if needed, lease, and materialize into `pddManagedCodexHome(env)`.
- **Claude `add`:** Run `claude setup-token` in an isolated `0700` `CLAUDE_CONFIG_DIR` with `COLUMNS=500` so ~108-char `sk-ant-oat01-...` tokens do not wrap.
- Strip ANSI CSI/OSC sequences and unwrap soft-wrapped `sk-ant-oat...` continuations, extracting strictly from `setup-token` output or files inside that temp `CLAUDE_CONFIG_DIR` (never `~/.claude/settings.json`, `~/.claude/.credentials.json`, or ambient `CLAUDE_CODE_OAUTH_TOKEN`).
- When no login runner port is injected and no token is piped on `stdin`, require both `stdin` and `stdout` to be interactive TTYs: spawn with inherited `stdin` and piped `stdout`/`stderr` streamed live so the user sees the OAuth URL and pastes the code without closing `stdin`.
- When either `stdin` or `stdout` is non-interactive (e.g. `OUT=$(pdd accounts add --provider claude)`), fail fast (`exitCode: 1`) with an actionable message naming interactive `pdd accounts add --provider claude` or `pdd accounts import --provider claude`.
- **Import symlink safety:** Before inspecting `--from`, `detectImportProvider` and `import` check `--from`, its non-root parent dir (allowing root-owned OS system symlinks such as macOS `/tmp`), and child files inside a `--from` dir via `lstatSync`, throwing `CloudAccountsError` (`code: "symlink_refused"`) before reading targets.
- Allow a dotfile-symlinked Codex `auth.json` only when `realpathSync` resolves to a regular file outside `pddManagedCodexHome(env)`.
- **Codex `import` and refresh-token scrub:** Read `~/.codex/auth.json` (or `PATH` / `PATH/auth.json`), refusing an already-scrubbed empty `refresh_token`, validate all four fields, upload, probe fail-open, lease, and materialize.
- Atomically scrub `tokens.refresh_token` to `""` (`0600`, writing through the resolved target if dotfile-symlinked) ONLY when local lease materialization succeeded, while failed or cooling leases leave local credentials intact.
- When scrubbing, also stop any running `codex app-server` daemon in `dirname(importSourcePath)` if distinct from `pddManagedCodexHome(env)` so neither local `codex` nor a background daemon spends the single-use refresh token (`refresh_token_invalidated`).
- **Claude `.credentials.json` fallback:** Standard `claude auth login` writes `<configDir>/.credentials.json` (`claudeAiOauth`: `accessToken`, `refreshToken`, `expiresAt`) without setting `env.CLAUDE_CODE_OAUTH_TOKEN` in `<configDir>/settings.json`.
- When `--from <dir>` or default discovery (`CLAUDE_CONFIG_DIR` or `~/.claude`) lacks `CLAUDE_CODE_OAUTH_TOKEN` in `settings.json`, `readClaudeTokenFromPath`, `readLocalClaudeToken`, and `detectImportProvider` inspect `<dir>/.credentials.json`.
- **Short-lived token expiry guard:** Whenever `claudeAiOauth` is present (including direct `.credentials.json` `--from`, checked before regex extraction), register its secret fields in `rememberSecrets` and check `expiresAt` (numeric epoch ms or ISO timestamp).
- If `expiresAt` is present and invalid or within 60 s of expiry, throw `CloudAccountsError` (`code: "expired_local_login"`) naming `<target>` and directing to `pdd accounts add --provider claude` or `claude setup-token` before uploading or touching settings; else accept non-empty `claudeAiOauth.accessToken`.
- **Labels on `add`/`import`:** When `--label` is omitted (incl. `--loop`), derive the base label from the `id_token` `email` local-part slug without a `codex-` prefix, disambiguating same-provider collisions as `<base>-2`, `<base>-3`, ... unless `--replace` is set.
- Fall back to `<provider>-main` (single) or `<provider>-1`, `<provider>-2`, ... (`--loop`) only when no email claim exists; explicit `--label PREFIX` with `--loop` uses `<prefix>-1`, `<prefix>-2`, ...
- **`409` duplicate-label conflicts:** Delete an existing owned Cloud account only when `--replace` or interactive `[r]eplace` (choices: `[r]eplace`, disambiguated `<label>-2`, `[s]kip`) is confirmed right before re-uploading, preserving all prior user, team, org, and `github_user_id`-only shares (`github_user_id` without `github_login`).
- If replacement upload fails after deletion, leave any local import source unscrubbed and surface a recovery message naming the removed label/account ID and preserved shares. On in-place credential refresh (`already_enrolled`), note that existing shares remain active.
- **`--loop` behavior (`add`):** Require interactive TTY or injected prompt port (`exitCode: 2` otherwise); print numbered banners and `<email> -> "<label>"`; offer `[R]etry` / `[s]kip` on transient `POST /v1/accounts` errors without repeating OAuth login.
- Detect server `already_enrolled` and session duplicate `account_id`s without advancing the counter; treat `SIGINT` (exit `130` or `SIGINT`) as a clean loop exit (`exitCode: 0`); prompt `Enroll another <provider> account? [Y/n] `.
- **Sharing and invites (`share`, `unshare`, `accept`):** `share` and `unshare` require either `LABEL` or `--all` (never both or neither; `exitCode: 2`), accept `--provider` on both, filter `--all` to owned accounts, and skip duplicate invites when an active or pending share already exists for the target.
- `share` verifies `gh api users/USER` resolves a GitHub `"User"` account (rejecting organizations without `/<team>`).
- `accept INVITE` leases and materializes into `pddManagedCodexHome(env)` or `pddManagedClaudeHome(env)` whenever no active account is set for that provider or the active lease is expired or missing on disk, surfacing a clear warning if post-accept lease sync fails.

### Label resolution, quota visibility, list, and status

- **`resolveAccount` lookup:** Accepts optional `provider` (`codex` or `claude`); matches exact `account_id`, exact `label`, case-insensitive `label`, then slug-normalized `label` (`glt+oai2` resolves `glt-oai2`).
- Throws `exitCode: 2` naming `--provider codex` and `--provider claude` when `--provider` is omitted and `LABEL` matches both providers. `use` refuses `reauth_required` accounts with a clear re-auth command.
- **Remaining quota visibility:** Human tables, status summaries, and switch/rotation banners render 5h and 7d quota as `XX% left` (`100 - used_percent` clamped to `0..100%`, or `-` when `null`). `--json` outputs emit zero secrets and include `five_hour_used_percent`, `weekly_used_percent`, `five_hour_left_percent`, and `weekly_left_percent`.
- **`list` output:** Calls `listCloudAccounts({refresh: true})` (`GET /v1/accounts?refresh=true`), marks active per provider with `*`, and renders aligned columns (`*`, `LABEL`, `PROVIDER`, `ACCESS`, `5H`, `7D`, `STATE`, `REFRESH`).
- `STATE` values are `ready`, `cooling`, `draining`, `paused`, and `reauth_required`; `5H`/`7D` show `XX% left (RESET)` or `-`; `REFRESH` shows last refresh and expiry summary (`last_refresh_at` included in `list` and `--json`), followed by `reauth_required` hints and non-redundant `pending_invites` (omitting invites already in `accounts`).
- **`status` output and sanitization:** Fails open to local `accounts-state.json` when offline. `--json` preserves exact schema with zero secrets (`codex_home.path`, `auto_switch.profiles`, `codex_runtime`, `active`, `cooling`, `reauth_required`, `accounts`, `pending_invites`, `five_hour_left_percent`, `weekly_left_percent`).
- Human `status` renders blank-line-separated sections with aligned keys, `YYYY-MM-DD HH:MM UTC` resets, and lease durations (`valid (<1m left)`, `valid (<M>m left)`, `valid (<H>h [<M>m] left)`, `valid (<D>d [<H>h] left)`, `expired`, or `unknown`).
- Sanitize all rendered human-status metadata (`label`, `owner_login`, `provider`, `state`, and unparseable timestamp fallbacks) by stripping ANSI CSI escapes, replacing ASCII controls (`0x00–0x1F`, `0x7F`, incl. `\r`, `\n`, `\t`) with spaces, collapsing repeated whitespace, and trimming.

| Human `status` section | Display rule |
|---|---|
| `PDD Cloud Accounts` | Aligned `Status:` (`enrolled (<N> account(s)[, <M> pending invite(s)])`, `enrolled (offline — cached local state)`, or `not enrolled[...]`) and `Auto-switch:` (`on` or `off`, omitting shell profile paths and `Codex home:`, which remain in `--json` and `auto status`) |
| `Running pdd-codex` | Shown only when 1+ live leases exist (read-only `readLiveCodexRuntimeLeases` + `summarizeCodexRuntimeStatus`): aligned rows with seat label, access, `auto-rotate: on\|off`, live session count, and `[pinned]` |
| `Active Seats` | Omitted if not enrolled with no active seats; `  None` if enrolled with none; else per-provider block `<provider>  <label>  [<state>]  [owner\|shared (...)]`, indented `Quota:` (`5h <XX>% left [(resets <UTC>)] \| 7d <XX>% left [(resets <UTC>)]`, or `-`), and `Lease:` (`valid (<duration> left)`, `expired`, or `unknown`, omitting `delivery_mode`, expiry timestamps, and `Refreshed:`) |
| `Action Required` | Shown only when `reauth_required` is non-empty: indented `Re-authenticate "<label>" (<provider>):` and `pdd accounts add --provider <provider> --label <label>` |

### Sync fast path, shell auto-switch, and legacy PTY supervisor

```mermaid
flowchart TD
    A["Invoke pdd accounts sync"] --> B{"Quiet mode and provider inactive?"}
    B -->|Yes| Z["Return success with zero network calls"]
    B -->|No| C{"Cached active lease healthy and materialized?"}
    C -->|Yes| Z
    C -->|No| D["Request bounded lease from Cloud API"]
    D -->|Healthy lease returned| E["Materialize managed home and return success"]
    D -->|Transient timeout or error| F{"Existing local Codex lease still valid on disk?"}
    F -->|Yes| G["Keep managed Codex home active"]
    F -->|No| H["Fail open to personal home"]
```

- **`sync` fast path and fail-open:** Always exits `0`. With `--quiet` when Cloud accounts are inactive for the provider, return immediately with zero network calls.
- Return a `0ms` no-op when `accounts-state.json` has a locally materialized `"ready"` lease (never `paused`, `cooling`, or `reauth_required`) below `100%` on 5h and 7d, > 15 min from `expires_at` (> 5 min from `access_token_expires_at` when known), with files present in `pddManagedCodexHome(env)` or `pddManagedClaudeHome(env)`.
- Otherwise call `POST /v1/accounts/lease` bounded by `--timeout-ms` (default `1200`, zero retries with `--quiet`). On transient non-`reauth_required` timeout/error while `saved.active.codex` is unrevoked, `Date.parse(expires_at)` is after `now`, and `managedCodexAuthPath(env)` exists, keep `codexHealthyHome` set to `pddManagedCodexHome(env)`.
- With `--print-codex-home` or `PDD_PRINT_CODEX_HOME=1`, print `pddManagedCodexHome(env)` only when a healthy active Codex lease is confirmed and materialized (preserving the valid 7-day lease on transient failure), else print nothing so the wrapper falls back to `~/.codex`.
- **Shell auto-switch (`auto on|off|status`):** Off by default. Manages `~/.zshrc`, `~/.bashrc`, and `<XDG_CONFIG_HOME or ~/.config>/fish/config.fish` (creating `~/.config/fish` when needed) with markers `# >>> pdd accounts auto >>>` ... `# <<< pdd accounts auto <<<`.
- Uses one shared atomic profile writer preserving dotfiles symlinks (writing through the resolved target via temp-file + atomic rename) and existing file permissions (mode).
- **Self-healing block upgrade:** Whenever `env.HOME` is explicitly set, `refreshInstalledAutoSwitchBlocks({env}, ports)` runs fail-open (`try/catch`, never falling back to `homedir()` when `env.HOME` is absent) at start of `list`, `status`, `add`, `import`, `use`, `next`, `codex`, `sync`, and `accept`.
- If an existing profile already contains both auto-switch markers and differs from `applyAutoSwitchBlock` output, upgrade that block in place (preserving permissions and dotfiles symlinks) while never creating or touching unmarked profiles.
- **Codex wrapper routing:** Scan past `codex-cli` top-level value options, stopping at the first unknown non-flag positional prompt (`codex "explain login" logout` stays interactive). Bypass `CODEX_HOME` (and refuse inside `pddManagedCodexHome(env)`) for `codex logout` or `codex login` without `status`.
- By default, Codex wrapper delegates to `PDD_CODEX_AUTO_FAIL_OPEN=1 command pdd-codex "$@"` (clearing stale managed `CODEX_HOME`, falling back to stock `codex` when `pdd-codex` is absent or Cloud Codex is inactive/offline).
- Setting `PDD_LEGACY_PTY_ROTATE=1` opts into `pdd accounts sync --provider codex --quiet --timeout-ms 1200` and `pdd accounts codex -- "$@"` for interactive TTY launches (default chat, `resume`, or `fork`).
- **Claude wrapper routing:** When `CLAUDE_CONFIG_DIR` is unset and arg 1 is not `auth`, `login`, `logout`, `setup-token`, `-v`, `--version`, `-h`, or `--help`, delegate to `PDD_CLAUDE_AUTO_FAIL_OPEN=1 command pdd-claude "$@"` (falling back to stock `claude` when absent or Cloud Claude is inactive/offline).
- **`pdd accounts codex [ARGS...]` passthrough:** Sync/lease healthy Codex into `pddManagedCodexHome(env)` (failing open to plain `codex` when unenrolled or offline without active lease). Accept direct passthrough flags (`-m gpt-5.4` or `-- -- -prompt`, stripping at most one leading `--`).
- Non-interactive subcommands run with `CODEX_HOME` set to `pddManagedCodexHome(env)` and stream stdin, stdout, and stderr directly via `spawn` (no buffer/timeout kill; signal exits map to non-zero exit codes).
- **Interactive PTY hygiene:** Forward `stdout` `resize` events over a control fd to the Python PTY supervisor (`TIOCSWINSZ` ioctl + `SIGWINCH` to child process group); restore TTY raw mode on `SIGINT`, `SIGTERM`, `SIGHUP`, and `exit`.
- Kill the `codex` process group (`os.killpg` `SIGTERM`, then `SIGKILL`) if the parent exits or the stdin/control pipe closes.
- **Rollout session pinning:** Snapshot existing `sessions/.../rollout-*.jsonl` and `session_index.jsonl` IDs pre-launch; skip historical rollouts whose mtime predates turn start before canonicalizing or reading.
- Read line-1 `session_meta` in chunks up to 4 MiB only after newline flush; exclude subagents (`thread_source`, `parent_thread_id`, `source.subagent`).
- Pin for the supervisor's lifetime only the newly created rollout matching `cwd` and turn start (pre-pinning an explicit UUID only for `resume <uuid>`, never `fork <parentUuid>`, and excluding `<parentUuid>` so `fork` pins the child rollout).
- **Structured quota monitoring:** Never kill a live interactive TUI or set `limit_reached: true` from raw PTY `stdout`/`stderr` (prevents false positives from `rg`, `git diff`, or reading source).
- Detect exhaustion strictly from structured API/turn error records in the pinned rollout JSONL (`429`, `usage_limit_exceeded`, `usage_limit_reached`, `insufficient_quota`, `quota_exceeded`, or `rate_limit_exceeded` with quota exhaustion) or Cloud usage (`limit_reached` or `100%` 5h/7d).
- Scan past oversized JSONL lines above the 2 MiB slice cap so the byte offset never wedges. Fall back to exit-output classification only on non-zero exit in non-interactive mode or early startup before a rollout exists.
- **Rotation and relaunch:** On exhaustion, report usage fail-open, rotate `pddManagedCodexHome(env)/auth.json` to the next ready Codex lease (displaying `5h`/`7d` `XX% left`), and preserve `codex resume`-supported top-level flags (incl. `-i`/`--image`).
- Keep `initialArgs` intact when turn-0 rotation occurs before session pinning on a non-`resume` launch (incl. `fork`); otherwise relaunch `codex resume` with the pinned session ID (or `--last` for `resume` without UUID).

## Operations

Owned modules: `src/accounts-cli.mjs` and `src/accounts/` (`auto-switch.mjs`, `cli-dispatch.mjs`, `cli-format.mjs`, `cli-status-sync.mjs`, `enroll-iteration.mjs`, `enroll-login.mjs`, `enroll-upload.mjs`, `import-auth.mjs`, `share-helpers.mjs`, `legacy-pty-rollout.mjs`, `legacy-pty-turn.mjs`, `legacy-pty-rotate.mjs`).

### Exported API

| Operation | Input | Output | Calls | Error codes |
|---|---|---|---|---|
| `runAccountsCli` | `input`, `ports` (async) | CLI result with `exitCode` | `summarizeCodexRuntimeStatus`, `readLiveCodexRuntimeLeases`, `listCloudAccounts`, `leaseCloudAccount`, `reportCloudAccountUsage`, `materializeLocalCodexAuth`, `materializeLocalClaudeAuth`, `restoreLocalCodexGatewayConfig`, `restoreLocalClaudeGatewayConfig`, `stopCodexAppServerDaemon`, `pddManagedCodexHome`, `pddManagedClaudeHome`, `resolvePddStateBase`, `redactSecrets`, `rememberSecrets` | `exitCode: 1`, `exitCode: 2`, `symlink_refused`, `expired_local_login` |
| `readCodexFullAuthBundle` | `fs`, `env`, `explicitAuthPath` | Validated Codex auth bundle | `rememberSecrets` | `symlink_refused` |
| `readClaudeTokenFromPath` | `fs`, `fromPath`, `options` | Validated Claude OAuth token | `rememberSecrets` | `symlink_refused`, `expired_local_login` |
| `readLocalClaudeToken` | `fs`, `env`, `extraText`, `options` | Validated local Claude OAuth token | `rememberSecrets` | `symlink_refused`, `expired_local_login` |
| `detectImportProvider` | `fs`, `env`, `options` | Detected provider (`"codex"` or `"claude"`) | `rememberSecrets` | `symlink_refused`, `expired_local_login` |
| `renderAutoSwitchBlock` | `shell` | Marked auto-switch shell block string | None | None |
| `applyAutoSwitchBlock` | `text`, `shell` | Updated profile text with marked block | None | None |
| `removeAutoSwitchBlock` | `text` | Profile text with marked block removed | None | None |
| `refreshInstalledAutoSwitchBlocks` | `{env}`, `ports` | Upgrades existing marked blocks fail-open | None | None |

### CLI subcommands (`pdd accounts ...`)

| Subcommand | Flags & operands | Behavior summary |
|---|---|---|
| `list` (default) | `[--json]` | Live refresh (`GET /v1/accounts?refresh=true`), reconcile local state, render table or JSON |
| `status` | `[--json]` | Live or cached status sections (`Running pdd-codex`, `Active Seats`, `Action Required`) or full JSON |
| `add` | `[--provider codex\|claude] [--label NAME] [--loop] [--replace] [--device-auth] [--with USER\|ORG/TEAM[,...]]` | Isolated login, upload (`POST /v1/accounts`), probe fail-open, lease, materialize, share |
| `import` | `[--provider codex\|claude] [--from PATH] [--label NAME] [--replace] [--with USER\|ORG/TEAM[,...]]` | Safe local import, upload, probe, materialize, post-materialization Codex refresh-token scrub, share |
| `use` | `LABEL [--provider codex\|claude]` | Resolve label, refuse `reauth_required`, pin & materialize via `POST /v1/accounts/lease`, show `5h`/`7d` left |
| `next` | `[--provider codex\|claude]` | Skip current active, lease next ready (soonest `weekly_reset_at`), materialize, show `5h`/`7d` left |
| `codex` | `[ARGS...]` | Sync/lease into managed Codex home, passthrough non-interactive or run PTY supervisor with rotation |
| `sync` | `[--provider codex\|claude] [--quiet] [--timeout-ms MS] [--print-codex-home]` | Fail-open `0ms` cached fast path or bounded lease refresh |
| `auto` | `on \| off \| status` | Install, remove, or check marked shell auto-switch blocks |
| `pause`, `unpause` | `LABEL [--provider codex\|claude]` | Pause (cleaning local active config) or unpause account |
| `share`, `unshare` | `[LABEL] [--all] [--provider codex\|claude] [--user USER] [--with USER\|ORG/TEAM[,...]]` | Share or unshare owned account(s), skipping duplicate invites |
| `accept` | `INVITE` | Accept share invite and lease/materialize if provider lacks healthy local lease |
| `leave`, `remove` | `LABEL [--provider codex\|claude]` | Leave shared or remove owned account, reconciling state and cleaning managed homes |
| `log` | `LABEL [--provider codex\|claude] [--json]` | Show account activity log in text or JSON |
