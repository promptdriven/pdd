# Wrapper native-parity launch and enrollment policies

Decides Codex `0.178.0` and Claude Code `v2.1.349` wrapper launch policies and validates Claude OAuth enrollment payloads so PDD-launched sessions stay indistinguishable from native runs while preserving shared-seat boundaries.

Applying shared-seat restrictions to owners on solo seats, stripping personal developer tools, mutating JSON stdout, or leaking `pddg_` tokens to direct provider endpoints breaks everyday workflows. Centralizing these pure routing, environment, mirror, and enrollment decisions keeps both wrappers exact and testable without host I/O.

**In short**
- Starts when `pdd codex`, `pdd claude`, or `pdd accounts` prepares a launch or validates a Claude credential enrollment.
- Limits: zero file, network, process, or clock I/O; scrubs all `11` modern Claude routing/auth environment variables; enables Codex `features.apps` only when the caller owns the leased seat (`is_owner: true`, pinned or auto-rotating), disables `features.apps` on borrowed seats (`is_owner: false`) with a one-line interactive notice explaining why, and exports `PDD_ACTIVE_SEAT` / `PDD_ACTIVE_ACCOUNT_OWNER` for Claude statuslines without forcing gateway model discovery.
- When it says no: detached Claude `--bg`/`--background` launches return `route: "refuse_detached"`, and blank or missing Claude enrollment tokens return `ok: false` with `error: "missing_access_token"` or `"missing_refresh_token"`.

![Inputs, outputs and dependencies of cli/wrapper-native-parity](../../.pdd/cards/cli/wrapper-native-parity.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolve_codex_launch_policy` | `{ argv: text[], is_owner: bool, auto_rotate: bool, lease_id: text, gateway_base_url: text, is_tty: bool, has_user_color_flag: bool, is_json_output: bool }` | `{ route: text, features_apps: bool, apps_disabled_notice: text?, shell_snapshot: bool, preserve_user_openai_api_key: bool, refresh_token_url_override: text?, suppress_seat_notice: bool, color_mode: text, mirror_policy: object }` | — | — |
| `resolve_claude_launch_policy` | `{ argv: text[], env_keys: text[], is_owner: bool, auto_rotate: bool, lease_id: text, pddg_grant: text, gateway_origin: text, rate_limit_tier?: text, seat_label?: text, owner_login?: text, has_bare_flag: bool, has_print_flag: bool, output_format?: text, inject_effort_opt_in: bool, is_window_1_with_replaced_cache: bool }` | `{ route: text, auth_env_mode: text?, gateway_env: object, stripped_env_vars: text[], mutate_json_stdout: bool, keep_heartbeat_alive: bool }` | — | — |
| `classify_claude_enrollment` | `{ mode: text, access_token?: text, has_refresh_token: bool, scopes?: text[], subscription_type?: text, rate_limit_tier?: text }` | `{ ok: bool, mode?: text, inference_only?: bool, has_refresh_token?: bool, scopes?: text[], subscription_type?: text, rate_limit_tier?: text, error?: text }` | `invalid_mode`, `missing_access_token`, `missing_refresh_token` | — |

## Dependencies

- [AccountSeat](../../contracts/accounts.md#accountseat)
- [SeatLease](../../contracts/accounts.md#seatlease)
- [LeaseResponse](../../contracts/accounts.md#leaseresponse)

</details>

## One policy pass with Maya and Alex

Alex runs `pdd codex` on his own pinned seat (`is_owner: true`, `auto_rotate: false`) with lease `lse_cx_1` and gateway base `https://codex-gateway.promptdriven.ai/v1/codex-gateway/lse_cx_1`. `resolve_codex_launch_policy` routes him to `leased_interactive`, enables `features_apps: true` (with `apps_disabled_notice: null`) and `shell_snapshot: true`, keeps his subshell `OPENAI_API_KEY` intact, sets `refresh_token_url_override` to `https://codex-gateway.promptdriven.ai/v1/codex-gateway/lse_cx_1/oauth/token`, prints the seat notice (`suppress_seat_notice: false`), and enables comment-preserving, non-symlinked SQLite mirror rules. When Devon launches `pdd codex` on a borrowed seat (`is_owner: false`), `features_apps` is `false` so Codex does not call the owner's blocked `/ps/mcp` connected apps, and `apps_disabled_notice` tells Devon why in one line. Later Priya runs `pdd claude --bare -p "ping" --output-format json` on `https://claude-gateway.promptdriven.ai` with grant `pddg_lse_cl_1`. `resolve_claude_launch_policy` chooses `auth_env_mode: "api_key"`, sets `ANTHROPIC_API_KEY` to `pddg_lse_cl_1` without setting `CLAUDE_CODE_OAUTH_TOKEN`, populates root-origin gateway URLs and login/logout guards, strips modern conflicting env keys, leaves JSON stdout unmutated (`mutate_json_stdout: false`), and keeps Window 1 heartbeating its own lease even if Window 2 replaces `v2/lease.json`.

## Codex native-parity launch policy

### `resolve_codex_launch_policy`

Computes the route, feature flags, borrowed-seat connected-apps notice, refresh hook, notice suppression, color handling, and runtime mirror policy for a `pdd codex` launch after leading PDD flags have been stripped. **Leased Codex launches enable `features_apps: true` when the caller owns the seat (both pinned and auto-rotating), turn `features_apps: false` on borrowed seats (`is_owner: false`) with a one-line interactive notice explaining why, and return `features_apps: false` on non-leased routes.**

Scan `argv` before `--` (supporting combined short or long flag forms such as `-C=dir`, `-m=model`, `-c=key=val`, `--model=o3`, `--cd=dir`, and skipping the next token after spaced global value flags `-c`, `--config`, `--enable`, `--disable`, `--remote`, `--remote-auth-token-env`, `-i`, `--image`, `-m`, `--model`, `--local-provider`, `-p`, `--profile`, `-s`, `--sandbox`, `-C`, `--cd`, `--add-dir`, `-a`, `--ask-for-approval`, `--color`, `--env`):

1. **Route selection (`route`)** — evaluate top to bottom and pick the first match:
   - Help or version flag (`--help`, `-h`, `--version`, `-V`) anywhere before `--`, or first positional subcommand `help`, `completion`, `update`, `sandbox`, `app`, or bare `mcp` (with no sub-subcommand or `mcp help`) → `"offline_passthrough"`.
   - First positional subcommand is `login` → `"login_help"`.
   - First positional subcommand is `logout` → `"logout"`.
   - First positional subcommand is `plugin` with second positional token `marketplace` (for example `["plugin", "marketplace", "list"]`), or `mcp` followed by `add`, `remove`, `list`, or `get`, or `features`, `apply`, `a`, `archive`, `unarchive`, `delete`, `migrate-rollouts`, or `migrate-nfs-db` → `"offline_config_mirror"`.
   - First positional subcommand is `exec`, `e`, or `review` → `"leased_exec"`.
   - Anything else — including bare TUI, interactive prompt, `resume`, `fork`, `remote-control`, `plugin` (other than `plugin marketplace`), or launches carrying `--cloud` or `--env <name>` → `"leased_interactive"`.

2. **Native feature flags and borrowed-seat connected-apps guard:**
   - `features_apps`: `true` on leased routes (`"leased_interactive"` and `"leased_exec"`) ONLY when `is_owner` is `true` (covering both pinned `auto_rotate: false` and automatic switching `auto_rotate: true`). On borrowed seats (`is_owner: false`, whether `auto_rotate` is `true` or `false`) and on non-leased routes (`"offline_passthrough"`, `"offline_config_mirror"`, `"login_help"`, `"logout"`), return `false`. Connected apps (`/ps/mcp`, Slack, Google Drive) belong to the seat owner and are refused with `403` `owner_only_endpoint` for borrowers on the gateway, so turning `features.apps` off prevents failed plugin tools while keeping models, usage, web search, saved resets, and organization plugins (`/ps/plugins/*`) working.
   - `apps_disabled_notice`: when `route` is `"leased_interactive"`, `is_owner` is `false`, and `suppress_seat_notice` is `false`, return `"pdd-codex: connected apps are off on this borrowed seat (they stay private to the seat owner)."`. In all other cases — owned seats (`is_owner: true`), non-leased routes, `leased_exec`, non-TTY runs, `--json` output, and quiet subcommands where `suppress_seat_notice` is `true` — return `null`.
   - `shell_snapshot`: always `true` (the wrapper relies on `shell_environment_policy` to exclude only PDD and gateway secrets rather than disabling snapshots).
   - `preserve_user_openai_api_key`: always `true` (subshells keep the user's ambient `OPENAI_API_KEY` instead of stripping it unnecessarily).

3. **Live TUI refresh override (`refresh_token_url_override`):**
   - When `route` is `"leased_interactive"` or `"leased_exec"`, trim any trailing `/` from `gateway_base_url` and return `"<trimmed_gateway_base_url>/oauth/token"` so a live Codex TUI self-heals on HTTP `401` through PDD's lease refresh endpoint.
   - For non-leased routes (`"offline_passthrough"`, `"offline_config_mirror"`, `"login_help"`, `"logout"`), return `null`.

4. **Seat notice suppression (`suppress_seat_notice`):**
   - Return `true` when `is_tty` is `false`, or `is_json_output` is `true`, or `route` is not `"leased_interactive"`, or the first positional subcommand before `--` is `plugin`, `remote-control`, `exec`, `e`, `review`, `mcp`, `app-server`, `mcp-server`, or `exec-server`, or any flag before `--` is `--json` or `--experimental-json`.
   - Otherwise return `false`.

5. **TTY color preservation (`color_mode`):**
   - When `route` is `"leased_exec"` and `has_user_color_flag` is `false` and `is_tty` is `true`, return `"always"` so piped failover capture preserves TTY colors.
   - When `has_user_color_flag` is `true`, return `"user_override"`.
   - Otherwise return `"auto"`.

6. **Runtime home mirror policy (`mirror_policy`):**
   - Always return `{ "symlink_sqlite": false, "preserve_lock_siblings": true, "preserve_new_user_files": true, "preserve_config_comments": true }` so SQLite databases stay intact with `-wal`/`-shm` siblings, lock files stay beside their targets (`session_index.jsonl.lock`, `mcp-oauth-locks`), new top-level files survive exit, and `config.toml` comments are preserved on writeback.

For example: Devon runs `pdd codex` on an interactive borrowed seat (`is_owner: false`, `auto_rotate: true`, `is_tty: true`, `has_user_color_flag: false`, `is_json_output: false`) and gets `route: "leased_interactive"`, `features_apps: false`, `apps_disabled_notice: "pdd-codex: connected apps are off on this borrowed seat (they stay private to the seat owner)."`, `shell_snapshot: true`, `suppress_seat_notice: false`, and `refresh_token_url_override: "<gateway_base_url>/oauth/token"`. When Alex runs `pdd codex` on his own auto-rotating seat (`is_owner: true`, `auto_rotate: true`, `is_tty: true`), he gets `features_apps: true` and `apps_disabled_notice: null`. When Devon runs `pdd codex -C=/tmp/repo review --json` (`is_owner: false`, `auto_rotate: true`, `is_tty: true`, `has_user_color_flag: false`, `is_json_output: true`), it returns `route: "leased_exec"`, `features_apps: false`, `apps_disabled_notice: null`, `shell_snapshot: true`, `suppress_seat_notice: true`, `color_mode: "always"`, and `refresh_token_url_override: "<gateway_base_url>/oauth/token"`.

## Claude native-parity launch policy

### `resolve_claude_launch_policy`

Computes the route, auth environment mode, root-origin gateway variables, scrubbed environment keys, stdout JSON mutation rule, and heartbeat survival flag for a `pdd claude` launch after leading PDD flags have been stripped. **When `--bare` is active (`has_bare_flag: true`), auth switches to `ANTHROPIC_API_KEY` and omits `CLAUDE_CODE_OAUTH_TOKEN`; otherwise it uses `CLAUDE_CODE_OAUTH_TOKEN` and blanks `ANTHROPIC_API_KEY`.**

Scan `argv` before `--`, recognizing Claude Code `v2.1.349` value flags (such as `--model`, `--effort`, `--autocompact`, `--output-format`, `--settings`, `--environment`, `--permission-mode`, `--add-dir`), optional-value flags (`--cloud`, `--remote-control`, `--rc`, `--resume`, `-r`, `--teleport`, `--worktree`, `-w`), boolean flags (`--bare`, `--bg`, `--background`, `--desktop`, `--allow-account-switch`, `--chrome`, `--no-chrome`, `-p`, `--print`), and session-only flags (`--model`, `--effort`, `--autocompact`, `--cloud`, `--desktop`, `--bare`, `--print`, `-p`, `--output-format`, `--resume`, `-r`, `--continue`, `-c`, `--rc`, `--remote-control`, `--teleport`, `--allow-account-switch`, `--chrome`, `--no-chrome`). A flag token taking a value skips its operand (combined `--flag=value` consumes one token).

1. **Route selection (`route`)** — evaluate top to bottom and pick the first match:
   - Any `--bg` or `--background` flag before `--` → `"refuse_detached"`.
   - Any `--help`, `-h`, `--version`, or `-v` flag before `--` → `"offline_passthrough"`.
   - First positional subcommand is `auth` followed by `status` (with no session-only flag before it) → `"auth_status_pdd"` (so `pdd claude auth status` reports the PDD-managed seat instead of personal login).
   - First positional subcommand is `login`, `setup-token`, or `auth` followed by `login` → `"login_help"`.
   - First positional subcommand is `logout`, or `auth` followed by `logout` → `"logout"`.
   - First positional subcommand is `mcp`, `plugin`, `doctor`, `update`, `agents`, `logs`, or `accept-program` (when no session-only flag such as `--model`, `--effort`, `--autocompact`, `--cloud`, `--desktop`, `--rc`, or `--allow-account-switch` appears before `--`) → `"offline_passthrough"`.
   - Anything else (including bare interactive launch, prompts, `--rc`, `--allow-account-switch`, `--cloud`, `--desktop`, `--model`, `--effort`, `--autocompact`, or `--bare`) → `"leased"`.

2. **Auth environment mode (`auth_env_mode`) and gateway environment (`gateway_env`):**
   - For non-leased routes (`"offline_passthrough"`, `"auth_status_pdd"`, `"login_help"`, `"logout"`, `"refuse_detached"`): return `auth_env_mode: null` and `gateway_env: {}`.
   - For `route: "leased"`: normalize `origin` by stripping any trailing `/` from `gateway_origin` (root origin with no path prefix so Claude Code first-party gates stay active).
     - Common keys always placed in `gateway_env`:
       - `ANTHROPIC_BASE_URL`: `<origin>`
       - `CLAUDE_CODE_API_BASE_URL`: `<origin>`
       - `CLAUDE_CODE_GB_BASE_URL`: `<origin>`
       - `CLAUDE_CODE_ENDPOINT_SERVES_WEB_SEARCH`: `"1"`
       - `DISABLE_LOGIN_COMMAND`: `"1"`
       - `DISABLE_LOGOUT_COMMAND`: `"1"` (prevents in-TUI `/logout` from wiping personal Keychain)
       - `ANTHROPIC_AUTH_TOKEN`: `""`
     - Do not set `CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY` in `gateway_env` (omit it so OAuth sessions rely on Claude Code's native catalog without dead gateway discovery overhead).
     - Optional tier and live-seat statusline keys:
       - When `rate_limit_tier` is a non-empty string after trimming, set `CLAUDE_CODE_RATE_LIMIT_TIER` to that trimmed string; when absent, `null`, or blank, omit `CLAUDE_CODE_RATE_LIMIT_TIER` from `gateway_env`.
       - When `seat_label` is a non-empty string after trimming, set `PDD_ACTIVE_SEAT` to that trimmed string so user statuslines (`~/.claude/statusline.sh`) can display the live seat at all times; when absent, `null`, or blank, omit `PDD_ACTIVE_SEAT`.
       - When `owner_login` is a non-empty string after trimming, set `PDD_ACTIVE_ACCOUNT_OWNER` to that trimmed string; when absent, `null`, or blank, omit `PDD_ACTIVE_ACCOUNT_OWNER`.
     - When `has_bare_flag` is `true`: set `auth_env_mode` to `"api_key"`, set `gateway_env.ANTHROPIC_API_KEY` to `pddg_grant`, and omit `CLAUDE_CODE_OAUTH_TOKEN` from `gateway_env`.
     - When `has_bare_flag` is `false`: set `auth_env_mode` to `"oauth_token"`, set `gateway_env.CLAUDE_CODE_OAUTH_TOKEN` to `pddg_grant`, and set `gateway_env.ANTHROPIC_API_KEY` to `""`.

3. **Scrubbing modern v2.1.349 conflicting environment variables (`stripped_env_vars`):**
   - Always return every key present in `env_keys` (in the canonical order below, deduplicated) that matches the 11 modern Claude routing/auth override variables:
     1. `CLAUDE_CODE_USE_MANTLE`
     2. `CLAUDE_CODE_USE_GATEWAY`
     3. `CLAUDE_CODE_USE_ANTHROPIC_AWS`
     4. `CLAUDE_CODE_USE_ANTHROPIC_GOOGLE_CLOUD`
     5. `ANTHROPIC_UNIX_SOCKET`
     6. `ANTHROPIC_CUSTOM_HEADERS`
     7. `CLAUDE_CODE_OAUTH_REFRESH_TOKEN`
     8. `CLAUDE_CODE_OAUTH_TOKEN_FILE_DESCRIPTOR`
     9. `CLAUDE_CODE_API_KEY_FILE_DESCRIPTOR`
     10. `CLAUDE_CODE_HOST_CREDS_FILE`
     11. `CLAUDE_CODE_API_BASE_URL`
   - Any key in `env_keys` outside those 11 variables is never added to `stripped_env_vars`.

4. **JSON stdout preservation (`mutate_json_stdout`):**
   - Return `true` ONLY when all three hold: `has_print_flag` is `true`, `output_format` (lowercased and trimmed) equals `"json"`, AND `inject_effort_opt_in` is `true`.
   - In every other case — including default `-p --output-format json` when `inject_effort_opt_in` is `false` — return `false` so stock Claude JSON output and TTY output stay untouched.

5. **Window 1 heartbeat survival (`keep_heartbeat_alive`):**
   - Always return `true` for leased runs (even when `is_window_1_with_replaced_cache` is `true` because Window 2 replaced `v2/lease.json`) so Window 1 continues heartbeating its own `lease_id` until it exits or receives HTTP `401`/`403`/`404` for its own lease. For non-leased routes return `false`.

For example: Priya runs `pdd claude --bare -p "hi" --output-format json` with `inject_effort_opt_in: false`, `rate_limit_tier: "default_claude_max_20x"`, and `is_window_1_with_replaced_cache: true`. It returns `route: "leased"`, `auth_env_mode: "api_key"`, `gateway_env.ANTHROPIC_API_KEY: "<pddg_grant>"`, no `CLAUDE_CODE_OAUTH_TOKEN`, `gateway_env.CLAUDE_CODE_RATE_LIMIT_TIER: "default_claude_max_20x"`, `gateway_env.DISABLE_LOGOUT_COMMAND: "1"`, `mutate_json_stdout: false`, and `keep_heartbeat_alive: true`.

## Claude full-scope OAuth enrollment classification

### `classify_claude_enrollment`

Validates and classifies a Claude credential enrollment payload, accepting full-scope refreshable OAuth bundles alongside legacy `setup-token` payloads while refusing blank or missing tokens. **Full-scope OAuth enrollment preserves the refresh token, granted scopes, subscription type, and rate-limit tier so Claude seats renew cleanly and unlock native capabilities.**

Check these rules from top to bottom:

- Normalize `mode` by trimming and lowercasing. Accept `"full_oauth"` and `"setup_token"` (also accepting `"setup-token"` normalized to `"setup_token"`). Any other value says no with `{ "ok": false, "error": "invalid_mode" }`.
- Require a non-empty `access_token` after trimming; if missing, `null`, or blank, say no with `{ "ok": false, "error": "missing_access_token" }`.
- For `"full_oauth"`:
  - Require `has_refresh_token` to be `true`; if `false`, say no with `{ "ok": false, "error": "missing_refresh_token" }`.
  - Filter `scopes` (default `[]`) to trimmed non-empty strings preserving order without duplicates.
  - Normalize `subscription_type` and `rate_limit_tier` to trimmed non-empty string or `null`.
  - Return `{ "ok": true, "mode": "full_oauth", "inference_only": false, "has_refresh_token": true, "scopes": <normalized_scopes>, "subscription_type": <normalized_or_null>, "rate_limit_tier": <normalized_or_null> }`.
- For `"setup_token"`:
  - Return `{ "ok": true, "mode": "setup_token", "inference_only": true, "has_refresh_token": false, "scopes": ["user:inference"], "subscription_type": <normalized_or_null>, "rate_limit_tier": <normalized_or_null> }`.

It says no when:

- `mode` is not `full_oauth` or `setup_token` (`setup-token`) → `invalid_mode`
- `access_token` is missing, `null`, or blank after trimming → `missing_access_token`
- `mode` is `full_oauth` and `has_refresh_token` is `false` → `missing_refresh_token`

For example: enrolling with `mode: "full_oauth"`, a non-blank `access_token`, `has_refresh_token: true`, `scopes: ["user:inference", "user:profile", "user:mcp_servers"]`, `subscription_type: "max"`, and `rate_limit_tier: "default_claude_max_20x"` returns `ok: true`, `mode: "full_oauth"`, `inference_only: false`, `has_refresh_token: true`, and preserves all three scopes, `"max"`, and `"default_claude_max_20x"`.
