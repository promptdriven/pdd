# PDD Claude launcher

Launches the user's installed `claude` binary through the PDD Cloud gateway using a private per-session `--settings` file while keeping `~/.claude/settings.json`, `~/.claude.json`, and personal Claude credentials untouched.

Editing personal Claude config files breaks existing chats, plugins, and hooks, and passing gateway tokens on the command line leaks them into process listings. A private `0600` settings file that is unlinked first on exit isolates leased credentials and keeps personal Claude profiles intact.

**In short**
- Starts when a person runs `pdd claude` or `pdd-claude` in a terminal.
- Limits: runtime folders use mode `0700`, settings overlays use mode `0600`, and detached `--bg` or `--background` runs are refused with exit `2`.
- When it says no: invalid arguments or settings JSON exit `2`, missing `claude` exits `127`, and the per-session settings file is always unlinked before exiting.

![Inputs, outputs and dependencies of cli/pdd-claude](pdd-claude.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_pdd_claude_args` | `{ argv: text[], subcommand_mode: bool }` | [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig) | `invalid_args`, `detached_unsupported` | — |
| `acquire_shared_claude_session` | `{ env, user_settings? }` | [SeatLease](../../contracts/accounts.md#seatlease) | `unsafe_runtime_dir`, `symlink_refused`, `all_cooling`, `reauth_required` | `login-pool.lease_cloud_account`, `fs.lock`, `fs.write` |
| `run_pdd_claude` | `{ argv: text[], cwd, env }` | `{ exit_code: int }` | `claude_not_found`, `invalid_settings` | `login-pool.lease_cloud_account`, `secret-redaction.redactSecrets`, `process.spawn` |

## External ports

- `fs.lock`
- `fs.write`
- `process.spawn`

## Dependencies

- [Cloud accounts and login pool](login-pool.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)
- [SeatLease](../../contracts/accounts.md#seatlease)
- [LeaseRequest](../../contracts/accounts.md#leaserequest)
- [LeaseResponse](../../contracts/accounts.md#leaseresponse)

</details>

## One Claude session with Priya

Priya runs `pdd claude --effort high` in her project folder. The launcher parses her arguments, leaves `CLAUDE_CONFIG_DIR` untouched so her `--resume` chats, skills, hooks, `CLAUDE.md`, MCP servers, and `--chrome` work as usual, and joins the shared `0700` runtime folder for her user ID. It writes a private `0600` settings overlay merging the PDD Cloud gateway token and base URL, strips `PDD_*` and ambient Anthropic tokens from the child environment, and starts stock `claude` with `--settings <path>`. While she works, a jittered heartbeat keeps the Cloud lease alive. When she exits, the launcher unlinks the `0600` settings file first, drops her PID reference, and releases the Cloud lease because no other live session remains.

## Keeping personal Claude settings untouched

**This launcher never edits `~/.claude/settings.json` or `~/.claude.json`, and never sets `CLAUDE_CODE_SUBPROCESS_ENV_SCRUB=1` because that flag disables Claude permission modes.**

If legacy PDD gateway residue is found in `~/.claude/settings.json`, the launcher cleans only that PDD residue via `restoreLocalClaudeGatewayConfig` without touching user-managed settings.

Because `env` blocks in `~/.claude/settings.json` override process environment variables and repeated `--settings` flags do not merge, the launcher extracts any user `--settings` values, takes the final valid JSON object or settings file, merges PDD's gateway `env` (`CLAUDE_CODE_OAUTH_TOKEN`, `ANTHROPIC_BASE_URL`, empty `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, and `apiKeyHelper`, plus `"0"` Bedrock, Vertex, and Foundry flags), writes it to a per-invocation `0600` file under `<runtimeDir>/sessions/`, and passes `--settings <path>` to `claude` instead of inline JSON on argv.

## Argument parsing, leasing, and execution

### `parse_pdd_claude_args`

**Splits leading PDD wrapper flags from the Claude argument list and refuses detached background flags before any Cloud call.**

It accepts leading `--account LABEL`, `--allow-credits`, `--no-credits`, and `--pdd-help` only before `--` or the first non-option token, forwarding `allow_paid_credits` on lease requests when specified. In `pdd claude` subcommand mode, it keeps the entire remainder verbatim after leading PDD flags. Local `--version`, `-v`, `--help`, `-h`, and offline subcommands (`mcp`, `plugin`, `doctor`, `update`, `agents`, `logs`, `auth status`) pass straight through to stock `claude` without acquiring a Cloud lease.

`logout` clears only the PDD shared runtime lease. `login`, `auth login`, and `setup-token` print enrollment guidance without touching personal credentials.

For example: `pdd claude --account team-a -- --resume` pins `team-a` and forwards `-- --resume`, while `pdd claude --bg` says no immediately with exit `2` because a detached Claude process exits the wrapper right away and revokes its leased session.

It says no when:

- `--account` is missing a valid label or a wrapper flag is malformed → `invalid_args`
- `--bg` or `--background` is passed → `detached_unsupported`

### `acquire_shared_claude_session`

**Acquires or reuses a user-owned `0700` runtime lease folder with PID reference counting, or creates an isolated pinned folder for `--account LABEL`.**

Unpinned runs share `<stateDir>/claude-runtime/pdd-claude-<uid>`, checked for symlinks and guarded by an atomic directory lock with `pids/<pid>` reference counting and a jittered background heartbeat. When the last live PID exits, the launcher unlinks `lease.json` and releases the Cloud lease. Pinned `--account LABEL` runs use an isolated `0700` `pdd-claude-pin-*` folder with `auto_rotate: false` that is revoked and removed on exit.

For example: if Priya starts a second unpinned `pdd claude` while the first is still open, both share `pdd-claude-<uid>` and the Cloud lease stays active until both exit.

It says no when:

- the runtime folder is not user-owned or fails permission checks → `unsafe_runtime_dir`
- any runtime directory or target file is a symlink → `symlink_refused`
- every enrolled Claude seat is cooling → `all_cooling`
- the leased seat requires re-authentication → `reauth_required`

### `run_pdd_claude`

**Runs the full `pdd-claude` or `pdd claude` lifecycle with isolated settings, heartbeat, optional JSON effort provenance, and guaranteed cleanup.**

After acquiring a lease, if the server returned `preferred_unavailable_fallback` (`{ label, reason }`) or a `paid_credits` lease (`billing_mode` or `funding.tier`), it writes a redacted one-line notice to `stderr`. It always unlinks the per-session `0600` settings file first on exit or signal before releasing locks or returning. It strips `PDD_*` and ambient Anthropic auth or routing variables from the child environment and redacts secrets from every error line.

When `PDD_CLAUDE_AUTO_FAIL_OPEN=1` is set and no `--account` pin was requested, it falls back to stock `claude` (stripping `PDD_*`) only on transient or unavailable lease errors, never on security, validation, or `reauth_required` errors.

For foreground runs whose final `--output-format` is `json` (unless `PDD_CLAUDE_PRESERVE_JSON=1` is set), if effort was requested via `--effort`, `CLAUDE_CODE_EFFORT_LEVEL`, or explicit `--settings` `effortLevel`, and stdout is a single valid JSON object without `pdd_effort`, the launcher inserts top-level `pdd_effort: { requested_effort, source }` (`"flag"`, `"environment"`, or `"settings"`), releases session files before printing, and leaves all other bytes, stderr, and exit status unchanged.

For example: running `pdd claude --settings '{bad'` says no with `invalid_settings` and exit `2` before spawning `claude`, and running when `claude` is absent on `PATH` returns exit `127`.

It says no when:

- stock `claude` cannot be found on `PATH` (`ENOENT`) → `claude_not_found` (exit `127`)
- an explicit user `--settings` argument has invalid JSON or cannot be read → `invalid_settings` (exit `2`)
