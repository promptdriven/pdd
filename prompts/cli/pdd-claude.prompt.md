# PDD Claude launcher

Launches the user's installed `claude` binary through the PDD Cloud gateway using a private per-session `--settings` file while keeping `~/.claude/settings.json`, `~/.claude.json`, and personal Claude credentials untouched.

Editing personal Claude config files breaks existing chats, plugins, and hooks, and passing gateway tokens on the command line leaks them into process listings. A private `0600` settings file that is unlinked first on exit isolates leased credentials and keeps personal Claude profiles intact.

**In short**
- Starts when a person runs `pdd claude` or `pdd-claude` in a terminal.
- Limits: runtime folders use mode `0700`, settings overlays use mode `0600` (unlinked immediately on exit), unpinned `-p` sequential runs may reuse a warm lease for up to `120` seconds, and detached `--bg` or `--background` runs are refused with exit `2`.
- When it says no: invalid arguments or settings JSON exit `2`, missing `claude` exits `127`, and the per-session settings file is always unlinked before exiting.

![Inputs, outputs and dependencies of cli/pdd-claude](../../.pdd/cards/cli/pdd-claude.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_pdd_claude_args` | `{ argv: text[], subcommand_mode: bool }` | [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig) | `invalid_args`, `detached_unsupported` | — |
| `build_claude_child_env` | `{ base_env, user_settings?, lease }` | `{ child_env, merged_settings }` | `invalid_settings` | — |
| `acquire_shared_claude_session` | `{ env, user_settings?, now?, cached_lease?, live_lease_ids?, selected_account_id?, revoked_account_ids?, allow_paid_credits? }` | [SeatLease](../../contracts/accounts.md#seatlease) | `unsafe_runtime_dir`, `symlink_refused`, `all_cooling`, `reauth_required` | `login-pool.lease_cloud_account`, `fs.lock`, `fs.read_shared_lease`, `fs.unlink`, `fs.write_shared_lease`, `fs.write` |
| `acquire_pinned_claude_session` | `{ env, preferred_account, user_settings?, allow_paid_credits? }` | [SeatLease](../../contracts/accounts.md#seatlease) | `unsafe_runtime_dir`, `symlink_refused`, `all_cooling`, `reauth_required` | `login-pool.lease_cloud_account`, `fs.write` |
| `logout_claude_runtime` | `{ env, shared_lease?, pinned_dirs? }` | `{ released_lease_ids: text[], removed_paths: text[], skipped_paths: text[] }` | — | `cloud.release_lease`, `fs.unlink` |
| `release_shared_claude_session` | `{ env, lease_id, settings_path?, cached_lease?, live_lease_ids?, print_mode?, now? }` | Lease ID sent for release or `null` | `unsafe_runtime_dir`, `symlink_refused` | `fs.lock`, `fs.read_shared_lease`, `fs.write_shared_lease`, `fs.unlink`, `cloud.release_lease` |
| `run_pdd_claude` | `{ argv: text[], cwd, env }` | `{ exit_code: int }` | `claude_not_found`, `invalid_settings` | `wrapper-native-parity.resolve_claude_launch_policy`, `login-pool.lease_cloud_account`, `secret-redaction.redactSecrets`, `process.spawn` |

## External ports

- `cloud.release_lease` — `{ lease_id }` → `{ ok: bool }`
- `fs.lock`
- `fs.read`
- `fs.read_shared_lease` — `{ provider }` → `{ value: SeatLease | null }`
- `fs.unlink` — `{ path }` → `{ ok: bool }`
- `fs.write`
- `fs.write_shared_lease` — `{ provider, value: SeatLease }` → `{ ok: bool }`
- `process.spawn`

## Dependencies

- [Wrapper native-parity launch and enrollment policies](wrapper-native-parity.prompt.md#resolve_claude_launch_policy)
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

Because `env` blocks in `~/.claude/settings.json` override process environment variables and repeated `--settings` flags do not merge, the launcher extracts any user `--settings` values, takes the final valid JSON object or settings file, merges PDD's gateway `env` resolved by `resolve_claude_launch_policy` (root-origin `ANTHROPIC_BASE_URL`, `CLAUDE_CODE_API_BASE_URL`, `CLAUDE_CODE_GB_BASE_URL`, `CLAUDE_CODE_ENDPOINT_SERVES_WEB_SEARCH="1"`, optional `CLAUDE_CODE_RATE_LIMIT_TIER`, optional `PDD_ACTIVE_SEAT` and `PDD_ACTIVE_ACCOUNT_OWNER` for statuslines, `DISABLE_LOGIN_COMMAND="1"`, `DISABLE_LOGOUT_COMMAND="1"`, `ANTHROPIC_API_KEY=<pddg_grant>` without `CLAUDE_CODE_OAUTH_TOKEN` on `--bare` or `CLAUDE_CODE_OAUTH_TOKEN=<pddg_grant>` with blank `ANTHROPIC_API_KEY` otherwise, empty `ANTHROPIC_AUTH_TOKEN` and `apiKeyHelper`, plus `"0"` Bedrock, Vertex, and Foundry flags, omitting `CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY` on OAuth sessions), writes it to a per-invocation `0600` file under `<runtimeDir>/sessions/`, and passes `--settings <path>` to `claude` instead of inline JSON on argv.

## Argument parsing, leasing, and execution

### `parse_pdd_claude_args`

**Splits leading PDD wrapper flags from the Claude argument list and refuses detached background flags before any Cloud call.**

It accepts leading `--account LABEL`, `--allow-credits`, `--no-credits`, and `--pdd-help` only before `--` or the first non-option token, forwarding `allow_paid_credits` on lease requests when specified. In `pdd claude` subcommand mode, it keeps the entire remainder verbatim after leading PDD flags. Local `--version`, `-v`, `--help`, `-h`, and offline subcommands (`mcp`, `plugin`, `doctor`, `update`, `agents`, `logs`, `accept-program`) pass straight through to stock `claude` without acquiring a Cloud lease unless a session-only flag (`--model`, `--effort`, `--autocompact`, `--cloud`, `--desktop`, `--rc`, `--allow-account-switch`) is present; `auth status` reports PDD seat status instead of personal login, following [Wrapper native-parity launch and enrollment policies](wrapper-native-parity.prompt.md#resolve_claude_launch_policy).

`logout` clears the PDD shared runtime lease and sweeps every user-owned non-symlink `pdd-claude-pin-*` directory under the Claude runtime root via `logout_claude_runtime`. `login`, `auth login`, and `setup-token` print enrollment guidance without touching personal credentials.

For example: `pdd claude --account team-a -- --resume` pins `team-a` and forwards `-- --resume`, while `pdd claude --bg` says no immediately with exit `2` because a detached Claude process exits the wrapper right away and revokes its leased session.

It says no when:

- `--account` is missing a valid label or a wrapper flag is malformed → `invalid_args`
- `--bg` or `--background` is passed → `detached_unsupported`

### `build_claude_child_env`

Builds the sanitized child process environment and merged per-session `--settings` object for a leased `claude` run. **Strips `PDD_*`, conflicting Anthropic auth/routing vars, GitHub tokens, proxy variables, and custom CA or TLS bypass variables case-insensitively from both the child process environment and any user `--settings` `env` block.**

Remove the following variables case-insensitively (UTF-8 safely) from both `child_env` and `merged_settings.env`:
- `PDD_*`, ambient Anthropic auth/routing variables (`CLAUDE_CODE_OAUTH_TOKEN`, `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, `ANTHROPIC_BASE_URL`, `CLAUDE_CODE_USE_BEDROCK`, `CLAUDE_CODE_USE_VERTEX`, `CLAUDE_CODE_USE_FOUNDRY`, `CLAUDE_CODE_GB_BASE_URL`, `CLAUDE_CODE_RATE_LIMIT_TIER`), and all `11` modern `v2.1.349` conflicting Claude Code variables listed in `resolve_claude_launch_policy`.
- GitHub tokens: `GH_TOKEN`, `GITHUB_TOKEN`, `GH_ENTERPRISE_TOKEN`.
- Proxy variables (both upper and lower case): `HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`, `NO_PROXY`, `FTP_PROXY`.
- Custom CA and TLS bypass variables: `NODE_EXTRA_CA_CERTS`, `SSL_CERT_FILE`, `SSL_CERT_DIR`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE`, `NODE_TLS_REJECT_UNAUTHORIZED`, `DENO_CERT`, `AWS_CA_BUNDLE`.

Preserve safe caller environment variables (such as `PATH`, `HOME`, `LANG`, `TERM`) and safe non-env user settings fields, then merge PDD's gateway `env` (`CLAUDE_CODE_OAUTH_TOKEN`, `ANTHROPIC_BASE_URL`, empty `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, and `apiKeyHelper`, plus `"0"` Bedrock, Vertex, and Foundry flags) into `merged_settings`.

It says no when:

- `user_settings` is not a valid JSON object → `invalid_settings`

For example: if `base_env` contains `GH_TOKEN`, `HTTPS_PROXY`, `http_proxy`, `NODE_EXTRA_CA_CERTS`, and `NODE_TLS_REJECT_UNAUTHORIZED`, and `user_settings.env` contains `GITHUB_TOKEN` and `SSL_CERT_FILE`, none of them appear in `child_env` or `merged_settings.env`.

### `acquire_shared_claude_session`

**An unpinned launch asks PDD Cloud for a fresh lease unless a live Claude wrapper still holds a usable shared lease.**

Unpinned runs share `v2/lease.json` under `<stateDir>/claude-runtime/pdd-claude-<uid>` or its configured runtime override. The parent Claude runtime lock protects both generations. During shared acquisition, the launcher sweeps dead legacy root files under `pdd-claude-<uid>/{pids,sessions,lease.json}` alongside `v2/` (removing dead legacy PID records, abandoned legacy session settings files, and legacy `lease.json` whenever no live legacy holder remains, while preserving files owned by any live legacy wrapper still running across an upgrade). Each current holder has a readable PID record (also recording `herdr_pane_id` when running inside a Herdr pane) and a separate sibling lock marker for the lifetime of that holder. This keeps the record readable while its lock is held, including on Windows. The runtime directories must be private and user-owned. Symlinked paths are refused before the launcher reads or changes the cache. When these effects are simulated, the injected snapshot supplies the UTC time as `now`, each verified holder's lease ID in `live_lease_ids`, the saved choice in `selected_account_id`, and known unusable account IDs in `revoked_account_ids`. A supplied `cached_lease` is a snapshot of the shared file. When omitted, the launcher reads the file through the shared-lease port. The cached lease's `selected_account_id` records the saved choice at the time of acquisition.

| What the launcher finds | What the next unpinned launch does |
|---|---|
| The PID sweep finds no live `pdd claude` or `pdd-claude` process holding the cached lease, AND the lease has no active clean-exit idle grace window (`idle_grace_until` is absent, `null`, or `<= now`). A recycled PID or a process holding an older lease is insufficient. | Removes the orphaned or grace-expired `lease.json` before requesting a fresh Cloud lease, even when its `expires_at` is still in the future. Sweeps abandoned session files (including dead legacy root files) and preserves settings for live sessions. |
| A live process holds the cached lease (or `idle_grace_until` is strictly after `now`), but the seat is known to have been removed, left, paused, replaced, or revoked. The same applies when saved state shows the Claude selection has changed since the lease was acquired, or the cached `account_id` has an unresolved local sign-in mark. | Unlinks the existing shared `lease.json` through `fs.unlink` before sending the fresh Cloud lease request. The old file stays absent if that request fails. A missing saved selection or a different saved preference that Cloud already fell back from does not by itself invalidate a live lease. |
| A live process holds the cached lease — or a clean unpinned `-p` exit stamped `idle_grace_until` strictly after `now` — and the seat is still usable. The lease has `auto_rotate: true`, a nonblank `lease_id` and gateway token, and strictly more than `5` minutes before expiry. | Reuses the shared lease without a new lease request (updating the shared lease via `fs.write_shared_lease` with `idle_grace_until` explicitly set to `null` whenever `idle_grace_until` was present so a later crash cannot masquerade as a clean grace exit), except that `--no-credits` requires a fresh request with `allow_paid_credits: false` when Cloud leased the cached seat as `paid_credits` in `billing_mode` or `funding.tier`. |
| The cache is missing, unreadable, or otherwise ineligible for reuse. | Requests a fresh Cloud lease using the existing selection and credits rules. If Cloud cannot lease a seat, the launch follows the existing error handling. |

For example, Priya closes her last Claude window abruptly and leaves behind a lease with `20` minutes remaining. Her next `pdd claude` asks Cloud for a fresh lease. If the first window is still running and its lease is usable, a second window can share it.

A fresh shared request uses the current seat selection and the existing Cloud rotation rules. Reuse relies on locally known seat state and existing heartbeat results. A transient service or list-fetch error alone does not establish revocation.

Cache invalidation leaves each live session's private settings in place. Window 1 keeps heartbeating its own `lease_id` even after Window 2 replaces `v2/lease.json`, while an older lease's heartbeat or exit never recreates the shared pointer or overwrites its replacement. When the last live holder exits normally, the launcher unlinks its cached lease and releases the Cloud lease. An explicit `--account LABEL` takes priority over a saved pin. A plain launch also uses a private pinned lease when the saved seat has a nonempty label, `state: "cooling"`, `auto_rotate: false`, and boolean `pinned_while_cooling: true`. Without that marker, a cooling seat uses normal ready-account selection. The private `0700` `pdd-claude-pin-*` folder is removed on exit when the pinned lease is released.

When a heartbeat moves the lease to a different account, the cached lease records the new account ID, label, ownership, and owner login. Missing seat details on the new account clear the old values. A heartbeat that keeps or omits the account ID preserves details that the reply omits or sets to `null`.

It says no when:

- the runtime folder is not user-owned or fails permission checks → `unsafe_runtime_dir`
- any runtime directory or target file is a symlink → `symlink_refused`
- every enrolled Claude seat is cooling → `all_cooling`
- the leased seat requires re-authentication → `reauth_required`

### `acquire_pinned_claude_session`

**A person who pins a label gets a fresh Cloud lease for that label in a private pinned runtime.** The request sets `preferred_label` to the requested label, `auto_rotate` to `false`, and `allow_cooling` to `true`, and returns the granted `SeatLease` with `pinned: true`. It keeps any explicit credits setting and uses the same safety and Cloud refusal rules as shared acquisition. The shared lease is untouched.

### `logout_claude_runtime`

Clears the shared Claude lease and sweeps every user-owned `pdd-claude-pin-*` directory under the Claude runtime root without touching personal `~/.claude` files. **Symlinks and foreign-owned pinned directories are always skipped.**

- If `shared_lease` has a non-empty `lease_id`, send a best-effort `cloud.release_lease` and unlink the shared `v2/lease.json` and legacy `lease.json`.
- For each entry in `pinned_dirs`: if `is_symlink` is `true` or `owned_by_user` is `false`, append its `path` to `skipped_paths` and do not release or unlink anything for it.
- For each user-owned, non-symlink `pdd-claude-pin-*` directory: release its `lease_id` via `cloud.release_lease` (when present), unlink its `lease.json`, every file in `session_files` (`sessions/*`), and the pinned directory `path` itself, recording removed paths in `removed_paths` and released IDs in `released_lease_ids`.

For example: `pdd claude logout` finds two user-owned `pdd-claude-pin-*` directories plus one symlinked directory and one foreign-owned directory. It releases and removes only the two user-owned pinned directories and reports the other two in `skipped_paths`.

### `release_shared_claude_session`

**Each exiting wrapper in the current runtime always unlinks its private `0600` settings file first before dropping its PID reference.** When `settings_path` is provided, call `fs.unlink` with `{ path: settings_path }` first before checking live holders or updating the shared lease. If another holder of the same lease remains, the launcher returns `null` and keeps that lease. When the last holder exits cleanly from an unpinned `-p`/`--print` run (`print_mode: true`), the shared cache still holds that holder's `lease_id`, and `expires_at` is strictly more than `5` minutes after `now`, the launcher keeps the shared lease warm for a bounded `120`-second grace window by updating the shared lease with `idle_grace_until` set to `now + 120` seconds (via `fs.write_shared_lease`) and returns `null` without calling `cloud.release_lease` — while still having unlinked its per-session `0600` settings file first. For all other last-holder exits (interactive sessions with `print_mode` false or omitted, signal interrupts, expiring leases, or when the cache already holds a different lease), the launcher sends a best-effort release request for that holder's Cloud lease ID and returns that ID even if the cache already holds a different lease, unlinking the shared cache only when its lease ID matches the exiting holder's lease ID. For example, when `fixture-lease-a` exits interactively after `fixture-lease-b` took over the cache, Cloud receives a release for `fixture-lease-a` and `fixture-lease-b` stays available to its live holders. The same safe-path rules apply.

### `run_pdd_claude`

**Runs the full `pdd-claude` or `pdd claude` lifecycle with isolated settings, heartbeat, optional JSON effort provenance, and guaranteed cleanup.**

After acquiring a lease, if the server returned `preferred_unavailable_fallback` (`{ label, reason }`) or a `paid_credits` lease (`billing_mode` or `funding.tier`), it writes a redacted one-line notice to `stderr`. It always unlinks the per-session `0600` settings file first on exit or signal before releasing locks or returning. It strips `PDD_*`, ambient Anthropic auth/routing variables, all `11` modern `v2.1.349` conflicting variables listed in `resolve_claude_launch_policy`, `GH_TOKEN`, `GITHUB_TOKEN`, `GH_ENTERPRISE_TOKEN`, proxy variables (`HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`, `NO_PROXY`, `FTP_PROXY` case-insensitively), and custom CA or TLS bypass variables (`NODE_EXTRA_CA_CERTS`, `SSL_CERT_FILE`, `SSL_CERT_DIR`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE`, `NODE_TLS_REJECT_UNAUTHORIZED`, `DENO_CERT`, `AWS_CA_BUNDLE`) from both the child environment and merged user `--settings` `env`, and redacts secrets from every error line.

When `PDD_CLAUDE_AUTO_FAIL_OPEN=1` is set and no `--account` pin was requested, it falls back to stock `claude` (stripping `PDD_*`) only on transient or unavailable lease errors, never on security, validation, or `reauth_required` errors.

By default, `--output-format json` stdout is passed through byte-for-byte without mutation (`mutate_json_stdout: false`) so stock JSON and TTY callers see native output. Only when effort-provenance injection is explicitly opted in (`inject_effort_opt_in: true`) on a print run (`-p`/`--print`) with `--output-format json`, effort requested via `--effort`, `CLAUDE_CODE_EFFORT_LEVEL`, or explicit `--settings` `effortLevel`, and stdout being a single valid JSON object without `pdd_effort`, does the launcher insert top-level `pdd_effort: { requested_effort, source }` (`"flag"`, `"environment"`, or `"settings"`), releasing session files before printing.

Whenever the spawned `claude` process runs and exits non-zero (with no spawn error and no interrupting signal) and any leading-only PDD wrapper flag (`--account`, `--account=*`, `--allow-credits`, `--no-credits`, or `--pdd-help`) appeared in the forwarded arguments before `--`, write a single-line hint to `stderr` for the first such flag: `Hint: put <flag> right after pdd claude, before claude flags.` (showing `--account <label>` for `--account` or `--account=*` without echoing the supplied value). Do not print the hint when `claude` exits `0`, fails to spawn, is interrupted by a signal, or when the wrapper flag was leading or appeared after `--`.

For example: running `pdd claude --settings '{bad'` says no with `invalid_settings` and exit `2` before spawning `claude`, and running when `claude` is absent on `PATH` returns exit `127`.

It says no when:

- stock `claude` cannot be found on `PATH` (`ENOENT`) → `claude_not_found` (exit `127`)
- an explicit user `--settings` argument has invalid JSON or cannot be read → `invalid_settings` (exit `2`)

## Reopen a Claude conversation in Herdr

**An interactive persistent Claude pane started through PDD offers Herdr the command to resume its conversation through PDD, while non-interactive or ephemeral runs never inject Herdr hooks or report to Herdr.** When `-p`, `--print`, `--print=true`, combined short print flags (such as `-pc`, `-cp`, or `-pnjob=nightly`, excluding subcommand attached values such as `mcp add -sproject`, and preserving subsequent flags after optional-value cluster tails like `-cd --print` or `-cr -p`), `--input-format`, `--output-format`, `--no-session-persistence` (except literal `--no-session-persistence=false`), `--bare`, or `--bare=true` is passed before `--`, the launcher omits the Herdr `SessionStart` hook from the private settings overlay, omits `herdr_pane_id` from `pids/<pid>` / pinned `lease.json` so ephemeral children never hijack `pdd accounts whoami`'s `current_pane`, strips Herdr reporting environment variables (`HERDR_PDD_WRAPPER`, `HERDR_PDD_WRAPPER_PID`, `HERDR_ENV`, `HERDR_SOCKET_PATH`, case-insensitively on Windows, preserving `HERDR_PANE_ID` passively for `whoami`) from non-interactive child and fallback passthrough environments so descendants cannot re-arm Herdr reporting, and sends zero `pane.report_agent_session` RPCs (even when `--resume` or `-r` is also present), preventing ephemeral subagents from spamming or clobbering a parent Herdr pane. Otherwise, with a Herdr pane environment, the launcher sets `HERDR_PDD_WRAPPER=claude`, an explicit `--resume <id>`, `--resume=<id>`, `-r <id>`, or `-r=<id>` supplies the conversation at launch, and a new or changed conversation supplies its ID through a `SessionStart` hook in the private settings overlay while preserving existing hook entries and personal settings. The report uses the [Herdr resume socket](herdr-resume-socket.prompt.md#a-pane-is-ready-to-restore).
