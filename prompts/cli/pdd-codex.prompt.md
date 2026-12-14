# PDD Codex launcher

Launches the user's installed `codex` binary through the PDD Cloud gateway without modifying stock `codex` or `~/.codex/auth.json`.

Sharing Codex seats across a team must never overwrite personal sign-in files or abandon a run when one seat hits a quota limit. An isolated runtime folder with PID reference counting, safe seat notices, and bounded failover keeps personal credentials untouched and non-interactive runs dependable.

**In short**
- Starts when a person or script runs `pdd codex` or `pdd-codex`.
- Limits: runtime folders use mode `0700`, shared lease reuse requires more than `5` minutes left, stale locks recover after `30` seconds, and unpinned `exec` retries up to `3` fresh leases (replaying up to `4 MiB` of piped stdin).
- When it says no: invalid arguments exit `2`, missing `codex` exits `127`, and exhausted or pinned `exec` failures print one redacted `pdd-codex: [<code>] <message>` line to `stderr`.

![Inputs, outputs and dependencies of cli/pdd-codex](pdd-codex.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_pdd_codex_args` | `{ argv: text[], subcommand_mode: bool }` | [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig) | `invalid_args` | — |
| `resolve_wrapper_flag_hint` | `{ tool: text, argv: text[], exit_code: int, subcommand_mode?: bool }` | `{ hint: text \| null }` | — | — |
| `acquire_shared_runtime_session` | `{ env, cwd, skip_account_ids?, force_fresh? }` | [SeatLease](../../contracts/accounts.md#seatlease) | `unsafe_runtime_dir`, `symlink_refused`, `all_cooling`, `reauth_required` | `login-pool.lease_cloud_account`, `login-pool.materialize_local_codex_auth`, `fs.lock` |
| `read_live_codex_runtime_leases` | `{ env }` | `{ leases: SeatLease[] }` | — | `fs.read` |
| `run_pdd_codex` | `{ argv: text[], cwd, env, is_tty: bool }` | `{ exit_code: int }` | `codex_not_found`, `invalid_args` | `codex-seat-visibility.resolveCodexSeatNotice`, `login-pool.lease_cloud_account`, `secret-redaction.redactSecrets`, `process.spawn` |

## External ports

- `fs.lock`
- `fs.read`
- `process.spawn`

## Dependencies

- [Codex active seat visibility](codex-seat-visibility.prompt.md)
- [Cloud accounts and login pool](login-pool.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)
- [SeatLease](../../contracts/accounts.md#seatlease)
- [SeatVisibilityReport](../../contracts/accounts.md#seatvisibilityreport)
- [LeaseRequest](../../contracts/accounts.md#leaserequest)
- [LeaseResponse](../../contracts/accounts.md#leaseresponse)

</details>

## One Codex session with Alex

Alex runs `pdd codex` in `~/work/api`. The launcher parses his arguments, acquires or joins the user-owned `0700` shared runtime folder under `<stateDir>/codex-runtime/pdd-codex-<uid>`, and links `<runtime>/config.toml` to `~/.codex/config.toml` without touching `~/.codex/auth.json`. It asks `resolveCodexSeatNotice` for the startup notice and writes `pdd-codex: using PDD Cloud seat "cx4" (owner, auto-rotate on)` to `stderr`. Next it strips `PDD_*` and ambient OpenAI or Codex tokens from the child environment, sets `CODEX_HOME=<runtimeDir>` and `CODEX_CONNECTORS_TOKEN`, and runs stock `codex` with a jittered background heartbeat. When Alex exits, because no other live PID remains, the launcher unlinks `<runtime>/auth.json` and `lease.json`, stops any runtime app-server daemon, normalizes saved runtime paths back to `~/.codex`, and releases the Cloud lease.

## Arguments, sessions, and live leases

### `parse_pdd_codex_args`

**Separates leading PDD wrapper flags from Codex arguments and routes local offline commands without acquiring a Cloud lease.**

It accepts leading `--account LABEL`, `--allow-credits`, `--no-credits`, and `--pdd-help` only before the first non-option token or `--`, forwarding `allow_paid_credits` on lease requests when specified. In `pdd codex` subcommand mode, it keeps the entire remainder verbatim after leading PDD flags, including `--`.

- Local `--version`, `-V`, `--help`, `-h`, `help`, `completion`, and bare `mcp` pass straight to stock `codex` without a Cloud lease.
- `logout` revokes and clears only the PDD shared runtime lease without touching `~/.codex/auth.json`. `login` prints enrollment guidance without touching `~/.codex/auth.json`.
- Offline-safe local subcommands (`mcp add|remove|list|get`, `features`, `apply`, `archive`, `delete`) run in a temporary directory symlinked to `~/.codex/config.toml` with writeback normalization.

For example: `pdd codex --account -bad` says no with `invalid_args` and exit `2` because labels starting with `-` or blank labels are disallowed.

It says no when:

- `--account` has a blank or dash-prefixed label, or a leading wrapper flag is malformed → `invalid_args`

### `resolve_wrapper_flag_hint`

**Returns a single-line flag-ordering hint only when the wrapped tool exits non-zero and a PDD wrapper flag appeared in forwarded arguments before `--`.**

Given `tool` (`"codex"`, `"claude"`, or `"agy"`), the raw wrapper `argv`, the wrapped process `exit_code`, and optional `subcommand_mode` (default `true`), it parses leading PDD wrapper flags (`--account LABEL`, `--account=LABEL`, `--allow-credits`, `--no-credits`, `--pdd-help`) until `--` or the first non-wrapper token.

- If `exit_code` is `0`, return `{ "hint": null }`.
- If leading parsing stopped at `--` (whether `--` stays in forwarded arguments in subcommand mode or is consumed after leading flags in standalone mode), every remaining token is after `--`, so return `{ "hint": null }`.
- Otherwise, scan the forwarded arguments in order and stop at `--`. On the first token matching `--account`, `--account=*` (prefix `--account=`), `--allow-credits`, `--no-credits`, or `--pdd-help`, map `--account` or `--account=*` to `--account <label>` (never echoing the supplied value so secrets cannot leak) and keep `--allow-credits`, `--no-credits`, or `--pdd-help` verbatim. Return `{ "hint": "Hint: put <flag> right after pdd <tool>, before <tool> flags." }`.
- If no PDD wrapper flag appears before `--` (including when all PDD flags were already parsed in leading position, or when a token only shares a prefix such as `--account-id`), return `{ "hint": null }`.

For example: for `tool: "codex"`, `argv: ["--dangerously-bypass-approvals-and-sandbox", "--account", "team-a"]`, and `exit_code: 2`, it returns `{ "hint": "Hint: put --account <label> right after pdd codex, before codex flags." }`; for `exit_code: 0` or `argv: ["--", "--account", "team-a"]`, it returns `{ "hint": null }`.

### `acquire_shared_runtime_session`

Acquires or reuses a PID-ref-counted `0700` shared runtime folder under `<stateDir>/codex-runtime/pdd-codex-<uid>` (never `/tmp`), or creates an isolated pinned folder.

For unpinned launches, an atomic lock directory serializes access with dead-owner and `30`-second stale recovery. It ensures baseline `~/.codex` folders exist, mirrors safe entries, and atomically symlinks `<runtime>/config.toml` to `~/.codex/config.toml`. **It reuses an existing `auto_rotate: true` lease only while another live PID exists in `pids/`, more than `5` minutes remain, and the lease is neither invalidated nor `reauth_required`.** When the last live PID exits, it unlinks `<runtime>/auth.json` and `lease.json`, stops any runtime app-server daemon, and releases the Cloud lease.

Pinned launches (`--account LABEL`, or an unpinned launch when `accounts-state.json` records `state: "cooling"`, `auto_rotate: false`, boolean `pinned_while_cooling: true`, and a non-empty label) run in an isolated `0700` `pdd-codex-pin-*` folder with `auto_rotate: false` and `allow_cooling: true` that is revoked and removed on exit. An explicit `--account LABEL` always wins over a saved pin, and a cooling seat without boolean `pinned_while_cooling: true` uses normal ready-account selection.

For example: if one terminal already holds a shared lease with `22` minutes left, a second unpinned `pdd codex` reuses that lease; if only `3` minutes remain, it acquires a fresh lease instead.

It says no when:

- the runtime folder is foreign-owned or fails permission checks → `unsafe_runtime_dir`
- an unsafe symlink is found in the runtime folder → `symlink_refused`
- every enrolled Codex seat is cooling → `all_cooling`
- the leased seat requires re-authentication → `reauth_required`

### `read_live_codex_runtime_leases`

Inspects shared and pinned `lease.json` files strictly read-only and returns every currently live Codex seat lease.

**It never creates directories, acquires locks, follows symlinks, or opens `auth.json`.**

## Running Codex, fail-open, and bounded failover

### `run_pdd_codex`

**Orchestrates argument parsing, leasing, startup seat visibility, gateway routing, heartbeat, non-interactive `exec` failover, and guaranteed cleanup even on `SIGINT`, `SIGTERM`, or `SIGHUP`.**

After acquiring a lease, if the server returned `preferred_unavailable_fallback` (`{ label, reason }`), it writes a redacted one-line rotation notice to `stderr`; if the lease uses `paid_credits` (`billing_mode` or `funding.tier`), it writes a redacted one-line extra-credits notice to `stderr`; and it calls `resolveCodexSeatNotice` and writes its redacted single line to `stderr` when `shouldPrint` is `true`. It strips `PDD_*` and ambient OpenAI or Codex tokens from the child environment, sets `CODEX_HOME=<runtimeDir>`, passes the revocable `pddg_*` grant via `CODEX_CONNECTORS_TOKEN`, passes verified gateway, mirror, and subshell-exclude `-c` flags, normalizes saved runtime paths back to `~/.codex` on exit, and runs a jittered background heartbeat that invalidates the lease on HTTP `401`, `403`, or `404`. `~/.codex/auth.json` is never modified.

- Auto fail-open: when `PDD_CODEX_AUTO_FAIL_OPEN=1` is set and no `--account` pin was requested, strip all `PDD_*` variables and fall back to stock `codex` only on transient or unavailable lease errors (network, timeout, `all_cooling`, `not_enrolled`, `offline`, `5xx`), never on security, validation, or reauth errors (`symlink_refused`, `unsafe_runtime_dir`, `invalid_lease`, `reauth_required`).
- Non-interactive `exec` or `e` failover: stream stdout and stderr live, and classify non-zero seat failures in exact priority order:

| # | Failure class | Action when unpinned and zero user output was emitted |
|---|---|---|
| 1 | `workspace_out_of_credits` | Evict dead cached lease, report usage, retry fresh lease |
| 2 | `shared_account_inactive` | Evict dead cached lease, retry fresh lease |
| 3 | `workspace_routing_failed` | Evict dead cached lease, retry fresh lease |
| 4 | `quota_exhausted` | Evict dead cached lease, report usage, retry fresh lease |
| 5 | `auth_failure` | Evict dead cached lease, retry fresh lease |

When unpinned with zero user output produced, retry up to `3` fresh leases using `skip_account_ids` and replaying piped non-TTY stdin up to `4 MiB`. When pinned, once any user output has been emitted, or after retries run out, write one redacted `pdd-codex: [<code>] <message>` line to `stderr`.

Whenever the spawned `codex` process runs and exits non-zero (with no spawn error and no interrupting signal), if `resolve_wrapper_flag_hint` returns a hint for `"codex"`, write that single line to `stderr` (`Hint: put <flag> right after pdd codex, before codex flags.`). Never print the hint when `codex` exits `0`, fails to spawn, is interrupted by a signal, or when the wrapper flag was leading or after `--`.

For example: if an unpinned `pdd codex exec` receives `quota_exhausted` before printing any output, it evicts that seat, retries with a second seat replaying the `2 KiB` piped prompt, and succeeds without user intervention.

It says no when:

- stock `codex` is not found on `PATH` (`ENOENT`) → `codex_not_found` (exit `127`)
- wrapper arguments fail validation → `invalid_args` (exit `2`)
