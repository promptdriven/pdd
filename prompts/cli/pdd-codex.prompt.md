# PDD Codex launcher

Launches the user's installed `codex` binary through the PDD Cloud gateway without modifying stock `codex` or `~/.codex/auth.json`.

Sharing Codex seats across a team must never overwrite personal sign-in files or abandon a run when one seat hits a quota limit. An isolated runtime folder with PID reference counting, safe seat notices, and bounded failover keeps personal credentials untouched and non-interactive runs dependable.

**In short**
- Starts when a person or script runs `pdd codex` or `pdd-codex`.
- Limits: runtime folders use mode `0700`, shared lease reuse requires more than `5` minutes left, stale locks recover after `30` seconds, and unpinned `exec` retries up to `3` fresh leases (replaying up to `4 MiB` of piped stdin).
- When it says no: invalid arguments exit `2`, missing `codex` exits `127`, and exhausted or pinned `exec` failures print one redacted `pdd-codex: [<code>] <message>` line to `stderr`.

![Inputs, outputs and dependencies of cli/pdd-codex](../../.pdd/cards/cli/pdd-codex.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_pdd_codex_args` | `{ argv: text[], subcommand_mode: bool }` | [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig) | `invalid_args` | — |
| `resolve_wrapper_flag_hint` | `{ tool: text, argv: text[], exit_code: int, subcommand_mode?: bool }` | `{ hint: text \| null }` | — | — |
| `acquire_shared_runtime_session` | `{ env, cwd, skip_account_ids?, force_fresh?, now?, cached_lease?, live_lease_ids?, selected_account_id?, revoked_account_ids?, allow_paid_credits? }` | [SeatLease](../../contracts/accounts.md#seatlease) | `unsafe_runtime_dir`, `symlink_refused`, `all_cooling`, `reauth_required` | `login-pool.lease_cloud_account`, `login-pool.materialize_local_codex_auth`, `fs.lock`, `fs.read_shared_lease`, `fs.unlink`, `fs.write_shared_lease`, `fs.write` |
| `release_shared_runtime_session` | `{ env, lease_id, cached_lease?, live_lease_ids? }` | Lease ID sent for release or `null` | `unsafe_runtime_dir`, `symlink_refused` | `fs.lock`, `fs.read_shared_lease`, `fs.unlink`, `cloud.release_lease` |
| `read_live_codex_runtime_leases` | `{ env }` | `{ leases: SeatLease[] }` | — | `fs.read` |
| `run_pdd_codex` | `{ argv: text[], cwd, env, is_tty: bool }` | `{ exit_code: int }` | `codex_not_found`, `invalid_args` | `codex-rollout-paths.apply_codex_rollout_path_repairs`, `codex-seat-visibility.resolveCodexSeatNotice`, `wrapper-native-parity.resolve_codex_launch_policy`, `login-pool.lease_cloud_account`, `secret-redaction.redactSecrets`, `process.spawn` |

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

- [Codex rollout path normalization](codex-rollout-paths.prompt.md)
- [Codex active seat visibility](codex-seat-visibility.prompt.md)
- [Wrapper native-parity launch and enrollment policies](wrapper-native-parity.prompt.md#resolve_codex_launch_policy)
- [Cloud accounts and login pool](login-pool.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)
- [SeatLease](../../contracts/accounts.md#seatlease)
- [SeatVisibilityReport](../../contracts/accounts.md#seatvisibilityreport)
- [LeaseRequest](../../contracts/accounts.md#leaserequest)
- [LeaseResponse](../../contracts/accounts.md#leaseresponse)

</details>

## One Codex session with Alex

Alex runs `pdd codex` in `~/work/api`. The launcher parses his arguments, acquires or joins the user-owned `0700` shared runtime folder under `<stateDir>/codex-runtime/pdd-codex-<uid>`, and links `<runtime>/config.toml` to `~/.codex/config.toml` without touching `~/.codex/auth.json`. It asks `resolveCodexSeatNotice` for the startup notice and writes `pdd-codex: using PDD Cloud seat "cx4" (owner, auto-rotate on)` to `stderr`. Before spawning `codex`, it calls `apply_codex_rollout_path_repairs` on `~/.codex/state_*.sqlite` so pre-existing or `SIGKILL`-orphaned temporary pane paths resolve to `~/.codex` before `pdd codex resume --all` reads the index. Next it strips `PDD_*` and ambient OpenAI or Codex tokens from the child environment, sets `CODEX_HOME=<runtimeDir>` and `CODEX_CONNECTORS_TOKEN`, and runs stock `codex` with a jittered background heartbeat. When Alex exits (normally or on `SIGINT`, `SIGTERM`, or `SIGHUP`), the launcher writes back file-level `config.toml` changes, runs `apply_codex_rollout_path_repairs` after stopping any runtime app-server daemon and before deleting any temporary `pane-*` home (even if sibling panes still use the shared `pdd-codex-<uid>` folder), and — when no other live PID remains — unlinks `<runtime>/auth.json` and `lease.json` and releases the Cloud lease.

## Arguments, sessions, and live leases

### `parse_pdd_codex_args`

**Separates leading PDD wrapper flags from Codex arguments and routes local offline commands without acquiring a Cloud lease.**

It accepts leading `--account LABEL`, `--allow-credits`, `--no-credits`, and `--pdd-help` only before the first non-option token or `--`, forwarding `allow_paid_credits` on lease requests when specified. In `pdd codex` subcommand mode, it keeps the entire remainder verbatim after leading PDD flags, including `--`.

- Local `--version`, `-V`, `--help`, `-h`, `help`, `completion`, `update`, `sandbox`, `app`, and bare `mcp` pass straight to stock `codex` without a Cloud lease.
- `logout` revokes and clears only the PDD shared runtime lease without touching `~/.codex/auth.json`. `login` prints enrollment guidance without touching `~/.codex/auth.json`.
- Offline-safe local subcommands (`mcp add|remove|list|get`, `plugin marketplace`, `features`, `apply`, `a`, `archive`, `unarchive`, `delete`, `migrate-rollouts`, `migrate-nfs-db`) run in a temporary directory mirrored to `~/.codex/config.toml` with comment-preserving writeback normalization.
- Modern `0.178.0` flags and subcommands (`--cloud`, `--env`, `-C=dir`, `-m=model`, `remote-control`, `plugin`, and `review` routed as `leased_exec`) follow [Wrapper native-parity launch and enrollment policies](wrapper-native-parity.prompt.md#resolve_codex_launch_policy).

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

**An unpinned launch asks PDD Cloud for a fresh lease unless another live Codex wrapper still holds a usable shared lease.** For unpinned launches, an atomic lock directory serializes access with dead-owner and `30`-second stale recovery. It ensures baseline `~/.codex` folders exist, mirrors safe entries, and atomically symlinks `<runtime>/config.toml` to `~/.codex/config.toml`. Each holder writes a PID record under `pids/` that records the `lease_id` it holds, and every newly written shared `lease.json` records `selected_account_id` from the saved Codex selection at acquisition time. Runtime directories and target files must be private and user-owned; symlinks are refused before reading or changing the cache. When these effects are simulated, the injected snapshot supplies the UTC time as `now`, each verified sibling holder's lease ID in `live_lease_ids`, the saved Codex choice in `selected_account_id`, and known unusable account IDs in `revoked_account_ids`. A supplied `cached_lease` is a snapshot of the shared file; when omitted, the launcher reads the file through `fs.read_shared_lease`.

| What the launcher finds | What the next unpinned launch does |
|---|---|
| No other live `pdd codex` or `pdd-codex` holder holds the cached `lease_id`, or `force_fresh` is `true`. A sibling holding a different `lease_id` is insufficient. | Unlinks the stale shared `lease.json` through `fs.unlink` (and clears `auth.json` when no live sibling remains or `force_fresh` is set) before requesting a fresh Cloud lease, even when expiry is still in the future. |
| A live sibling holds the cached lease, but the lease is marked `invalidated`, the seat is in `skip_account_ids` or known to have been paused, left, removed, or revoked, saved state shows the Codex selection changed since acquisition, or the cached `account_id` has an unresolved local sign-in mark. | Unlinks the stale shared `lease.json` through `fs.unlink` before requesting a fresh Cloud lease, while preserving `auth.json` for a running sibling until the fresh lease atomically replaces it. The old `lease.json` stays absent if the fresh request fails. A missing saved selection or a saved preference that Cloud already fell back from does not by itself invalidate a live lease. |
| A live sibling holds the cached lease and the seat is still usable. The lease has `auto_rotate: true`, a nonblank `lease_id` and `pddg_` gateway grant, and strictly more than `5` minutes before expiry. | Reuses the shared lease without a new lease request, except that `--no-credits` requires a fresh request with `allow_paid_credits: false` when Cloud leased the cached seat as `paid_credits` in `billing_mode` or `funding.tier`. |
| The cache is missing, unreadable, or otherwise ineligible for reuse. | Requests a fresh Cloud lease using the current selection and credits rules, writes `auth.json` and `lease.json` atomically through `fs.write_shared_lease`, and records the holder PID with the new `lease_id`. |

Reuse relies on locally known seat state and existing heartbeat results. Pinned launches (`--account LABEL`, or an unpinned launch when `accounts-state.json` records `state: "cooling"`, `auto_rotate: false`, boolean `pinned_while_cooling: true`, and a non-empty label) run in an isolated `0700` `pdd-codex-pin-*` folder with `auto_rotate: false` and `allow_cooling: true` that is revoked and removed on exit without reading or writing the shared cache. An explicit `--account LABEL` always wins over a saved pin, and a cooling seat without boolean `pinned_while_cooling: true` uses normal ready-account selection.

For example: if one terminal already holds a usable shared lease with `22` minutes left, a second unpinned `pdd codex` reuses that lease; if `pdd accounts pause` cleared the cache or only `3` minutes remain, it acquires a fresh lease instead.

It says no when:

- the runtime folder is foreign-owned or fails permission checks → `unsafe_runtime_dir`
- an unsafe symlink is found in the runtime folder → `symlink_refused`
- every enrolled Codex seat is cooling → `all_cooling`
- the leased seat requires re-authentication → `reauth_required`

### `release_shared_runtime_session`

**Each exiting wrapper drops its own PID reference and releases its Cloud lease only when no other live holder uses that same `lease_id`.**

If another live holder still holds the same `lease_id`, the launcher returns `null` and leaves `lease.json`, `auth.json`, and the Cloud lease untouched. When the last holder of that `lease_id` exits, the launcher sends a best-effort release request for its Cloud `lease_id` and returns that ID even if `lease.json` already holds a newer replacement lease. It unlinks `lease.json` only when the file's `lease_id` matches the exiting holder's `lease_id`, and it unlinks `auth.json` and stops the runtime app-server daemon only when no live holder remains at all. For example, when `fixture-lease-a` exits after `fixture-lease-b` took over the shared cache, Cloud receives a release for `fixture-lease-a`, while `fixture-lease-b` and the shared `auth.json` stay intact for `fixture-lease-b`'s live holders. The same safe-path rules apply.

It says no when:

- the runtime folder is foreign-owned or fails permission checks → `unsafe_runtime_dir`
- an unsafe symlink is found in the runtime folder → `symlink_refused`

### `read_live_codex_runtime_leases`

Inspects shared and pinned `lease.json` files strictly read-only and returns every currently live Codex seat lease.

**It never creates directories, acquires locks, follows symlinks, or opens `auth.json`.**

## Running Codex, fail-open, and bounded failover

### `run_pdd_codex`

**Orchestrates argument parsing, leasing, startup seat visibility, gateway routing, heartbeat, non-interactive `exec` failover, and guaranteed cleanup even on `SIGINT`, `SIGTERM`, or `SIGHUP`.**

After acquiring a lease, if the server returned `preferred_unavailable_fallback` (`{ label, reason }`), it writes a redacted one-line rotation notice to `stderr`; if the lease uses `paid_credits` (`billing_mode` or `funding.tier`), it writes a redacted one-line extra-credits notice to `stderr`; and it calls `resolveCodexSeatNotice` and writes its redacted single line to `stderr` when `shouldPrint` is `true`. It consults `resolve_codex_launch_policy` so owner solo launches (`is_owner` true and `auto_rotate` false) enable `features.apps=true` while shared or auto-rotating seats keep `features.apps=false`, keeps `shell_snapshot=true`, preserves user `OPENAI_API_KEY` in subshells (excluding only PDD and gateway secrets via `shell_environment_policy`), sets `CODEX_REFRESH_TOKEN_URL_OVERRIDE` to the lease refresh endpoint so live TUIs self-heal on `401`, keeps SQLite files un-symlinked with lock siblings and `config.toml` comments preserved, suppresses seat notices on `plugin`, `remote-control`, `exec`, `review`, `mcp`, and `--json`, preserves TTY colors during `exec`/`review` failover capture, strips `PDD_*` from the child environment, sets `CODEX_HOME=<runtimeDir>`, passes the revocable `pddg_*` grant via `CODEX_CONNECTORS_TOKEN`, writes back newly created top-level files and normalizes file-level runtime paths in `config.toml` on exit, and runs a jittered background heartbeat bound to the holder's own `lease_id`. The heartbeat stops without touching a newer replacement lease if `lease.json` changes or disappears; on HTTP `401`, `403`, or `404` for its own `lease_id`, it unlinks `lease.json` (and clears `auth.json` and stops the runtime app-server daemon for a shared session only when no other live sibling remains) and stops without minting an unowned replacement lease. For pinned sessions, HTTP `401`, `403`, or `404` unlinks only the pinned `lease.json` metadata file without touching `auth.json`. `~/.codex/auth.json` is never modified. Before spawning `codex` (including `pdd codex resume --all` and pre-existing or `SIGKILL`-orphaned pane paths) and on every exit path (normal exit, `SIGINT`, `SIGTERM`, or `SIGHUP`) after stopping any runtime app-server daemon and before deleting any temporary `pane-*` home — even when sibling panes still run in the shared `pdd-codex-<uid>` folder — `pdd codex` lists the exact `<user_codex_home>/state_*.sqlite` index files (excluding `-wal` and `-shm` siblings) and calls `codex-rollout-paths.apply_codex_rollout_path_repairs` with `runtime_root = <stateDir>/codex-runtime` and `busy_timeout_ms = 2000` so index-level `threads.rollout_path` entries point to the canonical `~/.codex/sessions/` or `~/.codex/archived_sessions/` file whenever that file exists. It never modifies conversation contents or blocks launch or exit if an index database is absent, locked, or unreadable.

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

## Reopen a Codex conversation in Herdr

**A Codex pane started through PDD offers Herdr the command to resume its conversation through PDD.** With a Herdr pane environment, an explicit `resume` with an ID supplies the conversation at launch. A new or changed conversation supplies its ID through a `SessionStart` hook scoped to the runtime Codex configuration. Codex applies its normal hook trust rules. Preserve personal hook files and entries. The report uses the [Herdr resume socket](herdr-resume-socket.prompt.md#a-pane-is-ready-to-restore).
