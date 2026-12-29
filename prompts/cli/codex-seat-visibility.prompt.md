# Codex active seat visibility

Decides whether a `pdd-codex` launch prints a one-line startup seat notice on `stderr`, formats that notice safely, and summarizes active `pdd-codex` leases for `pdd accounts status`.

Developers sharing a pool need to see right away whether they are running on their own seat or a teammate's seat. At the same time, scripts and JSON pipelines break if extra lines leak into non-interactive output, and credentials or stale leases must never appear.

**In short**
- Starts when `pdd-codex` prepares to launch or when `pdd accounts status` builds its active Codex summary.
- Limits: zero file, network, process, or clock I/O; notices stay on one sanitized line; only leases with `1` or more live sessions appear.
- When it says no: non-interactive launches and machine-output flags stay silent (`shouldPrint: false`, `notice: null`), and zero live sessions return `active: false` with an empty `lines` list.

![Inputs, outputs and dependencies of cli/codex-seat-visibility](../../.pdd/cards/cli/codex-seat-visibility.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolveCodexSeatNotice` | `{ codexArgs?: text[], isInteractiveTty?: bool, seat? }` | `{ shouldPrint: bool, reason, notice: text? }` | — | — |
| `summarizeCodexRuntimeStatus` | `{ runtimeLeases?, accounts?, cachedActiveCodex? }` | [SeatVisibilityReport](../../contracts/accounts.md#seatvisibilityreport) | — | — |

## Dependencies

- [SeatVisibilityReport](../../contracts/accounts.md#seatvisibilityreport)
- [SeatLease](../../contracts/accounts.md#seatlease)

</details>

## One launch and status check from start to end

Sam opens a terminal and runs `pdd-codex` in her project folder. Because the terminal is interactive and no machine flag is set, the wrapper prints `pdd-codex: using PDD Cloud seat "team-cx" (shared by alice, auto-rotate on)` on `stderr`. In another terminal she starts a pinned session with `pdd-codex --account cx4` and sees `pdd-codex: pinned to "cx4" (owner, auto-rotate off)`. When she runs `pdd accounts status`, both live seats appear in aligned rows with `team-cx` first and `cx4` marked `[pinned]`.

## Startup seat notice

### `resolveCodexSeatNotice`

Decides whether a `pdd-codex` launch should print a startup notice and formats that single line without mutating caller inputs. **Non-interactive launches and machine-output flags stay completely silent so piped commands and JSON streams never break.**

Check these four cases from top to bottom. The first case that is true gives the answer.

| # | Case | `shouldPrint` | `reason` | `notice` |
|---|---|---|---|---|
| 1 | `isInteractiveTty` is not `true` | `false` | `"non_interactive_tty"` | `null` |
| 2 | First positional token before `--` is a non-interactive Codex subcommand | `false` | `"non_interactive_subcommand"` | `null` |
| 3 | Any option before `--` (outside value-flag operands) is a machine-output or quiet flag | `false` | `"machine_output_flag"` | `null` |
| 4 | Anything else (bare TUI, `resume`, `fork`, or an interactive initial prompt) | `true` | `"interactive"` | 1-line notice |

Argument scanning reads `codexArgs` (default `[]`) strictly before `--`:

- Skip the next token after a global Codex value flag: `-c`, `--config`, `--enable`, `--disable`, `--remote`, `--remote-auth-token-env`, `-i`, `--image`, `-m`, `--model`, `--local-provider`, `-p`, `--profile`, `-s`, `--sandbox`, `-C`, `--cd`, `--add-dir`, `-a`, `--ask-for-approval`, `--color`. A combined `--flag=value` form consumes only one token.
- Non-interactive subcommands are `exec`, `e`, `review`, `app-server`, `mcp-server`, `exec-server`, `login`, `logout`, `mcp`, `features`, `apply`, `a`, `archive`, `unarchive`, `delete`, `migrate-rollouts`, `migrate-nfs-db`, `completion`, `help`, `cloud`, `doctor`, `update`, `sandbox`, `debug`, `queue`, `plugin`, `remote-control`, `app`.
- Machine-output and quiet flags are `--json`, `--experimental-json`, `--quiet`, `-q`, `-o`, `--output-last-message`, `--output-schema`, and `--format` or `--output-format` paired with `json` (any letter case).

Notice text is sanitized before display: strip ANSI CSI escapes, replace ASCII control characters (`0x00` to `0x1F` and `0x7F`) with spaces, collapse repeated whitespace, and trim `label`, `accountId`, and `ownerLogin`.

- `seatLabel` uses sanitized `seat.label`, else `seat.accountId`, else `"unknown"`.
- `accessType` comes from explicit `seat.accessType`, else boolean `seat.isOwner`, else boolean `seat.shared`, else `"unknown"`.
- `autoRotate` defaults to the opposite of `pinned`.
- Format access as `"owner"`, `"shared by <ownerLogin>"`, `"shared"`, or omit it when `"unknown"`. Combine it with `"auto-rotate on"` or `"auto-rotate off"`, separated by `, ` when access is shown.
- When `pinned` is `true`, emit `pdd-codex: pinned to "<seatLabel>" (<details>)`. Otherwise emit `pdd-codex: using PDD Cloud seat "<seatLabel>" (<details>)`. Never add a trailing newline.

For example: Sam runs `pdd-codex -C exec` in an interactive TTY with shared seat `team-cx` owned by `alice`. Because `exec` is the value for `-C`, case 4 applies and the notice is `pdd-codex: using PDD Cloud seat "team-cx" (shared by alice, auto-rotate on)`. By contrast, `pdd-codex exec --json "summarize repo"` hits case 2 before case 3 and returns `shouldPrint: false`, `reason: "non_interactive_subcommand"`, `notice: null`.

## Active lease summary

### `summarizeCodexRuntimeStatus`

Normalizes live `pdd-codex` runtime leases into `{ codex_runtime, lines }` for `pdd accounts status` and `--json`. **Stale leases with zero live sessions are dropped, and only whitelisted non-secret fields survive so tokens and gateway URLs never appear.**

Keep only lease entries that have a finite integer `live_sessions` of `1` or more and at least one non-empty identifier (`lease_id`, `account_id`, or `label`).

- Fill missing `label`, `access_type`, and `owner_login` from matching Codex entries in `accounts` (match exact `account_id` first, else exact `label` when `account_id` does not conflict), then fall back to `cachedActiveCodex` only on an exact non-empty `account_id` match.
- Drop every unwhitelisted field and sanitize text the same way as startup notices.
- Sort active leases with `"shared"` mode before `"pinned"`, then by lowercased `label`, `account_id`, and `lease_id`.
- Build `codex_runtime` with `{ active, live_sessions, label, account_id, access_type, owner_login, auto_rotate, pinned, expires_at, leases }`. When at least one lease is active, `active` is `true`, `live_sessions` sums all active leases, and the top-level identity fields mirror `leases[0]`. When none are active, `active` is `false`, `live_sessions` is `0`, `leases` is `[]`, `lines` is `[]`, and the identity fields are `null`.
- Format each row in `lines` with two leading spaces and two-space column gutters aligning `label`, access (`owner`, `shared (<owner_login>)`, `shared`, or `unknown`), `auto-rotate: on` or `auto-rotate: off`, `1 live session` or `N live sessions`, and `[pinned]` for pinned leases, trimming trailing spaces.

For example: two live sessions share `team-cx` (owned by `alice`, `auto_rotate: true`) and one pinned session runs `cx4` (`is_owner: true`, `auto_rotate: false`). `codex_runtime.live_sessions` is `3`, `codex_runtime.label` is `"team-cx"`, and `lines` contains:

- `  team-cx  shared (alice)  auto-rotate: on   2 live sessions`
- `  cx4      owner           auto-rotate: off  1 live session   [pinned]`
