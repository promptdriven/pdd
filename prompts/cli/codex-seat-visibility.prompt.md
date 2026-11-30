# Codex active seat visibility

Classifies interactive `pdd-codex` launches to format a single-line startup seat notice, and normalizes active `pdd-codex` runtime leases for `pdd accounts status`. Performs pure deterministic classification, enrichment, sorting, and formatting with zero filesystem, network, process, or clock I/O and zero input mutation.

## Dependencies

None. This module is pure classification, normalization, and formatting.

## Domain decisions

### Interactive notice eligibility (`resolveCodexSeatNotice`)

```mermaid
flowchart TD
    A["Inspect launch args and TTY state"] --> B{"Interactive TTY?"}
    B -->|No| N1["Suppress notice for non-interactive TTY"]
    B -->|Yes| C{"First positional before double-dash is non-interactive subcommand?"}
    C -->|Yes| N2["Suppress notice for non-interactive subcommand"]
    C -->|No| D{"Machine-output or quiet option before double-dash?"}
    D -->|Yes| N3["Suppress notice for machine-output flag"]
    D -->|No| N4["Format and emit single-line startup seat notice"]
```

Evaluate eligibility for a 1-line startup notice on `stderr` in strict precedence order:

| Priority | Condition | `shouldPrint` | `reason` | `notice` |
|---|---|---|---|---|
| 1 | `isInteractiveTty` is not `true` | `false` | `"non_interactive_tty"` | `null` |
| 2 | First non-flag positional token before `"--"` matches a non-interactive Codex subcommand | `false` | `"non_interactive_subcommand"` | `null` |
| 3 | Any option token before `"--"` (outside value-flag operands) is a machine-output or quiet flag | `false` | `"machine_output_flag"` | `null` |
| 4 | Otherwise (bare TUI launch, `resume`, `fork`, or interactive initial prompt) | `true` | `"interactive"` | 1-line notice string |

- Scan `codexArgs` (default `[]`) strictly before `"--"` so tokens after `"--"` (e.g. `pdd-codex -- -prompt` or `pdd-codex -- --json`) act as positional prompt operands.
- Skip the argument after global Codex value flags (`-c`, `--config`, `--enable`, `--disable`, `--remote`, `--remote-auth-token-env`, `-i`, `--image`, `-m`, `--model`, `--local-provider`, `-p`, `--profile`, `-s`, `--sandbox`, `-C`, `--cd`, `--add-dir`, `-a`, `--ask-for-approval`, `--color`; `--flag=value` takes one token).
- This prevents value operands such as `-C exec` or `-p review` from being misclassified as subcommands.
- **Non-interactive subcommands** (exact match on first positional before `"--"`):
  - `"exec"`, `"e"`, `"review"`, `"app-server"`, `"mcp-server"`, `"exec-server"`, `"login"`, `"logout"`, `"mcp"`, `"features"`, `"apply"`, `"a"`, `"archive"`, `"unarchive"`.
  - `"delete"`, `"migrate-rollouts"`, `"migrate-nfs-db"`, `"completion"`, `"help"`, `"cloud"`, `"doctor"`, `"update"`, `"sandbox"`, `"debug"`, `"queue"`.
- **Machine-output / quiet flags** before `"--"` (outside value-flag operands): `--json`, `--experimental-json`, `--quiet`, `-q`, `-o`, `--output-last-message` (and `=` form, consuming separate value operand), `--output-schema` (and `=` form, consuming separate value operand).
- Also match `--format` and `--output-format` when paired with case-insensitive `"json"` (`--format=json`, `--output-format=json`, or separate `"json"` operand); non-`"json"` values still consume their operand without triggering `machine_output_flag`.
- When both a non-interactive subcommand and a machine-output flag appear before `"--"` (e.g. `["exec", "--json", "hi"]` or `["--json", "exec", "hi"]`), priority 2 (`"non_interactive_subcommand"`) always wins.

### Single-line sanitization and notice formatting

Sanitize `label`, `accountId`, and `ownerLogin` by stripping ANSI CSI escape sequences, replacing ASCII control characters (`0x00–0x1F`, `0x7F`, including `\r`, `\n`, `\t`) with spaces, collapsing repeated whitespace to one space, and trimming so every emitted line is guaranteed single-line.

- `seatLabel`: sanitized `seat.label`, else sanitized `seat.accountId`, else `"unknown"`.
- `accessType`: explicit `"owner"` or `"shared"` from `seat.accessType`; else boolean `seat.isOwner` (`true` -> `"owner"`, `false` -> `"shared"`); else boolean `seat.shared` (`true` -> `"shared"`, `false` -> `"owner"`); else `"unknown"`.
- `pinned`: `true` only when `seat.pinned` is `true`; `autoRotate`: boolean `seat.autoRotate` when provided, else the inverse of `pinned`.
- `accessPart`: `"owner"` for `"owner"`, `"shared by <ownerLogin>"` for `"shared"` with non-empty `ownerLogin`, `"shared"` for `"shared"` without `ownerLogin`, and omitted (`null`) for `"unknown"`.
- `rotatePart`: `"auto-rotate on"` when `autoRotate` is `true`, else `"auto-rotate off"`. Combine parenthetical `details` as `<accessPart>, <rotatePart>` when `accessPart` is present, else `<rotatePart>`.
- Emit `pdd-codex: pinned to "<seatLabel>" (<details>)` when `pinned` is `true`, else `pdd-codex: using PDD Cloud seat "<seatLabel>" (<details>)` with no trailing newline.

### Runtime status aggregation and formatting (`summarizeCodexRuntimeStatus`)

Input records are `runtimeLeases` (default `[]`), `accounts` (default `[]`), and optional `cachedActiveCodex`.

- **Filtering:** Keep only plain objects in `runtimeLeases` with finite integer `live_sessions` at least `1` and at least one non-empty identifier (`lease_id`, `account_id`, or `label`). Ignore stale or 0-session entries completely.
- **Enrichment without cross-seat contamination:** Fill missing `label`, `access_type`, and `owner_login` from Codex entries in `accounts` (`provider` is `"codex"` or absent), matching exact `account_id` first, else exact `label` only when neither record carries a conflicting non-empty `account_id`.
- If still missing `access_type`, `owner_login`, or `label`, fall back to `cachedActiveCodex` ONLY when resolved `account_id` is non-empty and equals `cachedActiveCodex.account_id`.
- **Whitelisted lease projection:** Drop all unwhitelisted fields (never copy tokens, grants, or gateway URLs). Derive `mode` as `"pinned"` when `entry.pinned` is `true` or `entry.mode` is `"pinned"`, else `"shared"`; `auto_rotate` defaults to the inverse of `pinned`; `expires_at` is trimmed non-empty string or `null`.
- **Deterministic sorting:** Sort `leases` with `"shared"` before `"pinned"`, then lowercase `label` ascending, then `account_id` (or `""`) ascending, then `lease_id` (or `""`) ascending.
- **Summary invariants:** `codex_runtime.active` is `true` when `leases` is non-empty; `codex_runtime.live_sessions` is the exact sum of `live_sessions` (`0` when empty).
- When `active` is `true`, top-level `label`, `account_id`, `access_type`, `owner_login`, `auto_rotate`, `pinned`, and `expires_at` mirror `leases[0]`; when `false`, all seven are `null`, `live_sessions` is `0`, `leases` is `[]`, and `lines` is `[]`.
- **Human-readable rows (`lines`):** Format one aligned, 2-space-indented row per sorted lease (rendered under `Running pdd-codex` in `pdd accounts status`):

| Column | Content |
|---|---|
| 1 | `label` |
| 2 (`accessDisplay`) | `"owner (<owner_login>)"` or `"owner"` for `"owner"`; `"shared (<owner_login>)"` or `"shared"` for `"shared"`; `"access: unknown"` for `"unknown"` |
| 3 (`rotateDisplay`) | `"auto-rotate: on"` when `auto_rotate` is `true`, else `"auto-rotate: off"` |
| 4 (`sessionsDisplay`) | `"1 live session"` when `live_sessions` is `1`, else `"<live_sessions> live sessions"` |
| 5 (optional) | `"[pinned]"` when `pinned` is `true`, else omitted |

- Compute column widths for columns 1–4 as the max length across all sorted `leases`, right-pad columns 1–4 with spaces to those widths, join populated columns with two spaces (`"  "`), prefix with `"  "`, and trim trailing spaces so non-pinned rows have no trailing whitespace.

## Operations

Owned module: `src/accounts/codex-seat-visibility.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `resolveCodexSeatNotice` | `{codexArgs?, isInteractiveTty?, seat?}` | `{shouldPrint, reason, notice}` | None | None |
| `summarizeCodexRuntimeStatus` | `{runtimeLeases?, accounts?, cachedActiveCodex?}` | `{codex_runtime, lines}` | None | None |

### Contract schemas

| Type | Fields |
|---|---|
| `seat` (optional or `null`) | `label?`, `accountId?`, `ownerLogin?` (string or `null`); `pinned?` (boolean); `autoRotate?`, `isOwner?`, `shared?` (boolean or `null`); `accessType?` (`"owner"`, `"shared"`, `"unknown"`, or `null`) |
| `resolveCodexSeatNotice` output | `shouldPrint` (boolean), `reason` (`"interactive"`, `"non_interactive_tty"`, `"non_interactive_subcommand"`, or `"machine_output_flag"`), `notice` (string or `null`) |
| `runtimeLeases[]` entry | `mode?` (`"shared"`, `"pinned"`, or `null`); `pinned?`, `is_owner?`, `shared?`, `auto_rotate?` (boolean or `null`); `lease_id?`, `account_id?`, `label?`, `owner_login?`, `expires_at?` (string or `null`); `access_type?` (`"owner"`, `"shared"`, `"unknown"`, or `null`); `live_sessions` (integer) |
| `accounts[]` entry | `account_id?`, `label?`, `provider?`, `owner_login?` (string or `null`); `is_owner?`, `shared?` (boolean or `null`) |
| `cachedActiveCodex` (optional or `null`) | `account_id?`, `label?`, `owner_login?` (string or `null`); `is_owner?` (boolean or `null`) |
| `codex_runtime` output | `active` (boolean), `live_sessions` (integer), `label` / `account_id` / `owner_login` / `expires_at` (string or `null`), `access_type` (`"owner"`, `"shared"`, `"unknown"`, or `null`), `auto_rotate` / `pinned` (boolean or `null`), `leases` (normalized lease array) |
| `codex_runtime.leases[]` entry | `mode` (`"shared"` or `"pinned"`), `lease_id` / `account_id` / `owner_login` / `expires_at` (string or `null`), `label` (string), `access_type` (`"owner"`, `"shared"`, or `"unknown"`), `auto_rotate` (boolean), `pinned` (boolean), `live_sessions` (positive integer) |
| `lines` output | `string[]` |
