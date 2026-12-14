# Cloud accounts CLI

Runs the `pdd accounts` commands to add, import, list, inspect, switch, configure policy, explain rotation, reset, share, and sync Codex, Claude Code, and Antigravity (`agy`) Cloud seats.

Developers often rotate across several coding-agent seats on one machine. Mixing Cloud credentials into personal agent folders, spending a reset credit by mistake, or printing a token can break a personal setup or waste quota.

**In short**
- Starts when a person runs any `pdd accounts` command, or when a normal command runs a one-time cleanup of old shell blocks.
- Limits: refuses Claude tokens within 60 seconds of expiry, skips silent sync when a ready lease has more than 15 minutes left, and raises expiry alerts at 24 hours, 3 hours, and 45 minutes. Quota is `old` after more than 15 minutes. Sign-in is `old` after token expiry, or after more than 24 hours when expiry is unknown.
- When it says no: it exits with `1` or `2`, prints a redacted next step, and leaves personal agent folders untouched.

![Inputs, outputs and dependencies of cli/accounts-cli](accounts-cli.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `run_accounts_cli` | `{ command_id, operands: text[], options, cwd, env }` | `{ exit_code: int, message: text }` | `invalid_args`, `provider_ambiguous`, `symlink_refused`, `expired_local_login` | `accounts_cloud.list`, `accounts_cloud.upload`, `accounts_state.read`, `accounts_state.write`, `login-pool.lease_cloud_account`, `codex-seat-visibility.summarizeCodexRuntimeStatus`, `secret-redaction.redactSecrets`, `clock.now`, `agy.sign_in` |
| `render_accounts_table` | `{ accounts, pending_invites, active, live_seats, now_ms: int, color: bool }` | `{ text: text }` | — | `secret-redaction.redactSecrets` |
| `summarize_accounts_reset_status` | `{ accounts, now_ms: int }` | `{ reset_credits, billing_issues, expiry_alerts, recommended_next_reset? }` | — | — |
| `cleanup_installed_auto_switch_blocks` | `{ env }` | `{ removed_paths: text[] }` | — | `fs.read`, `fs.write` |

## External ports

- `fs.read`
- `fs.write`
- `process.spawn`
- `clock.now` — `{}` → `{ now_ms: int }`
- `agy.sign_in` — `{ cwd, env }` → `{ bundle }`
- `accounts_cloud.list` — `{ refresh: bool }` → `{ status, accounts?, pending_invites? }`
- `accounts_cloud.upload` — `{ provider, label, bundle }` → `{ status, account?, already_enrolled? }`
- `accounts_state.read` — `{}` → `{ state }`
- `accounts_state.write` — `{ state }` → `{ state }`

## Dependencies

- [Cloud accounts and login pool](login-pool.prompt.md)
- [Codex active seat visibility](codex-seat-visibility.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [AccountPool](../../contracts/accounts.md#accountpool)
- [AccountSeat](../../contracts/accounts.md#accountseat)
- [SeatLease](../../contracts/accounts.md#seatlease)
- [SeatVisibilityReport](../../contracts/accounts.md#seatvisibilityreport)
- [UsageLimitWindow](../../contracts/accounts.md#usagelimitwindow)

</details>

## One morning with Maya

Maya enrolls a Codex seat with `pdd accounts add`. PDD runs `codex login` in a private temporary folder, uploads the validated credentials under the label `maya-work`, and deletes the temporary files right away. Next Maya runs `pdd accounts list` and sees `maya-work` grouped under Codex with `INTERPRETER` set to `on`. She runs `pdd accounts use maya-work`, and PDD pins that seat without touching `~/.codex/auth.json`. When she runs `pdd accounts status`, she sees `Active Seats`, `Reset Credits`, and `Expiry Alerts` with zero raw tokens printed.

## Rules shared across every account command

**Personal agent folders and stock agent commands stay untouched.** PDD never wraps or aliases stock `codex` or `claude`, and it leaves `~/.codex/auth.json` and `~/.claude/settings.json` alone during enrollment. Every user-visible message is redacted before terminal color is applied. When PDD Cloud answers HTTP `401`, the message adds a recovery hint naming which auth token source was tried without printing any token.

When a label exists on more than one provider and `--provider` is omitted, any seat command says no with exit `2` so the wrong seat is never touched. For example: Maya has a seat named `work` on both Codex and Claude and runs `pdd accounts show work`; the command says no with `provider_ambiguous` and exit `2`.

## Running commands and showing seats

### `run_accounts_cli`

A person runs one `pdd accounts` command to enroll, inspect, choose, sync, share, or reset Cloud seats, or to clean up old shell hooks. The answer is `{ exit_code, message }`, and `stdout` stays empty when `message` is empty (such as during `sync --quiet`).

The Cloud list port represents the accounts endpoint with `refresh: true` for a live read and `refresh: false` for a saved read. A successful response supplies `accounts` and `pending_invites` at the top level. The upload port represents credential enrollment or replacement for the authenticated provider account. When its response has `already_enrolled: true`, the Antigravity confirmation reads `Already enrolled as <label> — refreshed credentials. Existing shares remain active.` The local state ports represent `accounts-state.json` as an object with `active` selections keyed by provider and `reauth` marks keyed by seat ID. Each mark carries `marked_at` and may carry the Cloud `last_refresh_at` observed with the rejection.

**Single-use refresh tokens and usage-reset credits stay protected at every step.**

- `add`: signs in with Codex, interactive Claude setup (requiring a terminal unless a token is piped), or Antigravity inside a private `0700` temporary folder and sweeps any abandoned temporary folders from earlier runs. It checks Codex usage with a scrubbed copy so the refresh token is never spent early, uploads the validated seat to PDD Cloud, and deletes temporary plaintext files at once. Supports repeated interactive enrollment (`--loop`), email-based labels with `-2`/`-3` collision suffixes, upfront sharing (`--with`), replacing a seat (`--replace`) while keeping existing shares, and turning off default Codex interpreter access with `--no-interpreter`.
- `import`: validates local Codex OAuth files, Claude login files, or Antigravity token files and macOS Keychain entries. For Codex, it removes the refresh token from the source file only after the local Cloud lease is saved and any stale daemon in that folder is stopped, so a later stock `codex` run cannot invalidate the Cloud seat.
- `list`, `show`, `status`, and `why`: `list` fetches fresh seat status from PDD Cloud and falls back once to cached status with a staleness note if refresh fails. `list --json` prints one object with `accounts`, `pending_invites`, `active`, and `list_source`: `"live"` after a fresh refresh, `"saved"` after the fallback. In `--json` the staleness note goes to stderr so stdout stays plain JSON. `show` displays one seat's details, showing the provider email only to the owner (`owner only` for borrowed seats, `unavailable` if missing), Codex `Interpreter: on` or `off`, and a `Checked:` line with the same text as the table's `CHECKED` cell. `status` prints sanitized single-line summaries for `PDD Cloud Accounts`, optional `Running pdd-codex`, `Active Seats`, read-only `Reset Credits`, `Expiry Alerts`, and `Action Required` (or JSON with `--json`), including compact extra-credits visibility (showing the balance to everyone who can see the seat, also when extra credits are off) and `reset_credits_mode` when set to `auto` or `expiring_only`. `why [--provider codex|claude|agy] [--json]` calls `GET /v1/accounts` and explains each seat's rotation rank using `rotation_advisory.badge`, optional `rotation_advisory.rotation_score`, `drain_first`, `safe_to_reset`, `funding_mode`, and `reset_credits_mode`.
- `use`, `next`, `sync`, `policy`, and `interpreter`: `use LABEL [--provider codex|claude|agy] [--pin]` sets a soft preference (`auto_rotate: true`) on a ready seat so future launches auto-rotate if it cools, while refusing `paused` and `reauth_required` seats. Passing `--pin` or selecting an already-cooling seat hard-pins it (`auto_rotate: false` and `pinned_while_cooling: true`, completing omitted reply state from the validated account list). A cooling pin clears when Cloud reports the seat ready again or when switching or removing seats; legacy `auto_rotate: false` entries without a boolean `pinned_while_cooling: true` marker never invent a pin. `next` switches to the next ready Codex or Claude seat; asking for `next` on Antigravity exits `2` and points to `pdd agy --account LABEL`. `sync --quiet` returns immediately with zero network calls when inactive or when the cached ready lease has more than 15 minutes left and intact files. `policy LABEL [--provider codex|claude|agy] [--extra-credits on|off] [--shared-extra-credits on|off] [--reset-credits auto|expiring|manual] [--daily-cap AMOUNT] [--balance-floor AMOUNT] [--json]` displays current policy when no flags are given or sends `PATCH /v1/accounts/{account_id}/policy` (mapping `expiring` to `expiring_only`) when flags are provided. The body nests `--extra-credits`, `--shared-extra-credits`, `--daily-cap`, and `--balance-floor` inside `paid_credits_policy` as `enabled`, `allow_shared_overage`, `max_daily_spend_delta`, and `min_balance_floor`, and puts the mode at the top level as `reset_credits_mode`; Cloud rejects any other top-level field. `interpreter` turns Codex interpreter access `on` or `off` for a seat.
- `reset` and sharing (`share`, `unshare`, `accept`, `leave`, `remove`, `log`): `reset` is Codex-only, requires terminal confirmation unless `--yes` is passed, supports `--dry-run`, blocks real resets during automated agent steps when policy forbids them, and updates `accounts-state.json` on success. Sharing commands manage invites, access, removal, and audit logs.
- `auto off` and `auto status`: check or remove old shell auto-switch blocks through `cleanup_installed_auto_switch_blocks`.

When Cloud accepts credentials from `add`, `add --replace`, or `import`, this machine clears the sign-in mark for that seat. The next list uses the Cloud state even if the renewal time did not advance. Accepting a share gives the borrower access to the seat. The same Cloud recovery evidence used by `list` determines whether a sign-in mark still applies to that seat.

A saved list is read-only. It can display a rejection in the saved reply and overlays current local marks, including marks for seats whose saved rows look healthy. A saved reply cannot create, clear, or prune a mark or overwrite the active selection. For example, a saved rejection may still show `sign in` after a successful replacement. The next healthy live reply shows `cooling` even when its check times are identical to the saved reply's times.

Live list and status updates reconcile against the current local state after the fetch. They preserve a rejection recorded while the request was in flight, including when the returned list omits its seat. Recording a rejection and reconciling the list cannot overwrite one another's local updates.

For example: Maya runs `pdd accounts import --from ~/.claude/.credentials.json` with a Claude token that expires in 45 seconds. Because 45 seconds is within the 60-second safety margin, it says no with `expired_local_login` and uploads nothing.

It says no when:

- flags, operands, or provider rules are invalid, or `next --provider agy` is asked → `invalid_args`
- a label matches multiple providers and `--provider` is omitted → `provider_ambiguous`
- `--from` or any parent folder is a symlink (outside verified external dotfile symlinks for `auth.json`) → `symlink_refused`
- a short-lived Claude token expires within 60 seconds → `expired_local_login`

### `render_accounts_table`

Formats the account list for terminal reading after redacting all metadata and before applying color.

**Every seat currently used by a live `pdd-codex`, `pdd-claude`, or `pdd-agy` process on this machine gets a `*` marker.** If no live session exists for a provider, the saved active seat in `accounts-state.json` gets the marker instead. Paused and `reauth_required` seats never get marked; a cooling seat keeps `*` only when its saved selection has `auto_rotate: false`, with a footer note naming the seat and how to clear or switch it, and the legend explains `*` as a seat in use or selected on this machine. The table always has a `CREDITS` column right before `INTERPRETER` that shows each seat's credit balance: Codex seats show the amount, `unlimited`, or `—` when unknown or when the seat needs sign-in; other providers show an amount only when known. STATUS shows only the seat state, plus `extra-credits` while a seat is spending credits right now (`funding_mode: paid_active`). Whether credits are on, off, or blocked is shown by `pdd accounts policy` and `pdd accounts why`, not in the table, so the list stays short. Everyone who can see the seat sees the balance, in the table and in `--json` output.

Rows are grouped as Codex, Claude, Antigravity (`agy`), then any remaining providers alphabetically. Codex tables show `CREDITS` and then `INTERPRETER` (`on` or `off`) after `RC EXPIRES`, owned shared seats show `SHARED WITH`, and `agy` seats with quota groups show indented sub-rows (`Gemini`, `Claude/GPT`). Within each group, marked active seats come first, then ready seats by soonest weekly reset and highest weekly quota left, then cooling by soonest return, draining, paused, and `sign in`.

For example: Maya has two ready Codex seats, one resetting Tuesday with 40% left and one resetting Thursday with 90% left. The Tuesday seat appears first because its weekly quota resets sooner.

**A known sign-in problem always shows as `sign in`, even when PDD Cloud still says `cooling` or `paused`.** A seat needs sign-in when Cloud says `reauth_required` or supplies a confirmed provider rejection code such as `agy_oauth_invalid_grant` or `refresh_token_invalidated`. A previous error in a transient `429` or `5xx` reply is diagnostic only. An unresolved local mark also wins over `ready`, `cooling`, and `paused`. When Cloud confirms sign-in recovery, the list uses the Cloud state and removes the mark on save. A quota timestamp on its own leaves the mark in place because the Cloud and local clocks may differ. A renewal dated more than 30 seconds in the future cannot clear it. A cooling pin stays saved while the same seat is still cooling in Cloud. The seat's `*` is hidden during `sign in` and returns when the mark clears and the pinned seat is still cooling.

### How old each seat check is

PDD Cloud checks each seat's quota and renews its sign-in on its own schedule. A seat can look fine while its numbers are hours old. **Every seat row ends with a `CHECKED` cell that says how long ago Cloud last checked its quota and last renewed its sign-in.**

- The current workstation time for both the age calculation and the recovery check is `now_ms` from `clock.now`, in Unix epoch milliseconds. Read it after the account list returns.
- The cell reads `quota <age> · sign-in <age>`, for example `quota 3m · sign-in 2h`. The quota time is the seat's `quota_as_of`. The sign-in time is `last_refresh_at`, or `refreshed_at` when that is missing.
- Ages use whole units, rounded down: seconds under a minute (`45s`), minutes under an hour (`3m`), hours under a day (`2h`), then days (`3d`). A time in the future counts as `0s`.
- A missing or unreadable time shows `unknown`, for example `quota unknown · sign-in unknown`.
- `old` follows a part that is too old: `quota 20m old · sign-in 2h`. Quota is old after more than 15 minutes. Sign-in is old when the seat's access token expiry (`access_token_expires_at`) has passed. When the expiry is unknown, sign-in is old after more than 24 hours. An `unknown` time is never `old`, because there is nothing to judge.
- With color on, a cell with `old` is yellow.
- `old` never changes the STATUS word. `ready`, `cooling`, `paused`, and `sign in` keep their meaning.

For example: at 12:00 Maya's Antigravity seat has `quota_as_of` 11:40, `last_refresh_at` 10:00, and a token that expired at 11:00. Its cell reads `quota 20m old · sign-in 2h old`.

In `list --json` each seat also gets `quota_checked_at` and `signin_verified_at` (the time in UTC ISO form, or `null` when unknown), `quota_age_seconds` and `signin_age_seconds` (whole seconds, or `null` when unknown), and `stale` (`true` when either part is `old`, otherwise `false`). `show --json` adds the same five fields to its `account` object. Every other field keeps its name and meaning.

### `summarize_accounts_reset_status`

Computes read-only reset-credit counts, billing issues, expiry alerts, and an advisory next-reset hint from the account list at `now_ms`.

**It never changes any seat and never invents counts when server metadata is absent.** Alerts group upcoming expiries into `24h`, `3h`, and `45m` windows.

For example: a reset credit expiring in 2 hours lands in the `3h` expiry alert bucket, while a seat without credit metadata contributes zero credits and no error.

### `cleanup_installed_auto_switch_blocks`

Inspects `~/.zshrc`, `~/.bashrc`, and `fish/config.fish` and atomically removes exact whole-line `# >>> pdd accounts auto >>>` through `# <<< pdd accounts auto <<<` blocks, returning `removed_paths`.

**Only exact PDD auto-switch blocks are removed, while symlinks, file permissions, and every other line stay unchanged.** Fail-open cleanup runs once after an upgrade on eligible commands so old shell hooks never linger.

For example: Maya's `~/.zshrc` is a symlink with 40 personal lines and one PDD auto-switch block. Running `pdd accounts auto off` removes only that block, keeps the symlink target and permissions intact, and returns `removed_paths` containing `~/.zshrc`.
