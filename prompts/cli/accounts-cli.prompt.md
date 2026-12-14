# Cloud accounts CLI

Runs the `pdd accounts` commands to add, import, list, inspect, switch, configure policy, explain rotation, reset, share, and sync Codex, Claude Code, and Antigravity (`agy`) Cloud seats.

Developers often rotate across several coding-agent seats on one machine. Mixing Cloud credentials into personal agent folders, spending a reset credit by mistake, or printing a token can break a personal setup or waste quota.

**In short**
- Starts when a person runs any `pdd accounts` command, or when a normal command runs a one-time cleanup of old shell blocks.
- Limits: refuses Claude tokens within 60 seconds of expiry, skips silent sync when a ready lease has more than 15 minutes left, and raises expiry alerts at 24 hours, 3 hours, and 45 minutes.
- When it says no: it exits with `1` or `2`, prints a redacted next step, and leaves personal agent folders untouched.

![Inputs, outputs and dependencies of cli/accounts-cli](accounts-cli.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `run_accounts_cli` | `{ command_id, operands: text[], options, cwd, env }` | `{ exit_code: int, message: text }` | `invalid_args`, `provider_ambiguous`, `symlink_refused`, `expired_local_login` | `login-pool.cloud_accounts_request`, `login-pool.lease_cloud_account`, `codex-seat-visibility.summarizeCodexRuntimeStatus`, `secret-redaction.redactSecrets`, `fs.read`, `fs.write`, `process.spawn` |
| `render_accounts_table` | `{ accounts, pending_invites, active, live_seats, color: bool }` | `{ text: text }` | — | `secret-redaction.redactSecrets` |
| `summarize_accounts_reset_status` | `{ accounts, now_ms: int }` | `{ reset_credits, billing_issues, expiry_alerts, recommended_next_reset? }` | — | — |
| `cleanup_installed_auto_switch_blocks` | `{ env }` | `{ removed_paths: text[] }` | — | `fs.read`, `fs.write` |

## External ports

- `fs.read` takes `{ path }`. A Codex OAuth read returns the contents of `auth.json`.
- `fs.write` takes `{ path, content }`. A failed write returns `{ ok: false, error }`.
- `process.spawn` takes `{ command, args, env }`.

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

**PDD keeps Cloud credentials in managed homes.** PDD never wraps or aliases stock `codex` or `claude`. The Codex import rule below governs changes to the source login. Every user-visible message is redacted before terminal color is applied. When PDD Cloud answers HTTP `401`, the message adds a recovery hint naming which auth token source was tried without printing any token.

When a label exists on more than one provider and `--provider` is omitted, any seat command says no with exit `2` so the wrong seat is never touched. For example: Maya has a seat named `work` on both Codex and Claude and runs `pdd accounts show work`; the command says no with `provider_ambiguous` and exit `2`.

## Running commands and showing seats

### `run_accounts_cli`

A person runs one `pdd accounts` command to enroll, inspect, choose, sync, share, or reset Cloud seats, or to clean up old shell hooks. The answer is `{ exit_code, message }`, and `stdout` stays empty when `message` is empty (such as during `sync --quiet`).

**Single-use refresh tokens and usage-reset credits stay protected at every step.**

- `add`: signs in with Codex, interactive Claude setup (requiring a terminal unless a token is piped), or Antigravity inside a private `0700` temporary folder and sweeps any abandoned temporary folders from earlier runs. It checks Codex usage with a scrubbed copy so the refresh token is never spent early, uploads the validated seat to PDD Cloud, and deletes temporary plaintext files at once. Supports repeated interactive enrollment (`--loop`), email-based labels with `-2`/`-3` collision suffixes, upfront sharing (`--with`), replacing a seat (`--replace`) while keeping existing shares, and turning off default Codex interpreter access with `--no-interpreter`.
- `import`: validates local Codex OAuth files, Claude login files, or Antigravity token files and macOS Keychain entries. For Codex, read `auth.json` from the stock Codex home (`~/.codex` or a stock `CODEX_HOME` override) or the directory supplied by `--from`. When `--from` names a file, read that file directly. A successful `POST /v1/accounts` through the login pool confirms the upload. Clear the source file's `tokens.refresh_token` to `""` only if the current token still matches the uploaded token. Leave other credential fields intact. If the source now holds a different nonempty refresh token, preserve the entire file and show the scrub warning. This applies when Cloud returns `already_enrolled: true`, the seat is `cooling`, or the post-upload lease fails. Attempt `codex app-server daemon stop` with `CODEX_HOME` set to the stock Codex home used for the import, even if the scrub fails. The managed Codex home follows the lease materialization rules. When Cloud rejects the upload with HTTP `403`, exit `1`. A failed upload leaves the source bytes and daemon alone and makes no lease request.
- If PDD cannot confirm the Codex source was scrubbed after upload, show `Warning: Could not clear refresh_token from {path}. Stock codex may sign this seat out if it refreshes the token.` Replace `{path}` with the source file path. A scrub refusal by itself leaves the exit code at `0`, including in the `Already enrolled as` result. A separate `--with` sharing failure keeps its failure exit code and includes the scrub warning. For a new enrollment whose lease is unavailable, the result still says `lease pending`.
- `list`, `show`, `status`, and `why`: `list` fetches fresh seat status from PDD Cloud and falls back once to cached status with a staleness note if refresh fails. `show` displays one seat's details, showing the provider email only to the owner (`owner only` for borrowed seats, `unavailable` if missing) and Codex `Interpreter: on` or `off`. `status` prints sanitized single-line summaries for `PDD Cloud Accounts`, optional `Running pdd-codex`, `Active Seats`, read-only `Reset Credits`, `Expiry Alerts`, and `Action Required` (or JSON with `--json`), including compact extra-credits visibility (showing the balance to everyone who can see the seat, also when extra credits are off) and `reset_credits_mode` when set to `auto` or `expiring_only`. `why [--provider codex|claude|agy] [--json]` calls `GET /v1/accounts` and explains each seat's rotation rank using `rotation_advisory.badge`, optional `rotation_advisory.rotation_score`, `drain_first`, `safe_to_reset`, `funding_mode`, and `reset_credits_mode`.
- `use`, `next`, `sync`, `policy`, and `interpreter`: `use LABEL [--provider codex|claude|agy] [--pin]` sets a soft preference (`auto_rotate: true`) on a ready seat so future launches auto-rotate if it cools, while refusing `paused` and `reauth_required` seats. Passing `--pin` or selecting an already-cooling seat hard-pins it (`auto_rotate: false` and `pinned_while_cooling: true`, completing omitted reply state from the validated account list). A cooling pin clears when Cloud reports the seat ready again or when switching or removing seats; legacy `auto_rotate: false` entries without a boolean `pinned_while_cooling: true` marker never invent a pin. `next` switches to the next ready Codex or Claude seat; asking for `next` on Antigravity exits `2` and points to `pdd agy --account LABEL`. `sync --quiet` returns immediately with zero network calls when inactive or when the cached ready lease has more than 15 minutes left and intact files. `policy LABEL [--provider codex|claude|agy] [--extra-credits on|off] [--shared-extra-credits on|off] [--reset-credits auto|expiring|manual] [--daily-cap AMOUNT] [--balance-floor AMOUNT] [--json]` displays current policy when no flags are given or sends `PATCH /v1/accounts/{account_id}/policy` (mapping `expiring` to `expiring_only`) when flags are provided. The body nests `--extra-credits`, `--shared-extra-credits`, `--daily-cap`, and `--balance-floor` inside `paid_credits_policy` as `enabled`, `allow_shared_overage`, `max_daily_spend_delta`, and `min_balance_floor`, and puts the mode at the top level as `reset_credits_mode`; Cloud rejects any other top-level field. `interpreter` turns Codex interpreter access `on` or `off` for a seat.
- `reset` and sharing (`share`, `unshare`, `accept`, `leave`, `remove`, `log`): `reset` is Codex-only, requires terminal confirmation unless `--yes` is passed, supports `--dry-run`, blocks real resets during automated agent steps when policy forbids them, and updates `accounts-state.json` on success. Sharing commands manage invites, access, removal, and audit logs.
- `auto off` and `auto status`: check or remove old shell auto-switch blocks through `cleanup_installed_auto_switch_blocks`.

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

### `summarize_accounts_reset_status`

Computes read-only reset-credit counts, billing issues, expiry alerts, and an advisory next-reset hint from the account list at `now_ms`.

**It never changes any seat and never invents counts when server metadata is absent.** Alerts group upcoming expiries into `24h`, `3h`, and `45m` windows.

For example: a reset credit expiring in 2 hours lands in the `3h` expiry alert bucket, while a seat without credit metadata contributes zero credits and no error.

### `cleanup_installed_auto_switch_blocks`

Inspects `~/.zshrc`, `~/.bashrc`, and `fish/config.fish` and atomically removes exact whole-line `# >>> pdd accounts auto >>>` through `# <<< pdd accounts auto <<<` blocks, returning `removed_paths`.

**Only exact PDD auto-switch blocks are removed, while symlinks, file permissions, and every other line stay unchanged.** Fail-open cleanup runs once after an upgrade on eligible commands so old shell hooks never linger.

For example: Maya's `~/.zshrc` is a symlink with 40 personal lines and one PDD auto-switch block. Running `pdd accounts auto off` removes only that block, keeps the symlink target and permissions intact, and returns `removed_paths` containing `~/.zshrc`.
