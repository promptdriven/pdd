# Cloud accounts CLI

Runs the `pdd accounts` commands to add, import, list, inspect, switch, reset, share, and sync Codex, Claude Code, and Antigravity (`agy`) Cloud seats.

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
| `run_accounts_cli` | `{ command_id, operands: text[], options, cwd, env }` | `{ exit_code: int, message: text }` | `invalid_args`, `provider_ambiguous`, `symlink_refused`, `expired_local_login` | `login-pool.cloud_accounts_request`, `login-pool.lease_cloud_account`, `codex-seat-visibility.summarizeCodexRuntimeStatus`, `secret-redaction.redactSecrets` |
| `render_accounts_table` | `{ accounts, pending_invites, active, live_seats, color: bool }` | `{ text: text }` | — | `secret-redaction.redactSecrets` |
| `summarize_accounts_reset_status` | `{ accounts, now_ms: int }` | `{ reset_credits, billing_issues, expiry_alerts, recommended_next_reset? }` | — | — |
| `cleanup_installed_auto_switch_blocks` | `{ env }` | `{ removed_paths: text[] }` | — | `fs.read`, `fs.write` |

## External ports

- `fs.read`
- `fs.write`
- `process.spawn`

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

Maya enrolls a Codex seat with `pdd accounts add`. PDD runs `codex login` in a disposable `0700` temp folder, uploads the validated credentials under the label `maya-work`, and deletes the temp files right away. Next Maya runs `pdd accounts list` and sees `maya-work` grouped under Codex with `INTERPRETER` set to `on`. She runs `pdd accounts use maya-work`, and PDD pins that seat without touching `~/.codex/auth.json`. When she runs `pdd accounts status`, she sees `Active Seats`, `Reset Credits`, and `Expiry Alerts` with zero raw tokens printed.

## Rules shared across every account command

**Personal agent folders and stock agent commands stay untouched.** PDD never wraps or aliases stock `codex` or `claude`, and it leaves `~/.codex/auth.json` and `~/.claude/settings.json` alone during enrollment. Every user-visible string is redacted before terminal color is applied. When PDD Cloud answers HTTP `401`, the message adds a recovery hint naming which auth token source was tried without printing any token.

When a label exists on more than one provider and `--provider` is omitted, any seat command says no with exit `2` so the wrong seat is never touched. For example: Maya has a seat named `work` on both Codex and Claude and runs `pdd accounts show work`; the command says no with `provider_ambiguous` and exit `2`.

## Running commands and showing seats

### `run_accounts_cli`

A person runs one `pdd accounts` subcommand to manage seats, shares, leases, resets, or old shell blocks. The answer is `{ exit_code, message }`, and `stdout` stays empty when `message` is empty (such as during `sync --quiet`).

**Single-use refresh tokens and reset credits are protected at every step.**

- `add`: signs in through `codex login` (with optional `--device-auth`), interactive TTY `claude setup-token` (`COLUMNS=500`, failing fast without a TTY unless a token is piped), or `agy acp --login` inside a disposable `0700` temp home (sweeping abandoned temp homes on the next add). For Codex, it probes initial usage with a scrubbed copy carrying an empty `refresh_token`, uploads to `POST /v1/accounts`, and deletes temp plaintext files at once. Supports `--loop` on an interactive TTY, email-derived labels with `-2`/`-3` suffixes on collisions, `--replace` keeping existing user, team, org, and `github_user_id` shares, `--with` upfront validation that skips duplicate shares, and Codex-only `--no-interpreter` (new Codex seats default to `interpreter_enabled: true`).
- `import`: validates Codex OAuth bundles, Claude `settings.json` or `.credentials.json`, or stock `agy` token JSON and macOS Keychain entries. It scrubs `tokens.refresh_token` in the imported Codex source only after local lease materialization succeeds and any stale daemon in that folder is stopped, so a later stock `codex` run cannot invalidate the Cloud refresh token.
- `list`, `show`, `status`: `list` fetches `GET /v1/accounts?refresh=true` with one fallback to cached `GET /v1/accounts` (adding a staleness note on fallback). `show LABEL [--provider ...]` fetches `GET /v1/accounts/{id}` and shows owner-only `provider_email` (`owner only` for borrowed seats, `unavailable` with a next-sign-in hint if missing) and Codex `Interpreter: on` or `off`. `status [--json]` renders `PDD Cloud Accounts`, optional `Running pdd-codex`, `Active Seats`, read-only `Reset Credits`, `Expiry Alerts`, and `Action Required` as sanitized single lines.
- `use`, `next`, `sync`, `interpreter`, `reset`, and sharing (`share`, `unshare`, `accept`, `leave`, `remove`, `log`): `use` allows pinning a cooling Codex or Claude seat (`allow_cooling: true`, `auto_rotate: false`) or saving the default `active.agy` choice, while refusing `paused` and `reauth_required`. `next --provider agy` exits `2` and points to `pdd agy --account LABEL`. `sync --quiet` returns in `0 ms` with no network call when inactive or when the cached ready lease has more than 15 minutes left and intact files. `interpreter on|off LABEL [--provider codex]` calls `POST /v1/accounts/{id}/interpreter` with `{"enabled": bool}`. `reset LABEL [--credit-id ID] [--dry-run] [--yes]` is Codex-only, blocks real resets inside automated agent steps under a `reset: "never"` policy unless explicitly allowed, requires TTY confirmation unless `--yes`, and updates `accounts-state.json` on success.
- `auto off` and `auto status`: inspect or remove legacy shell auto-switch blocks through `cleanup_installed_auto_switch_blocks`.

For example: Maya runs `pdd accounts import --from ~/.claude/.credentials.json` with a Claude token that expires in 45 seconds. Because 45 seconds is within the 60-second safety margin, it says no with `expired_local_login` and uploads nothing.

It says no when:

- flags, operands, or provider rules are invalid, or `next --provider agy` is asked → `invalid_args`
- a label matches multiple providers and `--provider` is omitted → `provider_ambiguous`
- `--from` or any parent folder is a symlink (outside verified external dotfile symlinks for `auth.json`) → `symlink_refused`
- a short-lived Claude token expires within 60 seconds → `expired_local_login`

### `render_accounts_table`

Formats the account list for human terminal reading after redacting all metadata and before applying color.

**Every seat currently used by a live `pdd-codex`, `pdd-claude`, or `pdd-agy` process on this machine gets a `*` marker.** If no live session exists for a provider, the saved active seat in `accounts-state.json` gets the marker instead; cooling, paused, and `reauth_required` seats never get marked.

Rows are grouped as Codex, Claude, Antigravity (`agy`), then remaining providers alphabetically. Codex tables show `INTERPRETER` (`on` or `off`) right after `RC EXPIRES`, owned shared seats show `SHARED WITH`, and `agy` seats carrying `agy_quota_groups` show indented per-model-group sub-rows (`Gemini`, `Claude/GPT`). Within each group, marked active seats come first, then ready seats by soonest weekly reset and highest weekly quota left, then cooling by soonest return, draining, paused, and `sign in`.

For example: Maya has two ready Codex seats, one resetting Tuesday with 40% left and one resetting Thursday with 90% left; the Tuesday seat appears first because its weekly quota resets sooner.

### `summarize_accounts_reset_status`

Computes read-only reset-credit counts, billing issues, expiry alerts, and an advisory next-reset hint from the account list at `now_ms`.

**It never changes any seat and never invents counts when server metadata is absent.** Alerts bucket upcoming expiries into `24h`, `3h`, and `45m` windows.

For example: a reset credit expiring in 2 hours lands in the `3h` expiry alert bucket, while a seat without credit metadata contributes zero credits and no error.

### `cleanup_installed_auto_switch_blocks`

Inspects `~/.zshrc`, `~/.bashrc`, and `fish/config.fish` and atomically removes exact whole-line `# >>> pdd accounts auto >>>` through `# <<< pdd accounts auto <<<` blocks, returning `removed_paths`.

**Only exact PDD auto-switch blocks are removed, while symlinks, file permissions, and every other line stay unchanged.** Fail-open cleanup runs once after an upgrade on eligible commands so old shell hooks never linger.

For example: Maya's `~/.zshrc` is a symlink with 40 personal lines and one PDD auto-switch block; running `pdd accounts auto off` removes only that block, keeps the symlink target and permissions intact, and returns `removed_paths` containing `~/.zshrc`.
