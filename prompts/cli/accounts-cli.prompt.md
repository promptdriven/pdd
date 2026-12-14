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
| `run_accounts_cli` | `{ command_id, operands: text[], options, cwd, env, stdin_text?, stdin_is_tty? }` | `{ exit_code: int, message: text, stderr: text }` | `invalid_args`, `symlink_refused`, `expired_local_login` | `http.accounts_request`, `login-pool.lease_cloud_account`, `codex-seat-visibility.summarizeCodexRuntimeStatus`, `secret-redaction.redactSecrets`, `credentials.read_bundle`, `fs.lock`, `fs.unlink_shared_lease`, `fs.clear_reauth` |
| `render_accounts_table` | `{ accounts, pending_invites, active, live_seats, color: bool }` | `{ text: text }` | — | `secret-redaction.redactSecrets` |
| `summarize_accounts_reset_status` | `{ accounts, now_ms: int }` | `{ reset_credits, billing_issues, expiry_alerts, recommended_next_reset? }` | — | — |
| `cleanup_installed_auto_switch_blocks` | `{ env }` | `{ removed_paths: text[] }` | — | `fs.read`, `fs.write` |

## External ports

- `credentials.read_bundle` — `{ provider }` → `{ bundle }`
- `fs.lock`
- `fs.read`
- `fs.write`
- `fs.unlink_shared_lease` — `{ provider, value: null }` → `{ ok: bool }`
- `fs.clear_reauth` — `{ account_id, value: null }` → `{ ok: bool }`
- `http.accounts_request` — `{ method, path, body?, env }` → `{ status, data }` via the login pool's `cloud_accounts_request`
- `process.spawn`

## Dependencies

- [Cloud accounts and login pool](login-pool.prompt.md)
- [Claude launcher shared lease](pdd-claude.prompt.md#acquire_shared_claude_session)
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

### Choosing a seat by label or ID

**The shared seat lookup requires a unique match before a command can act on a visible seat.** It applies to `use`, `share LABEL`, `show`, `interpreter`, `pause`, `unpause`, `unshare LABEL`, `leave`, `remove`, `log`, `policy`, and `reset`. These commands read `GET /v1/accounts` with a `30000` ms timeout. They trim the target, exclude revoked seats, and apply any supplied `--provider` filter. `interpreter` always looks up Codex seats. An exact `account_id` takes priority. For labels, an exact match takes priority over ASCII case-insensitive matches, followed by the existing fallback for sanitized labels. A single match in the best tier resolves the seat. The `share --all` and `unshare --all` forms enumerate owned seats.

The account list, seat detail, and seat mutation requests go through `http.accounts_request`. The list response has `status` and `data.accounts`. The login pool applies request timeouts.

If the best matching labels span providers and `--provider` was omitted, the seat resolver reports `ambiguous_provider`. For Codex and Claude, the message is `Account label "example-seat" exists for multiple providers (codex, claude). Pass --provider codex or --provider claude.`

If the best matching labels identify multiple seats that all share one provider, the seat resolver reports `ambiguous_account`, with or without `--provider`. The message is `Account label "<label>" matches multiple seats for provider "<provider>": <matches>. Re-run with the intended account_id.` Each comma-separated match is shown as `<owner> (<account_id>)`. Use `you` for a seat the caller owns, the shared seat's `owner_login` when available, and `unknown owner` when a shared seat has no owner login. For example, the matches can read `you (acc_owned), owner-b (acc_shared)`.

For either resolver error, `run_accounts_cli` returns a normal CLI result with `exit_code: 2` and the text above in `message`, before any mutation or seat detail request. The CLI prints that message to stderr. In these messages, labels, providers, owner logins, and account IDs appear on one line with ANSI CSI sequences removed and whitespace and ASCII control characters collapsed to spaces. Matching uses the original lookup values.

`accept` sends an explicit `inv_` ID directly. For other operands it uses the first pending invite with a matching invite ID, account ID, exact label, or sanitized label. If that match supplies an invite ID, `accept` sends it. Otherwise it sends the trimmed operand. `add --replace` and `import --replace` look for the first owned, non-revoked seat with the enrollment provider and an ASCII case-insensitive label match.

## Running commands and showing seats

### `run_accounts_cli`

A person runs one `pdd accounts` command to enroll, inspect, choose, sync, share, or reset Cloud seats, or to clean up old shell hooks. The answer includes `{ exit_code, message, stderr }`. `stdout` stays empty when `message` is empty (such as during `sync --quiet`). The enrollment source supplies the validated credential bundle. The Cloud request carries the HTTP method, path, optional body, and environment. Interactive duplicate resolution reads the choice from the terminal input.

**Single-use refresh tokens and usage-reset credits stay protected at every step.**

- `add`: signs in with Codex, interactive Claude setup (requiring a terminal unless a token is piped), or Antigravity inside a private `0700` temporary folder and sweeps any abandoned temporary folders from earlier runs. It checks Codex usage with a scrubbed copy so the refresh token is never spent early, uploads the validated seat to PDD Cloud, and deletes temporary plaintext files at once. Supports repeated interactive enrollment (`--loop`), email-based labels with `-2`/`-3` collision suffixes, upfront sharing (`--with`), replacing a seat (`--replace`) while keeping existing shares, and turning off default Codex interpreter access with `--no-interpreter`.
- `import`: validates local Codex OAuth files, Claude login files, or Antigravity token files and macOS Keychain entries. For Codex, it removes the refresh token from the source file only after the local Cloud lease is saved and any stale daemon in that folder is stopped, so a later stock `codex` run cannot invalidate the Cloud seat.
- `list`, `show`, `status`, and `why`: `list` fetches fresh seat status from PDD Cloud and falls back once to cached status with a staleness note if refresh fails. `show` displays one seat's details, showing the provider email only to the owner (`owner only` for borrowed seats, `unavailable` if missing) and Codex `Interpreter: on` or `off`. `status` prints sanitized single-line summaries for `PDD Cloud Accounts`, optional `Running pdd-codex`, `Active Seats`, read-only `Reset Credits`, `Expiry Alerts`, and `Action Required` (or JSON with `--json`), including compact extra-credits visibility (showing the balance to everyone who can see the seat, also when extra credits are off) and `reset_credits_mode` when set to `auto` or `expiring_only`. `why [--provider codex|claude|agy] [--json]` calls `GET /v1/accounts` and explains each seat's rotation rank using `rotation_advisory.badge`, optional `rotation_advisory.rotation_score`, `drain_first`, `safe_to_reset`, `funding_mode`, and `reset_credits_mode`.
- `use`, `next`, `sync`, `policy`, and `interpreter`: `use LABEL [--provider codex|claude|agy] [--pin]` sets a soft preference (`auto_rotate: true`) on a ready seat so future launches auto-rotate if it cools, while refusing `paused` and `reauth_required` seats. Passing `--pin` or selecting an already-cooling seat hard-pins it (`auto_rotate: false` and `pinned_while_cooling: true`, completing omitted reply state from the validated account list). A cooling pin clears when Cloud reports the seat ready again or when switching or removing seats; legacy `auto_rotate: false` entries without a boolean `pinned_while_cooling: true` marker never invent a pin. `next` switches to the next ready Codex or Claude seat; asking for `next` on Antigravity exits `2` and points to `pdd agy --account LABEL`. `sync --quiet` returns immediately with zero network calls when inactive or when the cached ready lease has more than 15 minutes left and intact files. `policy LABEL [--provider codex|claude|agy] [--extra-credits on|off] [--shared-extra-credits on|off] [--reset-credits auto|expiring|manual] [--daily-cap AMOUNT] [--balance-floor AMOUNT] [--json]` displays current policy when no flags are given or sends `PATCH /v1/accounts/{account_id}/policy` (mapping `expiring` to `expiring_only`) when flags are provided. The body nests `--extra-credits`, `--shared-extra-credits`, `--daily-cap`, and `--balance-floor` inside `paid_credits_policy` as `enabled`, `allow_shared_overage`, `max_daily_spend_delta`, and `min_balance_floor`, and puts the mode at the top level as `reset_credits_mode`; Cloud rejects any other top-level field. `interpreter` turns Codex interpreter access `on` or `off` for a seat.
- `reset` and sharing (`share`, `unshare`, `accept`, `leave`, `remove`, `log`): `reset` is Codex-only, requires terminal confirmation unless `--yes` is passed, supports `--dry-run`, blocks real resets during automated agent steps when policy forbids them, and updates `accounts-state.json` on success. Sharing commands manage invites, access, removal, and audit logs.
- `leave` sends `POST /v1/accounts/{account_id}/leave` with `{}` for the resolved seat. It exits `0` on success and reports `Left shared account "<label>".`. `remove` sends `DELETE /v1/accounts/{account_id}` for the resolved seat. It exits `0` on success and reports `Removed account "<label>".`. Both requests use a `20000` ms timeout.
- `auto off` and `auto status`: check or remove old shell auto-switch blocks through `cleanup_installed_auto_switch_blocks`.

When an account change takes effect for Claude, the next bare `pdd claude` asks Cloud for a fresh lease. `use`, `next`, `pause`, `unpause`, `leave`, `remove`, `add`, `add --replace`, `import`, and `accept` clear the shared Claude `lease.json` when they affect Claude. The same rule covers other changes to Claude seat eligibility or credit eligibility for this user. A replacement that deletes the old seat clears its cached lease even when the new upload fails. If an accepted invite's provider cannot be resolved, clear the Claude cache as a precaution. An unsuccessful command that made no seat change leaves the cache alone.

`pause LABEL` resolves the label and provider from `GET /v1/accounts` and sends `POST /v1/accounts/{account_id}/pause` with an empty JSON object. A successful pause response may have an empty body. The local cache cleanup follows the successful response.

The account command uses the parent Claude runtime lock and the launcher's safe-path rules to clear both current `v2/lease.json` and legacy `lease.json`. Once invalidation succeeds, a later launch sees the updated seat selection and cannot reuse the invalidated record. If local cache cleanup fails, the command preserves its primary result and prints `Warning: could not clear the shared <provider> lease cache.\n` to `stderr`, substituting `claude` or `agy` and omitting paths and underlying error text. An otherwise successful command exits with `0`. Cache invalidation preserves pinned Claude leases, live session settings files for all providers, and personal settings. Antigravity invalidation still applies independently.

`add --replace`, `import --replace`, and interactive `[r]eplace` update an existing owned seat of the same provider in place. The command identifies the owned seat before uploading a replacement. It sends `POST /v1/accounts/{account_id}/credentials` with `{ provider, bundle, plan }`, plus `interpreter_enabled` when supplied and `approve_agy_setup: true` on an approved Antigravity setup retry. An HTTP `200` with `{ account, replaced: true }` keeps the same account ID and existing shares. The command sends invitations only for newly requested recipients, clears the local sign-in mark for that account ID, and invalidates the provider's shared runtime lease where applicable.

Without `--replace`, an interactive upload with an explicit label starts with `POST /v1/accounts`. When that upload returns a duplicate-label conflict, the command uses the account list from this invocation to resolve the owned seat. If it has no list yet, it sends `GET /v1/accounts` before offering `[r]eplace`. A list from a separate command invocation cannot resolve the conflict. The credentials `POST` follows the person's replacement choice.

For Codex, an in-place replacement sends `interpreter_enabled: false` only when the person passed `--no-interpreter`. An omitted flag preserves the seat's existing setting. A new Codex seat still defaults to `interpreter_enabled: true`. Matching an owned seat's label ignores case. Antigravity uses the bundle's `id_token_email` to find the existing seat when no label was given. The request plan is `max` for Claude and `unknown` for Antigravity. The Antigravity bundle contains the provider's nested `token` object.

In `add --loop --replace`, a confirmed replacement advances a numbered label on its first successful use in the current loop even when Cloud returns an existing account ID. For example, consecutive replacements of `fixture-1` and `fixture-2` target each label once. A repeat of a sign-in already recognized in that loop follows the existing duplicate handling.

The command uses the older `DELETE` and `POST /v1/accounts` replacement flow only for HTTP `405` or a route-level HTTP `404` indicating the credentials route is unavailable. A plain `Not Found` route response can trigger fallback. Cloud also sends a generic route error as `{"detail":{"error":"not_found","message":"Not Found"},"error":{"code":"not_found","message":"Not Found"},"code":"not_found","message":"Not Found"}`. This response triggers fallback. For HTTP `404`, only the known route response shapes authorize fallback. These are a plain route-miss string, a FastAPI response with only a generic `detail` string, the exact Cloud envelope above, and a response with an explicit top-level `route_not_found` or `endpoint_not_found` code and optional generic `message` or `detail` strings. Any extra fields or structures outside these shapes leave the seat untouched. An `error` array or an object with an additional nested `detail` blocks deletion even when the top-level text reads `Not Found`. An account error code such as `account_not_found` takes precedence over generic text anywhere in the response. The command leaves the seat untouched and exits with `1` if the `not_found` response lacks generic route text or includes account-specific text such as `Account not found` or `Account "acc_1" was not found.`. HTTP `400`, `403`, and `409` also exit with `1` without deleting or recreating the seat. These failures preserve the server's original error detail in the redacted message. For example, the detail `Not Found` stays `Not Found` in the message when the server gives that text with the `account_not_found` code. The older flow retains its existing share recovery behavior. After a successful legacy `DELETE`, every terminal recreation failure or skip reports that the original seat `was removed`. This includes a create conflict and declining or failing Antigravity setup. Any server error detail stays in the redacted message. The command retains the original label in the recovery hint and clears the deleted seat's shared cache.

For example: Maya runs `pdd accounts import --from ~/.claude/.credentials.json` with a Claude token that expires in 45 seconds. Because 45 seconds is within the 60-second safety margin, it says no with `expired_local_login` and uploads nothing.

It says no when:

- flags, operands, or provider rules are invalid, or `next --provider agy` is asked → `invalid_args`
- the shared lookup finds best label matches spanning providers and `--provider` is omitted → `ambiguous_provider`
- the shared lookup finds multiple best label matches within one provider → `ambiguous_account`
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
