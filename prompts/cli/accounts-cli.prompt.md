# Cloud accounts CLI

Runs the `pdd accounts` commands to add, import, list, verify, inspect, switch, configure policy, explain rotation, reset, share, and sync Codex, Claude Code, and Antigravity (`agy`) Cloud seats.

Developers often rotate across several coding-agent seats on one machine. Mixing Cloud credentials into personal agent folders, spending a reset credit by mistake, or printing a token can break a personal setup or waste quota.

**In short**
- Starts when a person runs any `pdd accounts` command, or when a normal command runs a one-time cleanup of old shell blocks.
- Limits: refuses Claude tokens within 60 seconds of expiry, skips silent sync when a ready lease has more than 15 minutes left, and raises expiry alerts at 24 hours, 3 hours, and 45 minutes. Quota is `old` after more than 15 minutes. Sign-in is `old` after token expiry, or after more than 24 hours when expiry is unknown.
- When it says no: it exits with `1` or `2`, prints a redacted next step, and leaves personal agent folders untouched.

![Inputs, outputs and dependencies of cli/accounts-cli](../../.pdd/cards/cli/accounts-cli.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `run_accounts_cli` | `{ command_id, operands: text[], options, cwd, env, stdin_text?, stdin_is_tty? }` | `{ exit_code: int, message: text, stderr: text }` | `invalid_args`, `provider_ambiguous`, `symlink_refused`, `expired_local_login` | `http.accounts_request`, `login-pool.prepare_upload_credentials`, `login-pool.lease_cloud_account`, `codex-seat-visibility.summarizeCodexRuntimeStatus`, `secret-redaction.redactSecrets`, `secret-redaction.rememberSecrets`, `credentials.read_bundle`, `fs.lock`, `fs.unlink_shared_lease`, `fs.clear_reauth`, `accounts_cloud.list`, `accounts_cloud.upload`, `accounts_state.read`, `accounts_state.write`, `clock.now`, `agy.sign_in`, `login-pool.cloud_accounts_request`, `fs.read`, `fs.write`, `process.spawn` |
| `render_accounts_table` | `{ accounts, pending_invites, active, live_seats, now_ms: int, color: bool }` | `{ text: text }` | — | `secret-redaction.redactSecrets` |
| `summarize_accounts_reset_status` | `{ accounts, now_ms: int }` | `{ reset_credits, billing_issues, expiry_alerts, recommended_next_reset? }` | — | — |
| `cleanup_installed_auto_switch_blocks` | `{ env }` | `{ removed_paths: text[] }` | — | `fs.read`, `fs.write` |

## External ports

- `credentials.read_bundle` — `{ provider }` → `{ bundle }`
- `fs.lock`
- `fs.read` takes `{ path }`. A Codex OAuth read returns the contents of `auth.json`.
- `fs.write` takes `{ path, content }`. A failed write returns `{ ok: false, error }`.
- `fs.unlink_shared_lease` — `{ provider, value: null }` → `{ ok: bool }`
- `fs.clear_reauth` — `{ account_id, value: null }` → `{ ok: bool }`
- `http.accounts_request` — `{ method, path, body?, env }` → `{ status, data }` via the login pool's `cloud_accounts_request`
- `process.spawn` takes `{ command, args, env }`.
- `clock.now` — `{}` → `{ now_ms: int }`
- `agy.sign_in` — `{ cwd, env }` → `{ bundle }`
- `accounts_cloud.list` — `{ refresh: bool }` → `{ status, accounts?, pending_invites? }`
- `accounts_cloud.upload` — `{ provider, label, bundle }` → `{ status, account?, already_enrolled? }`
- `accounts_state.read` — `{}` → `{ state }`
- `accounts_state.write` — `{ state }` → `{ state }`

## Dependencies

- [Cloud accounts and login pool](login-pool.prompt.md)
- [Claude launcher shared lease](pdd-claude.prompt.md#acquire_shared_claude_session)
- [Codex launcher shared lease](pdd-codex.prompt.md#acquire_shared_runtime_session)
- [Codex active seat visibility](codex-seat-visibility.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [AccountPool](../../contracts/accounts.md#accountpool)
- [AccountSeat](../../contracts/accounts.md#accountseat)
- [SeatLease](../../contracts/accounts.md#seatlease)
- [SeatVisibilityReport](../../contracts/accounts.md#seatvisibilityreport)
- [UsageLimitWindow](../../contracts/accounts.md#usagelimitwindow)
- [UploadPublicKey](../../contracts/accounts.md#uploadpublickey)
- [EncryptedUploadBundle](../../contracts/accounts.md#encrypteduploadbundle)

</details>

## One morning with Maya

Maya enrolls a Codex seat with `pdd accounts add`. PDD runs `codex login` in a private temporary folder, locks the validated credentials client-side before upload, uploads them under the label `maya-work`, and deletes the temporary files right away. Next Maya runs `pdd accounts list` and sees `maya-work` grouped under Codex as private (`Just You`) with `INTERPRETER` set to `disabled`. She runs `pdd accounts use maya-work`, and PDD pins that seat without touching `~/.codex/auth.json`. When she runs `pdd accounts status`, she sees `Active Seats`, `Reset Credits`, and `Expiry Alerts` with zero raw tokens printed.

## Rules shared across every account command

**PDD keeps Cloud credentials in managed homes.** PDD never wraps or aliases stock `codex` or `claude`. Every user-visible message is redacted before terminal color is applied. When PDD Cloud answers HTTP `401`, the message adds a recovery hint naming which auth token source was tried without printing any token.

### Choosing a seat by label or ID

**The shared seat lookup requires a unique match before a command can act on a visible seat.** It applies to `use`, `share LABEL`, `show`, `interpreter`, `pause`, `unpause`, `unshare LABEL`, `leave`, `remove`, `log`, `policy`, and `reset`. These commands read `GET /v1/accounts` with a `30000` ms timeout. They trim the target, exclude revoked seats, and apply any supplied `--provider` filter. An exact `account_id` takes priority. For labels, an exact match takes priority over ASCII case-insensitive matches, followed by the existing fallback for sanitized labels. A single match in the best tier resolves the seat. The `share --all` and `unshare --all` forms enumerate owned seats.

The account list, seat detail, and seat mutation requests go through `http.accounts_request`. The list response has `status` and `data.accounts`. The login pool applies request timeouts.

If the best matching labels span providers and `--provider` was omitted, the seat resolver reports `ambiguous_provider`. For Codex and Claude, the message is `Account label "example-seat" exists for multiple providers (codex, claude). Pass --provider codex or --provider claude.`

If the best matching labels identify multiple seats that all share one provider, the seat resolver reports `ambiguous_account`, with or without `--provider`. The message is `Account label "<label>" matches multiple seats for provider "<provider>": <matches>. Re-run with the intended account_id.` Each comma-separated match is shown as `<owner> (<account_id>)`. Use `you` for a seat the caller owns, the shared seat's `owner_login` when available, and `unknown owner` when a shared seat has no owner login. For example, the matches can read `you (acc_owned), owner-b (acc_shared)`.

For either resolver error, `run_accounts_cli` returns a normal CLI result with `exit_code: 2` and the text above in `message`, before any mutation or seat detail request. The CLI prints that message to stderr. In these messages, labels, providers, owner logins, and account IDs appear on one line with ANSI CSI sequences removed and whitespace and ASCII control characters collapsed to spaces. Matching uses the original lookup values.

`accept` sends an explicit `inv_` ID directly. For other operands it uses the first pending invite with a matching invite ID, account ID, exact label, or sanitized label. If that match supplies an invite ID, `accept` sends it. Otherwise it sends the trimmed operand. `add --replace` and `import --replace` look for the first owned, non-revoked seat with the enrollment provider and an ASCII case-insensitive label match.

## Running commands and showing seats

### `run_accounts_cli`

A person runs one `pdd accounts` command to check or manage Cloud seats. Both the bare `accounts` route and `accounts.list` are list commands. For either route, `--verify: true` selects the verification below before ordinary list handling. The answer includes `{ exit_code, message, stderr }`. `stdout` stays empty when `message` is empty (such as during `sync --quiet`). The enrollment source supplies the validated credential bundle. The Cloud request carries the HTTP method, path, optional body, and environment. Interactive duplicate resolution reads the choice from the terminal input.

#### Verifying enrolled seats now

**`pdd accounts --verify` and `pdd accounts list --verify` ask Cloud for live evidence for every visible enrolled seat.** Both forms accept `--json`. Other account subcommands reject `--verify` with exit `2`.

In `run_accounts_cli`, both `command_id: accounts` and `command_id: accounts.list` use this path when `options` contains `--verify: true`. Send one `POST /v1/accounts/verify` through `http.accounts_request` with body `{}` and a `30000` ms timeout. For the port call, pass `method: POST`, `path: /v1/accounts/verify`, `body: {}`, and `env` unchanged from the command input. The port returns the HTTP status in `status` and the reply object in `data`. The default checks live provider quota and credential use. Cloud may renew a credential as part of this check. The CLI does not request forced renewal, retry the verification request, fall back to a saved list, or write local account state. Verification uses the caller's existing access and keeps seats enrolled.

HTTP `200` with a valid `accounts` array exits `0`, including mixed outcomes and an empty array. Report each row in reply order. Use the Cloud outcome even when a local sign-in mark exists. A temporary failure leaves the reported account state as supplied. Only `refused` is a confirmed sign-in rejection. The four outcomes use these terminal labels and diagnostics:

| Cloud outcome | Terminal label | Diagnostic |
|---|---|---|
| `verified` | `verified` | none |
| `cooldown` | `cooldown` | `Provider quota or rate limit is active.` |
| `unverifiable` | `unverifiable` | `Could not complete the live check.` or, when skipped, `This seat is unavailable for a live check.` |
| `refused` | `sign in` | `Provider rejected sign-in. Sign in again.` |

The terminal output starts with `Live quota and sign-in check`. Each seat line shows its provider, label, outcome, and both check ages. Append `cached quota` to a seat line when Cloud marks the observation stale, even when the quota age is under 15 minutes. Apply the shared age units and `unknown` display to these times. An empty array prints `No enrolled seats to verify.` after the heading. Normalize provider and label to one line and apply the same secret redaction as the list.

JSON emits one object with an `accounts` array and no explanatory text on stdout. Use the [account summary](../../contracts/accounts.md#accountseat) with the four outcome values above in `verify_status`. Include `verify_error_code` and `verify_error_message` as `null` for success and the Cloud diagnostic category for any other result. The allowed codes are `quota_cooldown`, `verification_unavailable`, `verification_skipped`, `agy_oauth_invalid_grant`, `codex_invalid_grant`, and `credential_refused`. Render the static diagnostics from the table. Preserve the server's `stale` flag and use its `quota_checked_at` and `signin_verified_at` as the source for the two age fields. An explicit `null` remains unknown even when older legacy metadata has a timestamp. Normalize known times to UTC ISO form with milliseconds. Redact the output as on ordinary list and apply its owner-only email rule.

A transport failure or non-200 reply exits `1` and prints an error containing `Could not verify Cloud accounts.` to stderr with empty stdout. Keep the shared HTTP `401` recovery hint. HTTP `200` with a malformed verification result also exits `1` with the same error. Require each row to be an object with a nonempty account ID, label, provider and state, a recognized status, both nullable check times, and a boolean stale flag. Never turn an unknown status into a successful check.

#### Listing, enrolling, and managing seats

The Cloud list port represents the accounts endpoint with `refresh: true` for a live read and `refresh: false` for a saved read. A successful response supplies `accounts` and `pending_invites` at the top level. The upload port represents credential enrollment or replacement for the authenticated provider account. When the credential response has `replaced: true` or the enrollment response has `already_enrolled: true`, the Antigravity confirmation reads `Already enrolled as <label> — refreshed credentials. Existing shares remain active.` The local state ports represent `accounts-state.json` as an object with `active` selections keyed by provider and `reauth` marks keyed by seat ID. Each mark carries `marked_at` and may carry the Cloud `last_refresh_at` observed with the rejection.

**Single-use refresh tokens and usage-reset credits stay protected at every step.**

- `add`: signs in with Codex, interactive Claude setup (requiring a terminal unless a token is piped), or Antigravity inside a private `0700` temporary folder and sweeps any abandoned temporary folders from earlier runs. Before sending `POST /v1/accounts` or `POST /v1/accounts/{account_id}/credentials`, call `login-pool.prepare_upload_credentials` with `{ provider, bundle, env }` to lock the validated credential bundle with fail-closed RSA-4096 upload encryption; send `encrypted_bundle` (omitting plaintext `bundle`) whenever `mode` is `"encrypted"`, and exit `1` without calling `http.accounts_request` if encryption preparation fails. For a new Codex seat, send `{ label, provider: "codex", plan, encrypted_bundle, runtime_permission: "disabled", interpreter_enabled: false }` (or `bundle` only when `mode` is `"plaintext_loopback"`). For Claude and Antigravity seats, omit `runtime_permission` and `interpreter_enabled` from the `POST /v1/accounts` body (`{ label, provider, plan, encrypted_bundle }` or `{ label, provider, plan, bundle }`). During Claude `claude setup-token` enrollment, redact live stdout and stderr through `secret-redaction.redactSecrets`, register the extracted token with `secret-redaction.rememberSecrets`, and zeroize the local token buffer after upload so raw `sk-ant-oat...` tokens never appear in terminal output or returned messages. New seats default to private (`Just You`, no teammate sharing unless `--with` is passed) with Prompt Interpreter access `disabled`. Supports repeated interactive enrollment (`--loop`), email-based labels with `-2`/`-3` collision suffixes, upfront sharing (`--with`), and replacing a seat (`--replace`) while keeping existing shares.
- `import`: blocks active-chain Codex imports (`--provider codex`, including `--from` and `--replace`) before reading or modifying any local `auth.json` file or calling PDD Cloud or `process.spawn`: exit `2`, explain the dual-refresher `refresh_token_reused` hazard (sharing an active Codex refresh-token chain between stock `codex` and PDD Cloud can invalidate both sessions), and direct the user to run `pdd accounts add --provider codex`. For Claude login files and Antigravity token files (plus macOS Keychain entries), validate the local login, prepare the credential payload with `login-pool.prepare_upload_credentials`, and upload or replace using the same conflict, replacement, and legacy `DELETE` + `POST /v1/accounts` fallback rules below.
- `list`, `show`, `status`, and `why`: `list` fetches fresh seat status from PDD Cloud and falls back once to cached status with a staleness note if refresh fails. `list --json` prints one object with `accounts`, `pending_invites`, `active`, and `list_source`: `"live"` after a fresh refresh, `"saved"` after the fallback. In `--json` the staleness note goes to stderr so stdout stays plain JSON. `show` displays one seat's details, showing the provider email only to the owner (`owner only` for borrowed seats, `unavailable` if missing), Codex `Interpreter: disabled`, `owner_only`, or `pooled` (falling back to `on` or `off` from `interpreter_enabled` when an older server omits `runtime_permission`), and a `Checked:` line with the same text as the table's `CHECKED` cell. `status` prints sanitized single-line summaries for `PDD Cloud Accounts`, optional `Running pdd-codex`, `Active Seats`, read-only `Reset Credits`, `Expiry Alerts`, and `Action Required` (or JSON with `--json`), including compact extra-credits visibility (showing the balance to everyone who can see the seat, also when extra credits are off) and `reset_credits_mode` when set to `auto` or `expiring_only`. `why [--provider codex|claude|agy] [--json]` calls `GET /v1/accounts` and explains each seat's rotation rank using `rotation_advisory.badge`, optional `rotation_advisory.rotation_score`, `drain_first`, `safe_to_reset`, `funding_mode`, and `reset_credits_mode`.
- `use`, `next`, `sync`, `policy`, and `interpreter`: `use LABEL [--provider codex|claude|agy] [--pin]` sets a soft preference (`auto_rotate: true`) on a ready seat so future launches auto-rotate if it cools, while refusing `paused` and `reauth_required` seats. Passing `--pin` or selecting an already-cooling seat hard-pins it (`auto_rotate: false` and `pinned_while_cooling: true`, completing omitted reply state from the validated account list). A cooling pin clears when Cloud reports the seat ready again or when switching or removing seats; legacy `auto_rotate: false` entries without a boolean `pinned_while_cooling: true` marker never invent a pin. `next` switches to the next ready Codex or Claude seat; asking for `next` on Antigravity exits `2` and points to `pdd agy --account LABEL`. `sync --quiet` returns immediately with zero network calls when inactive or when the cached ready lease has more than 15 minutes left and intact files. `policy LABEL [--provider codex|claude|agy] [--extra-credits on|off] [--shared-extra-credits on|off] [--reset-credits auto|expiring|manual] [--daily-cap AMOUNT] [--balance-floor AMOUNT] [--json]` displays current policy when no flags are given or sends `PATCH /v1/accounts/{account_id}/policy` (mapping `expiring` to `expiring_only`) when flags are provided. The body nests `--extra-credits`, `--shared-extra-credits`, `--daily-cap`, and `--balance-floor` inside `paid_credits_policy` as `enabled`, `allow_shared_overage`, `max_daily_spend_delta`, and `min_balance_floor`, and puts the mode at the top level as `reset_credits_mode`; Cloud rejects any other top-level field.
- `interpreter <seat> <disabled|owner_only|pooled> [--provider codex|claude|agy] [--json]`: sets Codex Prompt Interpreter access independently of teammate sharing. Also accepts the unambiguous legacy `<on|off> <seat>` form when the second operand is not one of `disabled`, `owner_only`, or `pooled` (mapping `off` to `disabled` and `on` to `owner_only` so legacy `on` never pools a seat unexpectedly). Any other mode exits `2` (`invalid_args`) without calling Cloud. If `--provider` is `claude` or `agy`, or the resolved seat's provider is `claude` or `agy`, exit `2` with `Prompt Interpreter access is Codex-only today.` and send no mutation request. If the resolved seat has `is_owner: false` or Cloud returns HTTP `403`, exit `1` with `Only the account owner can change Prompt Interpreter access. Organization admins cannot change this switch.` Otherwise send `POST /v1/accounts/{account_id}/interpreter` with `{ runtime_permission: mode, enabled: mode != "disabled" }` without modifying teammate shares. On HTTP `200`, exit `0` and report the updated `runtime_permission` (or emit JSON `{ account_id, label, provider, runtime_permission, interpreter_enabled }` when `--json` is set). Sharing (`share`) and unsharing (`unshare`) teammates never alter `runtime_permission`.
- `reset` and sharing (`share`, `unshare`, `accept`, `leave`, `remove`, `log`): `reset` is Codex-only, requires terminal confirmation unless `--yes` is passed, supports `--dry-run`, blocks real resets during automated agent steps when policy forbids them, and updates `accounts-state.json` on success. A successful real reset clears the shared Codex lease cache only. Claude and Antigravity keep their lease files so live sessions can continue renewing them. Dry runs, declined confirmations, and unsuccessful resets leave the caches in place. Sharing commands manage invites, access, removal, and audit logs without altering `runtime_permission`.
- `leave` sends `POST /v1/accounts/{account_id}/leave` with `{}` for the resolved seat. It exits `0` on success and reports `Left shared account "<label>".`. `remove` sends `DELETE /v1/accounts/{account_id}` for the resolved seat, clears that provider's shared lease cache via `fs.unlink_shared_lease`, and exits `0` with `Removed account "<label>".`. If the delete response includes a positive `backup_retention_days` integer, also print `Encrypted backups expire after <backup_retention_days> days.`. When the removed seat's provider is `claude`, also print exact manual `claude.ai` revoke steps (open `https://claude.ai/settings` and revoke the OAuth session or connected CLI access for that login) followed by `Note: These instructions alone do not confirm upstream revocation until you complete them in Claude settings.`. Both requests use a `20000` ms timeout.
- `auto off` and `auto status`: check or remove old shell auto-switch blocks through `cleanup_installed_auto_switch_blocks`.

When Cloud accepts credentials from `add`, `add --replace`, or `import`, this machine clears the sign-in mark for that seat. The next list uses the Cloud state even if the renewal time did not advance. Accepting a share gives the borrower access to the seat. The same Cloud recovery evidence used by `list` determines whether a sign-in mark still applies to that seat.

A saved list is read-only. It can display a rejection in the saved reply and overlays current local marks, including marks for seats whose saved rows look healthy. A saved reply cannot create, clear, or prune a mark or overwrite the active selection. For example, a saved rejection may still show `sign in` after a successful replacement. The next healthy live reply shows `cooling` even when its check times are identical to the saved reply's times.

Live list and status updates reconcile against the current local state after the fetch. They preserve a rejection recorded while the request was in flight, including when the returned list omits its seat. Recording a rejection and reconciling the list cannot overwrite one another's local updates.

When an account change takes effect, the next unpinned launch for the affected provider asks Cloud for a fresh lease. `use`, `next`, `pause`, `unpause`, `leave`, `remove`, `add`, `add --replace`, `import`, `import --replace`, and `accept` clear the affected provider's shared lease through `fs.unlink_shared_lease`. Cache invalidation leaves running sessions in place. The same rule covers other changes to seat eligibility or credit eligibility for this user. A replacement that deletes the old seat clears its cached lease even when the new upload fails. If an accepted invite's provider cannot be resolved, clear the Antigravity, Claude, and Codex caches as a precaution. An unsuccessful command that made no seat change leaves the cache alone.

`pause LABEL` resolves the label and provider from `GET /v1/accounts` and sends `POST /v1/accounts/{account_id}/pause` with an empty JSON object. A successful pause response may have an empty body. The local cache cleanup follows the successful response.

Each account command uses the provider's runtime lock and safe-path rules before clearing cache files. For Claude, it clears both current `v2/lease.json` and legacy `lease.json`. For Codex, it clears shared `lease.json` and also clears shared `auth.json` when no live Codex session remains, preserving `auth.json` while a live sibling Codex session is running. Once invalidation succeeds, a later launch sees the updated seat selection and cannot reuse the invalidated record. If local cache cleanup fails, the command preserves its primary result and prints `Warning: could not clear the shared <provider> lease cache.\n` to `stderr`, substituting `codex`, `claude`, or `agy` and omitting paths and underlying error text. An otherwise successful command exits with `0`. Cache invalidation preserves pinned leases, live session settings and live sibling runtime auth files, and personal settings. Antigravity invalidation still applies independently.

`add --replace`, `import --replace` (for Claude and Antigravity), and interactive `[r]eplace` update an existing owned seat of the same provider in place. The command identifies the owned seat before uploading a replacement, prepares the credential payload through `login-pool.prepare_upload_credentials`, and sends `POST /v1/accounts/{account_id}/credentials` with `{ provider, encrypted_bundle, plan }` (or `{ provider, bundle, plan }` only when loopback plaintext was explicitly allowed), plus `interpreter_enabled` when supplied and `approve_agy_setup: true` on an approved Antigravity setup retry. An HTTP `200` with `{ account, replaced: true }` keeps the same account ID and existing shares. The command sends invitations only for newly requested recipients, clears the local sign-in mark for that account ID, and invalidates the provider's shared runtime lease where applicable.

Without `--replace`, an interactive upload with an explicit label starts with `POST /v1/accounts`. When that upload returns a duplicate-label conflict, the command uses the account list from this invocation to resolve the owned seat. If it has no list yet, it sends `GET /v1/accounts` before offering `[r]eplace`. A list from a separate command invocation cannot resolve the conflict. The credentials `POST` follows the person's replacement choice.

For Codex, an in-place replacement sends `interpreter_enabled: false` only when the person passed `--no-interpreter`; an omitted flag preserves the seat's existing setting. A new Codex seat defaults to `runtime_permission: "disabled"` and `interpreter_enabled: false` (private to the owner, with no teammate sharing unless `--with` is passed); Claude and Antigravity `POST /v1/accounts` bodies omit `runtime_permission` and `interpreter_enabled`. Matching an owned seat's label ignores case. Antigravity uses the bundle's `id_token_email` to find the existing seat when no label was given. The request plan is `max` for Claude and `unknown` for Antigravity. The Antigravity bundle contains the provider's nested `token` object.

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

Rows are grouped as Codex, Claude, Antigravity (`agy`), then any remaining providers alphabetically. Codex tables show `CREDITS` and then `INTERPRETER` (`disabled`, `owner_only`, or `pooled`, falling back to `on` or `off` from `interpreter_enabled` when an older server omits `runtime_permission`) after `RC EXPIRES`, owned shared seats show `SHARED WITH`, and `agy` seats with quota groups show indented sub-rows (`Gemini`, `Claude/GPT`). Within each group, marked active seats come first, then ready seats by soonest weekly reset and highest weekly quota left, then cooling by soonest return, draining, paused, and `sign in`.

For example: Maya has two ready Codex seats, one resetting Tuesday with 40% left and one resetting Thursday with 90% left. The Tuesday seat appears first because its weekly quota resets sooner.

**A known sign-in problem always shows as `sign in`, even when PDD Cloud still says `cooling` or `paused`.** A seat needs sign-in when Cloud says `reauth_required` or supplies a confirmed provider rejection code such as `agy_oauth_invalid_grant` or `refresh_token_invalidated`. A previous error in a transient `429` or `5xx` reply is diagnostic only. An unresolved local mark also wins over `ready`, `cooling`, and `paused`. When Cloud confirms sign-in recovery, the list uses the Cloud state and removes the mark on save. A quota timestamp on its own leaves the mark in place because the Cloud and local clocks may differ. A renewal dated more than 30 seconds in the future cannot clear it. A cooling pin stays saved while the same seat is still cooling in Cloud. The seat's `*` is hidden during `sign in` and returns when the mark clears and the pinned seat is still cooling.

### How old each seat check is

PDD Cloud checks each seat's quota and renews its sign-in on its own schedule. A seat can look fine while its numbers are hours old. **Every seat row ends with a `CHECKED` cell that says how long ago Cloud last checked its quota and last renewed its sign-in.**

- The current workstation time for both the age calculation and the recovery check is `now_ms` from `clock.now`, in Unix epoch milliseconds. Read it after the account list returns.
- The cell reads `quota <age> · sign-in <age>`, for example `quota 3m · sign-in 2h`. Use Cloud's `quota_checked_at` and `signin_verified_at` when supplied, including explicit `null` for unknown. With an older reply that omits these fields, use `quota_as_of` for quota and `last_refresh_at` (or `refreshed_at` when missing) for sign-in.
- Ages use whole units, rounded down: seconds under a minute (`45s`), minutes under an hour (`3m`), hours under a day (`2h`), then days (`3d`). A time in the future counts as `0s`.
- A missing or unreadable time shows `unknown`, for example `quota unknown · sign-in unknown`.
- `old` follows a part that is too old: `quota 20m old · sign-in 2h`. Quota is old after more than 15 minutes. Sign-in is old when the seat's access token expiry (`access_token_expires_at`) has passed. When the expiry is unknown, sign-in is old after more than 24 hours. An `unknown` time is never `old`, because there is nothing to judge.
- With color on, a cell with `old` is yellow.
- `old` never changes the STATUS word. `ready`, `cooling`, `paused`, and `sign in` keep their meaning.

For example: at 12:00 Maya's Antigravity seat has `quota_as_of` 11:40, `last_refresh_at` 10:00, and a token that expired at 11:00. Its cell reads `quota 20m old · sign-in 2h old`.

In `list --json` each seat also gets `quota_checked_at` and `signin_verified_at` (the time in UTC ISO form, or `null` when unknown), `quota_age_seconds` and `signin_age_seconds` (whole seconds, or `null` when unknown), and `stale` (`true` when either part is `old`, otherwise `false`). `show --json` adds the same five fields to its `account` object. Every other field keeps its name and meaning.

## Running Codex with terminal rotation

**A managed `pdd accounts codex` session starts with its own Codex home and without ambient Codex or OpenAI credentials.** Before running the child with that home, remove `OPENAI_API_KEY`, `OPENAI_BASE_URL`, `CODEX_API_KEY`, `CODEX_ACCESS_TOKEN`, `CODEX_CONNECTORS_TOKEN`, and `PDD_CODEX_GATEWAY_GRANT`.

### `summarize_accounts_reset_status`

Computes read-only reset-credit counts, billing issues, expiry alerts, and an advisory next-reset hint from the account list at `now_ms`.

**It never changes any seat and never invents counts when server metadata is absent.** Alerts group upcoming expiries into `24h`, `3h`, and `45m` windows.

For example: a reset credit expiring in 2 hours lands in the `3h` expiry alert bucket, while a seat without credit metadata contributes zero credits and no error.

### `cleanup_installed_auto_switch_blocks`

Inspects `~/.zshrc`, `~/.bashrc`, and `fish/config.fish` and atomically removes exact whole-line `# >>> pdd accounts auto >>>` through `# <<< pdd accounts auto <<<` blocks, returning `removed_paths`.

**Only exact PDD auto-switch blocks are removed, while symlinks, file permissions, and every other line stay unchanged.** Fail-open cleanup runs once after an upgrade on eligible commands so old shell hooks never linger.

For example: Maya's `~/.zshrc` is a symlink with 40 personal lines and one PDD auto-switch block. Running `pdd accounts auto off` removes only that block, keeps the symlink target and permissions intact, and returns `removed_paths` containing `~/.zshrc`.
