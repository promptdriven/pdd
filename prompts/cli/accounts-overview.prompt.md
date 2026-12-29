# Accounts Overview, Single-Seat Lookup & Local Time

Renders the unified `pdd accounts` overview (from 2-seat to 40+ seat pools), converts human-facing account timestamps to the user's local timezone with relative countdowns, validates single-seat lookup options (`pdd accounts <LABEL> [--fresh]` and `pdd accounts info <LABEL> [--fresh]`), and formats the 4-section `pdd accounts --help` page.

Developers with 2 to 40+ coding-agent seats need one obvious command (`pdd accounts`) that summarizes pool health at a glance, surfaces actionable warnings (re-auth fixes, expiring saved resets, pending team invites), sorts active and ready seats first, filters cleanly by provider or live activity, lets them inspect one seat naturally (`pdd accounts <LABEL>`), and shows every human timestamp in their local timezone while keeping `--json` exact UTC ISO-8601.

**In short**
- Starts when `pdd accounts` renders the overview, inspects one seat, formats a human CLI timestamp, or renders `pdd accounts --help`.
- Limits: zero file, network, or clock side effects inside the pure render/format operations; every `pdd accounts --help` line fits within `79` columns; `--json` outputs always keep exact UTC ISO-8601 timestamps untouched.
- When it says no: combining a bare seat `LABEL` with `--active` exits `2`; invalid `--provider` values outside `codex|claude|agy` exit `2`; reserved subcommand names never fall through to bare-label lookup.

![Inputs, outputs and dependencies of cli/accounts-overview](../../.pdd/cards/cli/accounts-overview.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `render_accounts_overview` | `{ accounts, pending_invites, active_by_provider, live_usage, now_ms: int, stale?: bool, provider_filter?: text, active_only?: bool, tz_offset_minutes?: int, now_tz_offset_minutes?: int, tz_label?: text, tz_offsets_by_iso?: object }` | `{ text: text, summary_lines: text[], attention_lines: text[], visible_labels: text[], json_pending_invites: object[] }` | `invalid_args` | — |
| `plan_interactive_reauth` | `{ accounts, provider_filter?: text, active_only?: bool, live_usage?: object, stdin_is_tty: bool, stdout_is_tty: bool, json?: bool, quiet?: bool, verify?: bool, env?: object, answer?: text }` | `{ should_prompt: bool, prompt_text?: text, eligible_seats: object[], accepted: bool, progress_lines: text[], exit_code: int }` | — | — |
| `format_local_human_time` | `{ iso: text, now_ms: int, tz_offset_minutes?: int, now_tz_offset_minutes?: int, tz_label?: text }` | `{ text: text, utc_iso: text }` | — | — |
| `resolve_accounts_lookup` | `{ label?: text, fresh?: bool, verify?: bool, active?: bool, provider?: text }` | `{ mode, live_verify: bool, label?: text, provider?: text, active_only: bool }` | `invalid_args` | — |
| `merge_single_seat_verification` | `{ resolved_account, detail_account, verify_accounts }` | `{ account }` | `invalid_account`, `verify_failed` | — |
| `format_accounts_help` | `{}` | `{ text: text, sections: text[], max_line_width: int }` | — | — |

## Dependencies

- [Shared secret redaction](secret-redaction.prompt.md)

</details>

## Overview, lookup, and local time from start to end

Maya has 42 Codex seats and 2 Claude seats in her team pool. Running `pdd accounts` prints a freshness line (`Cached (3m ago) — run pdd accounts --fresh for live check`), a compact `Pool Summary` (one line per provider, capping live panes like `4 active (cx1, cx4, cx7 +1)` and showing saved reset counts), an actionable `⚠ Attention` block (listing owned re-auth fix commands, expiring saved resets in her local timezone with countdown, and pending team invites), and the priority-sorted seat table (`● active` panes first, then `◆ default`/`◆ pinned`, then `ready` seats in optimizer pick order, then `cooling`, `draining`, `paused`, and `sign in`). Running `pdd accounts --provider claude` or `pdd accounts --active` filters to matching seats. Running `pdd accounts --fresh` runs live provider verification (keeping `--verify`, `list`, `status`, `show`, and `whoami` working quietly). Running `pdd accounts cx4 --fresh` or `pdd accounts info cx4 --fresh` opens the single-seat card with live check status.

## Unified Overview

### `render_accounts_overview`

Validates `provider_filter` (when present, must be `codex`, `claude`, or `agy`; otherwise `invalid_args`).

1. **Freshness header** (top line when accounts exist):
   - Computes the newest check age across visible accounts using `quota_checked_at` or `quota_as_of` relative to `now_ms` (clamped `>= 0`).
   - Formats compact age (`0s`, `45s`, `3m`, `2h`, `4d`).
   - When `stale` is `true`: `Cached (<age> ago, saved snapshot) — run pdd accounts --fresh for live check` (or `Cached (saved snapshot) — run pdd accounts --fresh for live check` if no check time exists).
   - Otherwise: `Cached (<age> ago) — run pdd accounts --fresh for live check` (or `Cached — run pdd accounts --fresh for live check` if no check time exists).
2. **Filtering**:
   - If `provider_filter` is set, keep only accounts whose `provider` matches `provider_filter`.
   - If `active_only` is `true`, keep only accounts with `live_usage[provider][account_id].count >= 1` (`● active`).
   - Human `⚠ Attention` pending invites apply the same filters: when `active_only` is `true`, suppress all pending invites; when `provider_filter` is set, keep only pending invites whose `provider == provider_filter`; always deduplicate pending invites against the complete unfiltered `accounts` list.
   - If the unfiltered pool is empty, print `No Cloud accounts enrolled. Run pdd accounts add or pdd accounts import.`
   - If filters exclude all accounts, print `No active Cloud seats right now.` (when `active_only`) or `No enrolled <provider> Cloud accounts.` (when `provider_filter` only).
3. **Compact `Pool Summary`** (shown whenever filtered accounts are non-empty):
   - Heading line `Pool Summary`, followed by one 2-space-indented line per provider present in the filtered pool (ordered `Codex`, `Claude`, `Antigravity`, then other providers alphabetically):
   - Format: `  <Provider>: <total> seat[s] · <ready> ready[ · <cooling> cooling][ · <reauth> reauth][ · <paused> paused][ · <draining> draining][ · <N> active (<l1>, <l2>, <l3>[ +<rest>])][ · <R> saved reset[s]]`
   - Omit secondary segments whose count is `0` (always include `<total> seat[s]` and `<ready> ready`).
   - Active panes segment (`active`) counts total live panes across distinct active `(provider, account_id)` seats in that provider (never double-counting duplicate rows for the same seat identity), lists up to 3 active seat labels in table priority order (preserving duplicate labels belonging to distinct active seat IDs), and appends ` +<remaining>` when more than 3 distinct active seat IDs are live (for example `4 active (cx1, cx4, cx7 +1)`).
   - Saved resets segment sums available saved reset credits across distinct `(provider, account_id)` non-`reauth_required` seats in that provider (never double-counting duplicate rows for the same seat identity).
4. **Actionable `⚠ Attention` block** (omitted completely when there are zero items):
   - Heading line `⚠ Attention`, followed by bullet lines (`  • ...`) following one unified command-safety and display-bounding rule across every category: every remote display field (`label`, `provider`, `invite_id`, `owner_login`) is sanitized onto one line and strictly bounded to `<= 64` characters total (including `...` when truncated), and an executable command is emitted ONLY when the raw target identity is valid, supported, `<= 64` characters (never truncating an executable identifier into a different target), a portable shell-safe bare identifier (ASCII `[A-Za-z0-9._:-]`, not starting with `-`, `<= 64` chars, needing zero quoting across POSIX shells, PowerShell, and Windows `cmd.exe`, and unchanged by sanitization or secret redaction), and unambiguous across the full unfiltered pool/invite list; otherwise suppress the executable command completely (never emit POSIX shell-redirection placeholders like `<label>`, `<provider>`, `<seat>`, or `<invite-id>` in a runnable Attention command) and give plain non-executable guidance:
     - **Owned seats requiring re-authentication** (display list capped at 5 seats with `+N more — run pdd accounts status for full list`): a seat is eligible for an executable replacement command ONLY when it has an exact supported raw provider (`codex`, `claude`, `agy`), a nonblank untrimmed `account_id` that is globally unique across the full unfiltered `accounts` list, a `(provider, label)` that is unique (both ASCII case-insensitively and by sanitized label `[a-z0-9._-]+`) across the full unfiltered `accounts` list (even when filters like `--active` hide a colliding seat) and does not collide with another seat's `account_id`, and a safe label (`<= 64` chars, unchanged by trimming, label sanitization `[a-z0-9._-]+`, and secret redaction, and not starting with `-`). Never emit `--replace` without `--label`:
       - For **1 owned seat**: keep the single-line format. If eligible, emit `Re-sign in your seat (<label>[ — <reason>]): pdd accounts add --provider <provider> --label <safe_label> --replace[  (sign-in email: <email>)]`. If the provider is supported but the seat fails any safety check above, emit `Re-sign in your seat (<label>[ — <reason>]): select an unambiguous seat in pdd accounts status before replacing[  (sign-in email: <email>)]`. If the provider is unsupported, emit `Sign-in required for your seat (<label>[ — <reason>]).[  (sign-in email: <email>)]`.
       - For **2+ owned seats**: when at least one seat has a supported provider, emit `Re-sign in your seats:` followed by one indented line per shown seat (up to 5 seats in table order, appending `+<N> more — run pdd accounts status for full list` when more than 5 owned seats need sign-in). Each shown seat formats `<seat_display>` as `<label>` with optional `(<email>; <reason>)`, `(<email>)`, or `(<reason>)`, followed by `: pdd accounts add --provider <provider> --label <safe_label> --replace` when eligible, OR `: select an unambiguous seat in pdd accounts status before replacing` when that seat fails the uniqueness, valid-`account_id`, safe-label, or supported-provider safety check. When zero seats have a supported provider, emit `Sign-in required for your seats (<labels>).`.
       - Pre-existing per-reason diagnostic hints are ALWAYS preserved verbatim as deduplicated `Hint: <hint>` lines for owned seats regardless of replacement-command eligibility (humanizing known reason codes like `refresh_token_reused` → `refresh token reused`, `refresh_token_invalidated` → `refresh token invalidated`, `oauth_not_allowed_for_organization` / `oauth_org_not_allowed` → `org OAuth not allowed`, or replacing `_` with spaces for other codes; falling back to `last_refresh_error` only for owned seats):
         - `refresh_token_reused` → `Hint: Check for older pdd versions or stock <provider> logins on machines sharing this seat.` (using `codex`, `claude`, or `agy`, defaulting to `codex`).
         - `refresh_token_invalidated` → `Hint: The provider ended this session (common on busy Team/Business workspaces or security sign-outs); re-authenticate with pdd accounts add --provider <provider> --label <label> --replace.` (with literal `<label>`).
         - `oauth_not_allowed_for_organization` / `oauth_org_not_allowed` → `Hint: Check organization/workspace OAuth settings.`
       - Borrowed-only `reauth_required` seats emit zero owner re-sign-in lines.
     - **Cooling seats** with a deliberate pin or `auto_rotate: false` (capped at 5 items with a `+N more` line): restrict executable `pdd accounts next --provider <provider>` commands strictly to exact supported providers (`codex`, `claude`, `agy`); deliberate pins instruct `Run `pdd accounts use` with a ready seat label to switch, or `pdd accounts next --provider <provider>` to clear the pin.` (no `<seat>` placeholder). For malformed or unsupported providers, suppress the executable command and instruct selecting a ready seat in `pdd accounts status`.
     - **Expiring saved reset credits** (capped at 5 items with a `+N more` line; available count `> 0` with `earliest_expires_at` within 30 days of `now_ms`), formatted using `format_local_human_time` (using per-timestamp `tz_offsets_by_iso[iso]` when supplied, else `tz_offset_minutes`/`tz_label` and `now_tz_offset_minutes`, so expiries straddling a DST transition each display their own local offset and abbreviation). Require a reset-eligible provider (`codex` or `claude`), globally unique nonblank `account_id`, full-pool `(provider, label)` uniqueness (and no collision with another seat's `account_id`), and portable shell-safe bare arguments (ASCII `[A-Za-z0-9._:-]`, `<= 64` chars, needing zero quoting across POSIX/PowerShell/cmd.exe) before emitting `run pdd accounts reset <label> --provider <provider> --dry-run`; otherwise emit `select an unambiguous seat in pdd accounts status before resetting`.
     - **Pending share invites** (capped at 5 items with a `+N more` line) not already present in `accounts` (deduplicated using exact raw `(provider, account_id)` tuples, falling back to exact raw `account_id` only for legacy invites that omit `provider`). Require the raw `invite_id` to be unique across the complete unfiltered `pending_invites` list (before provider filtering or the 5-item cap), `<= 64` chars, and a portable shell-safe bare identifier before emitting `accept: pdd accounts accept <invite-id>`; otherwise emit `inspect invite in pdd accounts --json before accepting`.
     - `json_pending_invites` (used by `--json`) preserves raw Cloud `pending_invites` (filtered by exact `provider == provider_filter` when set and emptied to `[]` under `active_only: true`, without enrolled-ID deduplication) and scopes `active` and `live_sessions` to matching `(provider, account_id)` entries under `--active`.
5. **Priority-sorted seat table**:
   - Grouped by provider (`CODEX`, `CLAUDE`, `ANTIGRAVITY`, other).
   - Within each provider, sorted strictly by:
     1. Live `● active` panes first (lowest `local_rank = 0`),
     2. Saved `◆ pinned` / `◆ default` (`local_rank = 1`),
     3. Remaining seats (`local_rank = 2`) ordered by state rank: `ready` (soonest weekly reset, tie-broken by highest weekly quota left), then `cooling` (soonest return time), `draining`, `paused`, `reauth_required` (`sign in`).
   - Redact all secrets before rendering or colorizing.

### `plan_interactive_reauth`

Decides whether `pdd accounts` (or `pdd accounts --fresh` without `--verify`) should offer the interactive `[y/N]` re-sign-in prompt at the bottom of stdout, computes the ordered list of eligible seats, and parses the user's answer:

- **Eligible seats** (`eligible_seats`, in table display order: `codex`, `claude`, `agy`, filtered by `provider_filter` and `active_only` via `live_usage` when supplied): include ONLY visible owned `reauth_required` seats (`is_owner: true` or owner `provider_email` present) that pass every replacement-command safety check from `render_accounts_overview` against the full unfiltered `accounts` list (exact supported raw provider `codex|claude|agy`, globally unique nonblank untrimmed `account_id`, unique `(provider, label)` across the full pool case-insensitively and by sanitized label `[a-z0-9._-]+`, no collision with another seat's `account_id`, and safe label `<= 64` chars unchanged by trimming, label sanitization, and secret redaction, not starting with `-`). Each entry is `{ provider, label }`. Borrowed seats and ambiguous or unsafe seats are always excluded.
- **`should_prompt`**: `true` ONLY when `stdin_is_tty` is `true`, `stdout_is_tty` is `true`, `json` is not `true`, `quiet` is not `true`, `verify` is not `true`, `eligible_seats` is non-empty, and none of `CI`, `CONTINUOUS_INTEGRATION`, `GITHUB_ACTIONS`, `PDD_NON_INTERACTIVE`, or `PDD_NONINTERACTIVE` (checked case-insensitively on `env` keys) has a truthy value (non-empty after trimming and not `0`, `false`, `no`, or `off`, case-insensitively). Otherwise `false`.
- **`prompt_text`**: `null` when `should_prompt` is `false`; `Re-sign in <label> now? [y/N] ` when `eligible_seats.len() == 1`; `Re-sign in <N> seats now (<labels>)? [y/N] ` when `eligible_seats.len() >= 2` (listing the first 5 labels separated by `, `, appending ` +<M> more` when `N > 5`).
- **`accepted`**: `true` ONLY when `should_prompt` is `true` and `answer` (trimmed, case-insensitively) is `"y"` or `"yes"`. Missing, `null`, empty, Enter (`"\n"`), `"n"`, `"no"`, or any other text produces `accepted: false`.
- **`progress_lines`**: when `accepted` is `true` and `eligible_seats.len() >= 2`, one line per eligible seat in display order: `[<i>/<N>] Re-signing in <label> (<provider>)...` (1-indexed); otherwise `[]`.
- **`exit_code`**: `0`. When running live in the CLI, accepting invokes `pdd accounts add --provider <provider> --label <safe_label> --replace` for each eligible seat in sequence (stopping cleanly with non-zero exit on abort such as Ctrl-C, or reporting errors and continuing on non-abort failure, exiting `0` only when all succeed).

## Local-Timezone Human Timestamps

### `format_local_human_time`

Converts an ISO-8601 UTC timestamp (`iso`) to a human-readable string in the user's local OS timezone (simulated via `tz_offset_minutes` and `tz_label`, defaulting to `0` and `"UTC"`, with optional `now_tz_offset_minutes` defaulting to `tz_offset_minutes` for independent DST offsets at `now_ms`) plus a relative countdown or elapsed suffix compared to `now_ms`:

- Date/time pattern: `<Day>, <Mon> <D> at <H>:<MM> <AM|PM> <TZ>` — for example `Sun, Jan 10 at 4:00 PM PST` (using non-zero-padded day and 12-hour clock).
- Include `, <YYYY>` after `<D>` only when `iso`'s local calendar year (using `tz_offset_minutes`) differs from `now_ms`'s local calendar year (using `now_tz_offset_minutes`, or `tz_offset_minutes` when omitted) AND `|ts_ms - now_ms| > 180 days` (so near-term Dec→Jan dates stay concise like `Sun, Jan 10 at 4:00 PM PST (18d left)` while cross-DST Dec 31 PST → July 2027 PDT or distant years like `2099` include the year).
- Relative suffix:
  - When `ts_ms > now_ms`: ` (<duration> left)` (for example `(18d left)`, `(2h 15m left)`, `(45m left)`).
  - When `ts_ms <= now_ms`: `(just now)` if `now_ms - ts_ms < 60_000`, otherwise ` (<duration> ago)` (for example `(3m ago)`, `(2d ago)`).
- Duration uses the largest 1–2 units (`Xd`, `Xd Yh`, `Xh Ym`, `Xm`, `<1m`), rounding cleanly.
- Used across human CLI text for `--free-credits-until` (`policy`), reset credit expiries (`status`, `reset`, `⚠ Attention`), quota refills/resets (`use`, `next`, `status`, `show`), `reauth_at`, and `log` audit timestamps. Compact seat-table cells (`WEEK RESETS` in `render_accounts_overview`) use the shorter local format `%a %m/%d %H:%M` (matching the footer legend `times are your time zone`) to keep wide tables compact.
- `utc_iso` always preserves the normalized UTC ISO-8601 string with milliseconds (`YYYY-MM-DDTHH:MM:SS.sssZ`, e.g. `2027-01-11T00:00:00.000Z`) for `--json` responses without timezone conversion.

## Single-Seat Lookup & Live Verification Options

### `resolve_accounts_lookup`

Decides the dispatch mode for `pdd accounts [LABEL] [--fresh] [--verify] [--provider P] [--active]`:

- If `provider` is present and not one of `codex`, `claude`, `agy` → `invalid_args`.
- If `label` is present (`!= null`) and empty or whitespace-only after trimming (e.g. `""` or `"   "`) → `invalid_args` (never fall back to whole-pool overview or verification).
- If `label` is present (non-empty after trimming):
  - If `active` is `true` → `invalid_args` (cannot combine a single-seat `LABEL` with `--active`).
  - Returns `mode: "show"`, `live_verify: fresh || verify`, `label`, `provider`, `active_only: false`. Live CLI single-seat inspection executes strictly in order — resolve seat, validate exact non-empty untrimmed `account_id` and `provider`, complete `POST /v1/accounts/verify` when `--fresh`/`--verify` is set, then call `GET /v1/accounts/{account_id}` — making zero subsequent requests if resolution, identity validation (`invalid_account`), or verification (`verify_failed`) fails; on HTTP `401` across any of the three requests it emits only the locally generated token recovery hint (redacted, never server body text) under `Could not verify Cloud accounts.` (`--fresh`/`--verify`) or `Could not inspect Cloud account.` (cached), preserves transport diagnostics (DNS/TLS/proxy/timeout) on network failures, and merges via `merge_single_seat_verification`.
  - Reserved subcommand words (`list`, `show`, `info`, `status`, `whoami`, `current`, `why`, `add`, `import`, `use`, `next`, `policy`, `reset`, `pause`, `unpause`, `interpreter`, `share`, `accept`, `unshare`, `leave`, `remove`, `log`) and retired commands (`codex`, `sync`, `auto`) always match their own routes or refusals first; users with a seat whose label matches a reserved word use `pdd accounts info <LABEL>` (or `show`).
- If `label` is omitted:
  - Returns `mode: (fresh || verify) ? "verify" : "overview"`, `live_verify: fresh || verify`, `provider`, `active_only: active`.

### `merge_single_seat_verification`

Applies live verification results onto a single seat's detail object with strict identity validation and complete field-family replacement:

1. Require `resolved_account.account_id` and `resolved_account.provider` to be non-empty strings without leading or trailing whitespace; otherwise fail with `invalid_account`.
2. Filter `verify_accounts` for records matching both exact `account_id` and exact `provider` (matching the live CLI's resolve → verify → detail-fetch precedence):
   - If zero records match OR more than one record matches (ambiguous duplicate), fail with `verify_failed`.
   - Validate the single matched verification record satisfies the complete `VerifiedSeat` schema: non-empty `account_id`, `provider`, `label`, and `state` strings; boolean `is_owner` and boolean `stale`; `quota_checked_at` and `signin_verified_at` each present as either `null` or a valid ISO-8601 timestamp string; and a valid `(verify_status, verify_error_code)` pair: `("verified", null)`, `("cooldown", "quota_cooldown")`, `("unverifiable", "verification_unavailable" | "verification_skipped")`, or `("refused", "agy_oauth_invalid_grant" | "codex_invalid_grant" | "credential_refused")`. If any field is missing, wrong-typed (such as `is_owner: null`), or mismatched, fail with `verify_failed`.
3. Require `detail_account.account_id == resolved_account.account_id` AND `detail_account.provider == resolved_account.provider` (exact equality); otherwise fail with `invalid_account`.
4. Build the merged `account` by starting from `detail_account`, removing every verification-owned key omitted from the matched verified record (so omitted fields stay absent), and copying every verification-owned key present on the matched verified record verbatim (so explicitly `null` fields remain `null`). Verification-owned keys are:
   - All keys starting with `verify_`, `quota_`, `signin_`, `five_hour_`, or `weekly_`;
   - Plus `state`, `stale`, `reauth_reason`, `reauth_at`, `last_refresh_error`, `last_refresh_at`, `refreshed_at`, `access_token_expires_at`, `cooling_until`, and `agy_quota_groups`.
   - Normalize non-null `quota_checked_at` and `signin_verified_at` timestamps on the merged account to UTC ISO-8601 with milliseconds (`YYYY-MM-DDTHH:MM:SS.sssZ`, matching `format_local_human_time.utc_iso`).
   - If the matched record's `verify_status` is `"refused"`, force `account.state = "reauth_required"` even if the raw verified record carried `state: "ready"`.
   - Detail-only fields (`shared_with`, `reset_credits_mode`, `free_until`, `provider_email`) stay untouched.
5. Return `{ account }`.

## Four-Section Help

### `format_accounts_help`

Returns the concise `pdd accounts --help` page organized into exactly four plain-English sections (`See Your Seats`, `Add & Launch`, `Control Seats`, `Share With Your Team`), with every line `<= 79` columns:

Every command entry uses the full `pdd accounts ...` (or `pdd codex`/`pdd claude`/`pdd agy`) form:
- **See Your Seats**: `pdd accounts [--fresh] [--provider P] [--active]`, `pdd accounts <LABEL> [--fresh]`, `pdd accounts whoami [--provider P]`, `pdd accounts why [--provider P]`, `pdd accounts log LABEL`.
- **Add & Launch**: `pdd accounts add [--provider P]`, `pdd accounts import [--provider P]`, `pdd codex [ARGS...]`, `pdd claude [ARGS...]`, `pdd agy [ARGS...]`, `pdd agy --account LABEL [AGY_ARGS...]` (with `--conversation` ordering note).
- **Control Seats**: `pdd accounts use LABEL [--pin]`, `pdd accounts next [--provider P]`, `pdd accounts policy LABEL [options]`, `pdd accounts pause|unpause LABEL`, `pdd accounts reset|remove LABEL`, `pdd accounts interpreter on|off LABEL`.
- **Share With Your Team**: `pdd accounts share LABEL --with TARGET`, `pdd accounts unshare LABEL --with TARGET`, `pdd accounts accept INVITE`, `pdd accounts leave LABEL`.
- Ends with an `Examples:` block containing `pdd accounts --fresh`, `pdd accounts work-codex`, and `pdd accounts share cx4 --with acme/eng`, followed by a pointer to `pdd accounts --help --all`.

## Security

- Redact all seat labels, owner logins, invite IDs, and error strings before rendering any line or JSON payload.
- Never allow a seat label to hijack a reserved or retired subcommand route.
