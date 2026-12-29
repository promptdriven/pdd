# Scan pool health, filter seats, inspect one seat, and read local times

As a developer managing anywhere from 2 to 40+ coding-agent seats, I want one unified `pdd accounts` overview with pool summary, actionable warnings, `--fresh` live checks, natural single-seat lookup (`pdd accounts <LABEL>`), local-timezone timestamps, and clear 4-section help, so that I can operate my pool effortlessly.

## Acceptance criteria

1. **overview-summary-attention-and-sort** `render_accounts_overview` prints a freshness line (`Cached (3m ago) — run pdd accounts --fresh for live check`), a compact `Pool Summary` (1 line per provider with capped active panes like `4 active (cx1, cx4, cx7 +1)` and saved reset counts), an actionable `⚠ Attention` block (re-auth fix command, expiring saved reset in local time with countdown, and pending team invite), and seat rows sorted by priority (`● active` panes first, then `ready` in optimizer pick order, then `cooling`/`paused`/`reauth`).
2. **overview-filters** `render_accounts_overview` with `provider_filter: "claude"` shows only Claude seats, and with `active_only: true` shows only live active seats.
3. **fresh-and-lookup-routing** `resolve_accounts_lookup` maps `--fresh` (and legacy `--verify`) on overview to `mode: "verify"`, maps bare `label: "cx4"` with `fresh: true` to `mode: "show"` with `live_verify: true`, and refuses combining `label` with `active: true` (`invalid_args`).
4. **local-time-human-utc-json** `format_local_human_time` formats `2027-01-11T00:00:00Z` at `now_ms` corresponding to `2026-12-24T00:00:00Z` under PST (`tz_offset_minutes: -480`, `tz_label: "PST"`) as `Sun, Jan 10 at 4:00 PM PST (18d left)` while keeping `utc_iso` as UTC ISO-8601 (`2027-01-11T00:00:00.000Z`), and uses `now_tz_offset_minutes` independently so a July 2027 PDT timestamp (`-420`) formatted from Dec 31, 2026 PST (`2027-01-01T07:30:00Z`, `-480`) includes `, 2027`.
5. **four-section-help** `format_accounts_help` groups `pdd accounts --help` into `See Your Seats`, `Add & Launch`, `Control Seats`, and `Share With Your Team`, includes `pdd accounts --fresh`, `pdd accounts <LABEL>`, and `pdd accounts leave LABEL`, and keeps `max_line_width <= 79`.
6. **single-seat-verification-safety** `merge_single_seat_verification` clears stale cached verification/reauth/quota fields (`reauth_reason`, `quota_as_of`, `quota_error_code`, `last_refresh_error`) on recovery while preserving detail-only fields (`shared_with`, `free_until`), normalizes `verify_status: "refused"` to `state: "reauth_required"` without carrying stale `reauth_reason`, rejects mismatched or whitespace-padded identities (`invalid_account`), and rejects absent, duplicate, or malformed verification records (`verify_failed`).

## Rules to check

- Human-facing timestamps render in the user's local timezone with relative countdown/elapsed (with compact `%a %m/%d %H:%M` local times in seat-table cells); `--json` always preserves exact UTC ISO-8601.
- Legacy flags and subcommands (`--verify`, `list`, `status`, `show`, `whoami`) remain intact.

```pdd-boundary
prompts/cli/accounts-overview.prompt.md
```
