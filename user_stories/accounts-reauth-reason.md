# Show sanitized re-auth reason for sign-in seats

As a developer managing owned and shared Cloud coding-agent seats, I want `pdd accounts`, `pdd accounts why`, and `pdd accounts status` to show the sanitized re-auth reason and actionable guidance whenever a seat needs sign-in, so that I can diagnose refresh-token conflicts or org policy revocations quickly.

## Acceptance criteria

1. **owned-reauth-table-hint** `render_accounts_table` keeps `STATUS` as `sign in`, shows `refresh token reused` and `Check for older pdd versions or stock codex logins on machines sharing this seat.` in the footer for owned seat `maya-work`, shows `refresh token invalidated` and `The provider ended this session (common on busy Team/Business workspaces or security sign-outs); re-authenticate with pdd accounts add --provider codex --label <label> --replace.` (without blaming older `pdd` versions or stock logins) for owned seat `maya-inv`, shows `org OAuth not allowed` and `Check organization/workspace OAuth settings.` for owned seat `maya-org`, omits any footer hint for borrowed-only seat `team-seat`, and keeps the plain footer line with no extra detail when `reauth_reason` is `null` and `last_refresh_error` is absent.
2. **sanitize-unknown-reason** `render_accounts_table` strips ANSI CSI sequences and control characters, redacts embedded secrets, and renders unknown future `reauth_reason` values cleanly with underscores replaced by spaces.
3. **list-json-exposes-reauth-fields** `pdd accounts list --json` exposes sanitized `reauth_reason` and `reauth_at` (`null` when absent or not `reauth_required`), keeps `last_refresh_error` on owned seats, and omits `last_refresh_error` for borrowed seats.
4. **why-shows-reauth-reason-and-json** `pdd accounts why --provider codex` renders `sign in required (refresh token reused)` with the older-CLI/stock-login hint and `sign in required (refresh token invalidated)` with the provider-ended-session hint when `reauth_reason` is present, keeps bare `sign in required` when absent, and `why --json` exposes `reauth_reason` and `reauth_at` (`null` when absent).
5. **status-surfaces-reauth-reason** `pdd accounts status` shows `Reason: refresh token reused` and `Reason: refresh token invalidated` with their distinct actionable hints under `Action Required`, and `status --json` includes `reauth_reason` and `reauth_at` on `reauth_required` entries.

## Rules to check

- Borrowed-only `reauth_required` seats emit no re-sign-in footer hint and never leak owner-only `last_refresh_error`. Forbidden: printing raw ANSI escape codes, control characters, or bearer tokens in any text or JSON output.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
prompts/cli/secret-redaction.prompt.md
```
