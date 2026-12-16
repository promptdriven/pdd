# Verify enrolled Cloud seats

As a developer checking an enrolled coding-agent seat, I want to run a live verification, so that I know whether the seat needs sign-in or I should retry later.

## Acceptance criteria

1. `pdd accounts --verify` exits with code 0 and shows "Live quota and sign-in check" and "verified" for "maya-agy" after a successful live check.
2. `pdd accounts list --verify --json` reports "unverifiable" and "verification_unavailable" for the timed-out "slow-agy" seat. It preserves state "ready", the previous quota time "2026-12-14T11:57:00.000Z", and `stale: true`. A successful sibling still reports "verified".
3. After a confirmed provider rejection, JSON reports "refused", "agy_oauth_invalid_grant", and state "reauth_required" for "old-agy". A quota-limited sibling reports "cooldown" and "quota_cooldown".
4. A terminal verification shows "cached quota" for a two-minute-old cached observation after a timeout. It shows "sign in" for a confirmed rejection.
5. If the verification endpoint is unavailable, the command exits with code 1 and prints "Could not verify Cloud accounts." to stderr. Stdout is empty and it makes no saved-list request.
6. A successful JSON check with no sign-in evidence reports `signin_verified_at: null` and `signin_age_seconds: null`, even when older renewal metadata exists.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
```
