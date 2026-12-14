# See how old each seat check is

As a developer who enrolled an Antigravity seat and later revoked its Google access, I want `pdd accounts` to show how long ago each seat was checked, so that I do not trust old quota numbers or a seat that can no longer sign in.

## Acceptance criteria

1. At 12:00 Maya runs `pdd accounts`. A quota check from 11:40 and a sign-in renewal from 10:00 with a token that expired at 11:00 show "quota 20m old · sign-in 2h old". With a quota check from 11:57 and a token expiring at 13:00, the row shows "quota 3m · sign-in 2h". With neither check time it shows "quota unknown · sign-in unknown".
2. PDD Cloud reports "maya-agy" as "cooling" with last refresh error "agy_oauth_invalid_grant". The table shows "sign in" for that seat.
3. This machine marked the cooling seat for sign-in at 11:30, after Cloud reported a renewal from 10:00. A quota-only check at 11:45 leaves the row at "sign in". When Cloud reports a successful renewal at 11:45, the row shows "cooling" and its selection marker returns if it was pinned.
4. Maya successfully re-adds "maya-agy" with `pdd accounts add --provider agy --label maya-agy --replace`. The next `pdd accounts` shows "cooling" when Cloud reports "cooling" with no refresh error, even if both check times are still from before the mark.
5. `pdd accounts --json` gives each seat "quota_checked_at", "quota_age_seconds", "signin_verified_at", and "stale" alongside "signin_age_seconds" and the existing fields. The top level contains "accounts", "pending_invites", "active" and "list_source": "live".
6. When the live refresh fails and PDD shows the last saved list, "list_source" is "saved" and stdout stays plain JSON. A saved rejection leaves the repaired seat's local state alone, so the next healthy live list still shows "cooling".

## Rules to check

- An old check never changes the status word. Forbidden: showing a new status such as "stale" in STATUS.
- Forbidden: printing a token, or the token expiry time, in the table or in JSON.
