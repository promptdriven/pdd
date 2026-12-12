# See how old each seat check is

As a developer who enrolled an Antigravity seat and later revoked its Google access, I want `pdd accounts` to show how long ago each seat was checked, so that I do not trust old quota numbers or a seat that can no longer sign in.

## Acceptance criteria

1. At 12:00 Maya runs `pdd accounts`. Her seat "maya-agy" has a quota check from 11:40, a sign-in renewal from 10:00 and an access token that expired at 11:00. Its row ends with "quota 20m old · sign-in 2h old", and STATUS still shows the state PDD Cloud sent.
2. A seat with a quota check from 11:57 and a sign-in renewal from 10:00 whose token expires at 13:00 shows "quota 3m · sign-in 2h" with no "old". A seat with neither time shows "quota unknown · sign-in unknown".
3. PDD Cloud reports "maya-agy" as "cooling" with last refresh error "agy_oauth_invalid_grant". The table shows "sign in" for that seat, not "cooling".
4. This machine saved a sign-in mark for "maya-agy" at 11:30, after its last sign-in renewal at 10:00, and Cloud reports it as "cooling". The table shows "sign in". After Cloud renews its sign-in at 11:45, the mark no longer applies and the table shows "cooling".
5. `pdd accounts --json` gives each seat "quota_checked_at", "quota_age_seconds", "signin_verified_at", "signin_age_seconds" and "stale", and the top level gives "list_source": "live". When the live refresh fails and PDD shows the last saved list, "list_source" is "saved" and stdout stays plain JSON.
6. Existing JSON fields keep their names and values, and the top level still has "accounts", "pending_invites" and "active".

## Rules to check

- An old check never changes the status word. Forbidden: showing a new status such as "stale" in STATUS.
- Forbidden: printing a token, or the token expiry time, in the table or in JSON.
