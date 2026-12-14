# Renew credentials for an existing Cloud seat

As a developer who shares a Cloud seat, I want to renew its credentials so that teammates keep their access.

## Acceptance criteria

1. On a server with credential replacement, `pdd accounts add --replace`, `pdd accounts import --replace`, and choosing `[r]eplace` for a duplicate update the owned seat in place. It keeps its account ID and existing shares. Only newly requested invitations are sent.
2. An in-place replacement clears the seat's local sign-in warning. The next bare Claude or Antigravity launch acquires a fresh lease when that provider's credentials were replaced.
3. A server without the replacement route can still replace the seat when the route returns HTTP `405` or a route-level HTTP `404`, including Cloud’s `not_found` response with generic "Not Found" text.
4. If the replacement request returns HTTP `400`, `403`, `409`, or an account-level HTTP `404`, the command reports the error without deleting or recreating the seat. This includes `account_not_found` with "Not Found" and `not_found` with an account-specific message such as "Account acc_1 was not found".
5. If an older server deletes the seat but fails to recreate it, the command reports the removal. The next bare `pdd claude` asks Cloud for a fresh lease when the deleted seat was a Claude seat.
