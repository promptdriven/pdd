# Leave shared Cloud seats and guide non-owners away from remove

As a developer using a direct or org/team shared Cloud seat, I want `pdd accounts --help` to surface `leave`, `pdd accounts remove` to guide me to `leave` on shared seats without misleading owners on unrelated errors, and `pdd accounts leave` to clear all local pointers and caches cleanly with clear failure surfacing and idempotent retry, so that I can leave shared seats reliably.

## Acceptance criteria

1. **remove-direct-shared-hint** Running `pdd accounts remove team-codex` on a direct-shared Codex seat (`is_owner: false`, `shared: true`) sends no `DELETE` request, leaves `accounts-state.json` and shared lease caches unchanged, exits with code `1`, and tells the user to run `pdd accounts leave team-codex`.
2. **remove-org-shared-403-hint** When `GET /v1/accounts` omits ownership fields on an org/team-shared Antigravity seat `org-agy` and `DELETE /v1/accounts/acc_org_agy` responds with HTTP `403` (`owner_only`), `pdd accounts remove org-agy --provider agy` leaves local state and shared lease caches unchanged, exits with code `1`, and tells the user to run `pdd accounts leave org-agy --provider agy`; an owned seat hitting an unrelated HTTP `403` (`billing_locked`) exits with code `1` showing the billing error without suggesting `pdd accounts leave`.
3. **leave-direct-clears-local-state** Running `pdd accounts leave team-codex` on a pinned active direct-shared Codex seat sends `POST /v1/accounts/acc_team_codex/leave` with `{}`, clears `active.codex`, `reauth.acc_team_codex`, and `sign_in_clearances.acc_team_codex` in `accounts-state.json`, unlinks the Codex shared lease cache, exits with code `0`, and prints `Left shared account "team-codex".`
4. **leave-org-share-clears-agy-state** When local cleanup fails after remote `POST /v1/accounts/acc_org_agy/leave` succeeds for `org-agy` (because the state lock and shared lease unlink fail), `pdd accounts leave org-agy --provider agy` exits with code `1` reporting `Left shared account "org-agy" in PDD Cloud, but local cleanup failed` and `pdd accounts leave org-agy --provider agy`; retrying `pdd accounts leave org-agy --provider agy` after `org-agy` is no longer listed remotely clears `active.agy`, unlinks the Antigravity shared lease cache, exits with code `0`, and prints `Account "org-agy" was already left in PDD Cloud; cleared remaining local state.`
5. **leave-failure-preserves-local-state** When `POST /v1/accounts/acc_team_claude/leave` fails with HTTP `500`, `pdd accounts leave team-claude --provider claude` exits with code `1` and leaves `accounts-state.json` and the Claude shared lease cache untouched.
6. **accounts-help-surfaces-leave** `pdd accounts --help` prints `pdd accounts leave LABEL` on stdout with empty stderr and exit code `0`, `pdd accounts leave --help` describes leaving direct or org/team shared seats, and `pdd accounts remove --help` notes `remove` is for owned seats and points to `pdd accounts leave LABEL`.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
prompts/cli/command-catalog.prompt.md
prompts/cli/pdd-cli.prompt.md
```
