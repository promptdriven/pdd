# Find an available Cloud account

As a developer with owned and shared Cloud accounts, I want to scan the account list in my terminal, so that I can see which seats are ready, cooling, or need a sign-in.

## Acceptance criteria

1. **provider-order** Running `pdd accounts` or `pdd accounts list` groups Codex, Claude, Antigravity, and any other providers in that order, with active marked seats in each group first.
2. **quota-order** Within a provider, remaining ready accounts sort by soonest weekly reset (breaking ties by higher weekly quota left), cooling accounts sort by return time, then draining, paused, and sign-in-required accounts follow.
3. **table-details** The human table shows `SHARED WITH` for owned seats with recipients. A Codex row shows `CREDITS` before `INTERPRETER`. A reported 100% remains visible when no timing is available, and a seat that needs sign-in shows "sign in". Antigravity quota rows use "Gemini", "Claude/GPT", and "Other" for an unrecognized name.
4. **terminal-colors** On terminal output, quota and statuses are colored unless `NO_COLOR` is set. Piped output contains no color codes.
5. **live-list** `pdd accounts list --json` exits with code 0 and reports `list_source: "live"` after fetching the current list.
6. **json-fields** The JSON list keeps `accounts`, `pending_invites`, and `active`, including the outstanding invitation for "invited-seat". It uses the same public quota group names as the table.

## Rules to check

- The native table shows owners, quota, local weekly reset times, applicable reset-credit counts and earliest expiry, and up to three recipients plus `+<N>`. Unknown quota appears as a dash. Sign-in-required rows mask stale values and the sign-in hint appears once for owned seats that need it.
- Both list spellings render one compact human table with outstanding invitations, accept `--json`, and refuse `--wide` as an unknown option.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
prompts/cli/secret-redaction.prompt.md
```
