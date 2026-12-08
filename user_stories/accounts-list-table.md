# Find an available Cloud account

As a developer with owned and shared Cloud accounts, I want to scan the account list in my terminal, so that I can see which seats are ready, cooling, or need a sign-in.

## Acceptance criteria

1. Running `pdd accounts` or `pdd accounts list` groups Codex, Claude, Antigravity, and any other providers in that order, with active marked seats in each group first.
2. Within a provider, remaining ready accounts sort by soonest weekly reset (breaking ties by higher weekly quota left), cooling accounts sort by return time, and paused and sign-in-required accounts follow.
3. The human table shows who owns each account, quota left, weekly reset in local time, status, conditional reset-credit counts and earliest expiry, and conditional `SHARED WITH` recipients for owned seats (up to three plus `+<N>`). Missing quota appears as a dash. A reported 100% remains visible when no timing is available. Sign-in-required seats mask stale values, and a single concise footer hint appears only when the current user owns signed-out seats.
4. On terminal output, quota and statuses are colored unless `NO_COLOR` is set. Piped output contains no color codes.
5. Both `pdd accounts` and `pdd accounts list` provide one compact human table plus `--json`, rejecting `--wide` as an unknown option.
6. Both `--json` routes retain their existing output, and the human listing retains outstanding share invitations.
