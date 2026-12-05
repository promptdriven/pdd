# Find an available Cloud account

As a developer with owned and shared Cloud accounts, I want to scan the account list in my terminal, so that I can see which seats are ready, cooling, or need a sign-in.

## Acceptance criteria

1. Running `pdd accounts` or `pdd accounts list` groups Codex, Claude, Antigravity, and any other providers in that order, with the default account in each group first.
2. Within a provider, ready accounts with more weekly quota come first, cooling accounts are ordered by return time, and paused and sign-in-required accounts follow. The summary names the first cooling account with a known return time.
3. The compact table shows who owns each account, quota left, weekly reset in local time, status, and available reset-credit counts and earliest expiry where applicable. Missing quota and a 100% value without reset, refresh, or observation timing appear as dashes. A sign-in-required account shows blanked-out values and a numbered repair command.
4. On terminal output, quota and statuses are colored unless `NO_COLOR` is set. Piped output contains no color codes.
5. Adding `--wide` shows full timestamps and adds the 5-hour reset, token refresh, token expiry, and when quota was observed.
6. Both `--json` routes retain their existing output, and the human listing retains outstanding share invitations.
