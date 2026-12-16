# Open Codex after a seat becomes unavailable

As a developer who rotates between Codex seats, I want `pdd codex` to clear and refresh its shared lease after an account change or an abrupt exit, so that new windows switch cleanly without breaking an already-running session.

## Acceptance criteria

1. **switch-unavailable-seat** When two Codex seats are ready and `pdd codex` is using the first, `pdd accounts pause`, `pdd accounts leave` (for a shared seat), or `pdd accounts remove` on that seat clears the shared Codex lease so the next bare `pdd codex` opens on the second seat even while the first window is still open; after the first window exits, another bare launch still shares the second seat's lease.
2. **follow-seat-selection** With two ready Codex seats, `pdd accounts use`, `pdd accounts next --provider codex`, `pdd accounts accept`, or `pdd accounts add --provider codex --replace` clears the shared Codex lease so the next bare `pdd codex` opens on the updated seat.
3. **reuse-live-lease** If no live `pdd codex` process holds the cached lease (after an abrupt exit) and it still has `20` minutes remaining, the next bare `pdd codex` unlinks both the orphaned `lease.json` and `auth.json` and requests a fresh Cloud lease; if a live sibling holds a usable shared lease, a second bare `pdd codex` shares it without another lease request.
4. **preserve-sibling-auth** When a sibling `pdd codex` process is alive but saved state shows the Codex selection changed since acquisition or the cached seat is revoked, the next bare `pdd codex` unlinks only the stale `lease.json` (preserving `auth.json` for the running sibling) and requests a fresh Cloud lease.
5. **decline-paid-credits** If the live shared Codex lease uses paid credits, `pdd codex --no-credits` asks Cloud for a fresh lease that disallows paid credits.
6. **warn-on-cleanup** If the Cloud seat change succeeds and local Codex cache cleanup fails, the account command exits with `0` and prints `Warning: could not clear the shared codex lease cache.` to `stderr`.
