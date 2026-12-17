# Open Claude after a seat becomes unavailable

As a developer who rotates between Claude seats, I want `pdd claude` to recover after a seat change or an abrupt exit, so that I can get back to work without choosing a seat by hand.

## Acceptance criteria

1. **switch-unavailable-seat** When two Claude seats are ready and `pdd claude` is using the first, `pdd accounts pause`, `pdd accounts leave` (for a shared seat), or `pdd accounts remove` on that seat lets the next bare `pdd claude` open on the second seat even while the first window is still open. After the first window exits, another bare launch can still share the second seat's lease.
2. **follow-seat-selection** With two ready Claude seats, after `pdd accounts use` selects the second seat or `pdd accounts next --provider claude` successfully switches to it, the next bare `pdd claude` opens on that seat.
3. **reuse-live-lease** If the last `pdd claude` process is killed and its cached lease is still valid for `20` minutes, the next `pdd claude` asks Cloud for a fresh lease and opens on a ready seat. If a window still holds a usable shared lease, a second bare `pdd claude` opens on the same seat without another lease request.
4. **decline-paid-credits** If the live shared lease uses paid credits, `pdd claude --no-credits` asks Cloud for a fresh lease that disallows paid credits.
5. **pin-named-seat** `pdd claude --account <label>` requests a fresh lease for the named seat even when a shared Claude window is already open.
6. **warn-on-cleanup** If the Cloud seat change succeeds and local cache cleanup fails, the account command exits with `0` and prints a redacted warning to `stderr`.
