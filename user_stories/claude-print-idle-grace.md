# Keep sequential pdd claude -p runs warm within a short idle grace window

As a developer running sequential `pdd claude -p` commands in a script, I want an unpinned `-p` exit to unlink its private settings file immediately while keeping the shared lease warm for 120 seconds, so that back-to-back print runs avoid lease churn while crashes and expired leases still acquire fresh seats.

## Acceptance criteria

1. **print-exit-keeps-warm-grace-and-unlinks-settings** When the last unpinned `-p` Claude holder exits cleanly at `2030-01-01T00:00:00Z` with `20` minutes left on `fixture-lease-a`, `release_shared_claude_session` unlinks its per-session `0600` settings file immediately, writes `idle_grace_until: "2030-01-01T00:02:00Z"` into the shared lease, returns `null`, and makes `0` `cloud.release_lease` calls.
2. **sequential-print-reuses-within-grace** When a second unpinned `pdd claude` launches `30` seconds later (`2030-01-01T00:00:30Z`) with `live_lease_ids: []`, `acquire_shared_claude_session` reuses `fixture-lease-a` with `0` `login-pool.lease_cloud_account` calls and clears `idle_grace_until` to `null` while held.
3. **expired-grace-acquires-fresh** When an unpinned `pdd claude` launches after the `120`-second window (`2030-01-01T00:02:01Z`) with `live_lease_ids: []`, `acquire_shared_claude_session` unlinks the expired grace lease and requests a fresh Cloud lease (`fixture-lease-b`).
4. **crash-orphan-without-grace-acquires-fresh** When a cached lease has `live_lease_ids: []` and no `idle_grace_until` (abrupt crash), `acquire_shared_claude_session` unlinks the orphan and requests a fresh Cloud lease (`fixture-lease-b`).

## Rules to check

- The per-session `0600` settings file is always unlinked on exit even when the shared lease stays warm for the `120`-second grace window. Forbidden: reusing a lease after `idle_grace_until` passes or reusing an orphan that has no `idle_grace_until`.
