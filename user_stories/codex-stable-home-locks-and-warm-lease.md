# Keep Codex home stable, heal split-brain locks, and reuse warm leases

As a developer launching `pdd codex` across Herdr panes and sequential CLI scripts, I want stable `CODEX_HOME` directories, healed lock symlinks, fast daemon checks, bounded warm-lease reuse, aligned synthetic identity claims, and `0.179.0` subcommand routing, so that `codex resume`, startup latency, and local caches match stock `codex`.

## Acceptance criteria

1. **stable-home-and-dead-gc** Launching `pdd codex` inside Herdr or with `--account cx6` never creates random `pane-*` or disposable `pdd-codex-pin-*` tempdirs (using `shared_runtime` with a stable `hooks.json` overlay for Herdr and a `pinned_slot` that preserves its `sessions` symlink on exit), and startup garbage collection sweeps only abandoned user-owned `pdd-codex-login-*` (`>= 1800` s or dead PID) folders while leaving legacy `pane-*` folders to the history-safe rollout repair sweep and live, symlinked, foreign-owned, and pinned slot folders untouched.
2. **heal-split-brain-locks-and-state** Preparing the runtime folder replaces stale regular `session_index.jsonl.lock`, `slash_command_usage.lock`, `installation_id`, `version.json`, and lock-only `mcp-oauth-locks/` entries with symlinks to `~/.codex/`, merges `slash_command_usage.json` before symlinking, keeps `auth.json` and `*.sqlite*` isolated, and refuses to replace a non-lock-only `mcp-oauth-locks/` directory.
3. **daemon-stop-fast-path** Checking daemon shutdown skips spawning `codex app-server daemon stop` (`should_spawn_daemon_stop: false`) when neither `<codex_home>/app-server-control/app-server-control.sock` nor a live `<codex_home>/app-server-daemon/*.pid` exists, and spawns it (`should_spawn_daemon_stop: true`) when either is present.
4. **bounded-warm-lease-grace** Exiting cleanly as the last unpinned holder records `warm_grace_until` `120` seconds ahead without calling `cloud.release_lease`, a follow-up unpinned launch `45` seconds later reuses that warm lease with `0` Cloud lease calls, while an expired warm window or an abrupt-exit orphan without `warm_grace_until` unlinks stale files and acquires a fresh Cloud lease.
5. **aligned-synthetic-id-token** Minting runtime auth from a pinned (`auto_rotate: false`) gateway lease that advertises `codex_seat_scoped_ids: true` for seat `acc_cx6` (`account_id_hash12: "a1b2c3d4e5f6"`, `label: "Team CX / 6!"`, `plan_type: "Business"`) emits `chatgpt_account_id: "acct_pdd_a1b2c3d4e5f6"`, `chatgpt_user_id: "user_pdd_a1b2c3d4e5f6"`, `sub: "user_pdd_a1b2c3d4e5f6"`, `tokens_account_id: "acct_pdd_a1b2c3d4e5f6"`, `chatgpt_plan_type: "team"`, and `email: "team-cx-6@pdd.local"`, while a blank `account_id` and label fall back to `"acct_pdd_gateway"`, `"user_pdd_gateway"`, `"pro"`, and `email: null`; an auto-rotating (`auto_rotate: true`) or unspecified (`auto_rotate` omitted) lease even with `seat_scoped_ids: true` or a pinned lease without `codex_seat_scoped_ids: true` keeps `"acct_pdd_gateway"` / `"user_pdd_gateway"` with `email: null`; and a shared `auto_rotate: true` runtime dir whose cached `lease.json` has `codex_seat_scoped_ids: true` or whose `auth.json` holds a seat-scoped `acct_pdd_<hash12>` is refused and replaced with a fresh Cloud lease while preserving sibling `auth.json`.
6. **codex-0179-offline-routing** Running `pdd codex doctor`, `pdd codex debug models`, or `pdd codex queue --thread t1 --message hi` routes without acquiring a Cloud lease, while rejecting invalid leading flags such as `--account -bad` with `invalid_args`.

## What must not change

- Personal `~/.codex/auth.json` and `~/.codex/hooks.json` stay untouched across every launch and exit.
- Abrupt-exit orphans, superseded leases, and invalidated or revoked seats are never reused.

## Rules to check

- Startup garbage collection and lock healing must never follow symlinks or delete live or foreign-owned folders. Forbidden: deleting symlinks, foreign-owned directories, live-PID folders, `pdd-codex-pin-*` slots, or non-lock-only `mcp-oauth-locks/` directories.
- Warm lease grace never extends past `120` seconds or `expires_at - 5 minutes` and never reuses an invalidated, expired, or abrupt-exit orphaned lease. Forbidden: reusing a lease with no `warm_grace_until` when `live_lease_ids` is empty.
