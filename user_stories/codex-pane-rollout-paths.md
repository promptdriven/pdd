# Keep Codex conversations resumable after a Herdr pane closes

As a developer running Codex inside Herdr panes through `pdd codex`, I want saved thread rollout paths to point to `~/.codex` instead of a temporary runtime folder, so that my conversations stay visible and resumable in `pdd codex resume --all` after a pane closes.

## Acceptance criteria

1. **pane-and-shared-rollouts-repaired** When `pdd codex resume --all` plans repairs for `t-1` under `"pane-abc123/sessions/2026/12/19/rollout-t1.jsonl"`, `t-2` under `"pdd-codex-501/sessions/2026/12/19/rollout-t2.jsonl"`, and `t-3` under `"pane-xyz/archived_sessions/2026/12/18/rollout-t3.jsonl"` with `user_file_exists: true`, all three repair to `"/home/sam/.codex/..."` preserving `old_path` and sorted in Unicode code-point order by `thread_id`.
2. **missing-and-non-qualifying-paths-skipped** Missing targets (`"target-missing"`), already-canonical paths (`"already-canonical"`), sibling or external prefixes (`"/home/sam/.codex-other/sessions/r.jsonl"`, `"/tmp/custom/sessions/rollout-t6.jsonl"`), bare `"pane-"`/`"pdd-codex-"` folders or blank roots (`"outside-runtime-root"`), non-session or bucket-only paths (`"pane-abc/logs/debug.jsonl"`, `"pane-abc/sessions"`, `"not-session-rollout"`), and `"."`/`".."` traversal paths (`"unsafe-path"`) are skipped with `0` repairs.
3. **windows-separators-normalized** Thread `t-9` with backslash path `"C:\\Users\\sam\\AppData\\Local\\pdd\\codex-runtime\\pane-win\\sessions\\2026\\rollout-w1.jsonl"` and `user_file_exists: true` repairs to `"C:/Users/sam/.codex/sessions/2026/rollout-w1.jsonl"` while keeping `old_path` verbatim.
4. **apply-skips-write-lock-when-unchanged** Applying repairs to `"/home/sam/.codex/state_0.sqlite"` when every row is already canonical or missing its target returns `status: "unchanged"`, `repaired_count: 0`, and calls `sqlite.update_thread_rollout_paths` `0` times.
5. **apply-handles-multi-db-and-clamps-timeout** Applying repairs across `"/home/sam/.codex/state_1.sqlite"` (missing), `"/home/sam/.codex/state_2.sqlite"` (locked on read), and `"/home/sam/.codex/state_3.sqlite"` (one qualifying pane thread) with `busy_timeout_ms: 9000` clamps the timeout to `2000` on both read and write, records `"skipped_missing"`, `"skipped_locked"`, and `"repaired"` (`repaired_count: 1`) in `db_path` order, and updates `state_3.sqlite` once with `(thread_id, old_path, new_path)`.
6. **apply-fails-open-on-locked-write** Applying repairs to `"/home/sam/.codex/state_4.sqlite"` when reading succeeds with `busy_timeout_ms: 0` (clamped to `1`) but `sqlite.update_thread_rollout_paths` returns `"locked"` fails open with `status: "skipped_locked"` and `repaired_count: 0`.

## What must not change

- Conversation contents, thread IDs, archived flags, and rollout paths already under `~/.codex` or outside PDD's runtime folder stay untouched.
- Missing or locked SQLite index files never block `pdd codex` from starting or exiting.
