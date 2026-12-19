# Keep Codex conversations resumable after a Herdr pane closes

As a developer running Codex inside Herdr panes through `pdd codex`, I want saved thread rollout paths to point to `~/.codex` instead of a temporary runtime folder, so that my conversations stay visible and resumable in `pdd codex resume --all` after a pane closes.

## Acceptance criteria

1. **pane-and-shared-rollouts-repaired** When `pdd codex resume --all` plans repairs for `t-1` under `"pane-abc123/sessions/2026/12/19/rollout-t1.jsonl"`, `t-2` under `"pdd-codex-501/sessions/2026/12/19/rollout-t2.jsonl"`, and `t-3` under `"pane-xyz/archived_sessions/2026/12/18/rollout-t3.jsonl"` with `user_file_exists: true`, all three repair to `"/home/sam/.codex/..."` preserving `old_path` and sorted in Unicode code-point order by `thread_id`.
2. **missing-canonical-and-external-skipped** Rows with `user_file_exists: false` (`"target-missing"`), paths already under `"/home/sam/.codex/..."` (`"already-canonical"`), sibling or external prefixes (`"/home/sam/.codex-other/sessions/r.jsonl"`, `"/tmp/custom/sessions/2026/12/19/rollout-t6.jsonl"`), and bare `"pane-"` or `"pdd-codex-"` folders (`"outside-runtime-root"`) are skipped with `0` repairs.
3. **blank-root-paths-skipped** When `user_codex_home` is blank whitespace `"   "`, all rows are skipped with `"outside-runtime-root"` and `0` repairs.
4. **non-session-and-traversal-paths-refused** Non-session or bucket-only paths (`"pane-abc/logs/debug.jsonl"`, `"pane-abc/sessions"`, `"not-session-rollout"`) and `"."`/`".."` traversal paths (`"pane-abc/sessions/./rollout.jsonl"`, `"pane-abc/sessions/../../etc/passwd"`, `"unsafe-path"`) are skipped with `0` repairs.
5. **windows-separators-normalized** Thread `t-9` with backslash path `"C:\\Users\\sam\\AppData\\Local\\pdd\\codex-runtime\\pane-win\\sessions\\2026\\rollout-w1.jsonl"` and `user_file_exists: true` repairs to `"C:/Users/sam/.codex/sessions/2026/rollout-w1.jsonl"` while keeping `old_path` verbatim.
6. **apply-skips-write-lock-when-unchanged** Applying repairs to `"/home/sam/.codex/state_0.sqlite"` when every row is already canonical or missing its target returns `status: "unchanged"`, `repaired_count: 0`, `skipped_count: 2`, and calls `sqlite.update_thread_rollout_paths` `0` times.
7. **apply-handles-multi-db-errors-and-clamps-timeout** Applying repairs across `state_1.sqlite` (missing), `state_2.sqlite` (locked on read), `state_2b.sqlite` (`"error"` on read), and `state_3.sqlite` (one qualifying pane thread) with `busy_timeout_ms: 9000` clamps the timeout to `2000` on both read and write, records `"skipped_missing"`, `"skipped_locked"`, `"skipped_error"`, and `"repaired"` (`repaired_count: 1`) in `db_path` order, and updates `state_3.sqlite` once.
8. **apply-fails-open-on-locked-or-error-write** Applying repairs across `state_4.sqlite` (write `"locked"`) and `state_5.sqlite` (1 canonical row + 1 qualifying row, write `"error"`) with `busy_timeout_ms: 0` (clamped to `1`) fails open with `"skipped_locked"` (`repaired_count: 0`, `skipped_count: 0`) and `"skipped_error"` (`repaired_count: 0`, `skipped_count: 1`) and top-level `repaired_count: 0`.

## What must not change

- Conversation contents, thread IDs, archived flags, and rollout paths already under `~/.codex` or outside PDD's runtime folder stay untouched.
- Missing, locked, or unreadable SQLite index files never block `pdd codex` from starting or exiting.
- OS process, signal, and `TempDir` lifecycle ordering in `run_pdd_codex` (daemon stop → repair → `pane-*` removal across normal exit and `SIGINT`/`SIGTERM`/`SIGHUP`) is specified in `prompts/cli/pdd-codex.prompt.md` and verified in native Rust integration tests in the Code-Space pass rather than this pure Prompt-Space Story.
