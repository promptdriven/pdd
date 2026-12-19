# Keep Codex conversations resumable after a Herdr pane closes

As a developer running Codex inside Herdr panes through `pdd codex`, I want saved thread rollout paths to point to `~/.codex` instead of a temporary runtime folder, so that my conversations stay visible and resumable in `pdd codex resume --all` after a pane closes.

## Acceptance criteria

1. **pane-rollout-repaired-to-user-home** When `pdd codex resume --all` checks thread `t-1` with rollout path `"/home/sam/.local/state/pdd/codex-runtime/pane-abc123/sessions/2026/12/19/rollout-t1.jsonl"` and `user_file_exists: true`, it plans a repair to `"/home/sam/.codex/sessions/2026/12/19/rollout-t1.jsonl"` while preserving `old_path`.
2. **shared-runtime-and-archived-repaired** Threads `t-2` under `"pdd-codex-501/sessions/2026/12/19/rollout-t2.jsonl"` and `t-3` under `"pane-xyz/archived_sessions/2026/12/18/rollout-t3.jsonl"` with `user_file_exists: true` both repair to `"/home/sam/.codex/sessions/2026/12/19/rollout-t2.jsonl"` and `"/home/sam/.codex/archived_sessions/2026/12/18/rollout-t3.jsonl"` sorted by `thread_id`.
3. **missing-target-file-skipped** Thread `t-4` under `"pane-gone/sessions/2026/12/19/rollout-t4.jsonl"` with `user_file_exists: false` is skipped with `reason: "target-missing"` and `0` repairs.
4. **already-canonical-and-external-untouched** Thread `t-5` at `"/home/sam/.codex/sessions/2026/12/19/rollout-t5.jsonl"` (`"already-canonical"`) and thread `t-6` at `"/tmp/custom/sessions/2026/12/19/rollout-t6.jsonl"` (`"outside-runtime-root"`) are skipped with `0` repairs.
5. **non-session-and-traversal-paths-refused** Thread `t-7` under `"pane-abc/logs/debug.jsonl"` (`"not-session-rollout"`) and thread `t-8` under `"pane-abc/sessions/../../etc/passwd"` (`"unsafe-path"`) are skipped with `0` repairs.
6. **windows-separators-normalized** Thread `t-9` with backslash path `"C:\\Users\\sam\\AppData\\Local\\pdd\\codex-runtime\\pane-win\\sessions\\2026\\rollout-w1.jsonl"` and `user_file_exists: true` repairs to `"C:/Users/sam/.codex/sessions/2026/rollout-w1.jsonl"` while keeping `old_path` verbatim.

## What must not change

- Conversation contents, thread IDs, archived flags, and rollout paths already under `~/.codex` or outside PDD's runtime folder stay untouched.
- Missing or locked SQLite index files never block `pdd codex` from starting or exiting.
