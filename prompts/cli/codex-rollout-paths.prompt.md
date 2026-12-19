# Codex rollout path normalization

Plans and applies canonical user-home repairs for Codex SQLite thread rollout paths that point through a PDD temporary runtime folder.

When a Herdr pane closes and removes its temporary runtime folder, any saved conversation whose rollout path still points inside that folder disappears from `pdd codex resume --all` even though the real rollout file remains under `~/.codex`. Rewriting only verified runtime rollout paths back to `~/.codex` keeps saved conversations resumable without touching other paths, missing files, or blocking on locked or unreadable databases.

**In short**
- Starts before `pdd codex` spawns `codex` and again on every exit before removing a temporary `pane-*` runtime folder.
- Scope: only `pane-<id>` and `pdd-codex-<id>` folders under `runtime_root`, only the `sessions` and `archived_sessions` buckets, and a bounded SQLite busy timeout of `1` to `2000` milliseconds on both reads and writes.
- When a row does not qualify, its target file is missing, or a database is absent, locked, or unreadable: the pass skips it safely without modifying unrelated rows or blocking `pdd codex`.

![Inputs, outputs and dependencies of cli/codex-rollout-paths](../../.pdd/cards/cli/codex-rollout-paths.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan_codex_rollout_path_repairs` | `{ user_codex_home: text, runtime_root: text, rows: { thread_id: text, rollout_path: text, user_file_exists: bool }[] }` | `{ repairs: { thread_id: text, old_path: text, new_path: text }[], skipped: { thread_id: text, rollout_path: text, reason: text }[] }` | — | — |
| `apply_codex_rollout_path_repairs` | `{ user_codex_home: text, runtime_root: text, sqlite_paths: text[], busy_timeout_ms: int }` | `{ repaired_count: int, files: { db_path: text, status: text, repaired_count: int, skipped_count: int }[] }` | — | `sqlite.read_thread_rollouts`, `fs.is_regular_file`, `sqlite.update_thread_rollout_paths` |

## External ports

- `sqlite.read_thread_rollouts` — `{ db_path: text, busy_timeout_ms: int }` → `{ status: text, rows: { thread_id: text, rollout_path: text }[] }`
- `fs.is_regular_file` — `{ path: text }` → `{ exists: bool }`
- `sqlite.update_thread_rollout_paths` — `{ db_path: text, busy_timeout_ms: int, repairs: { thread_id: text, old_path: text, new_path: text }[] }` → `{ status: text, updated: int }`

</details>

## Keeping saved conversations resumable after a pane closes

Sam works in a Herdr pane running `pdd codex`, which launches Codex inside `<stateDir>/codex-runtime/pane-abc123` while sharing Codex's SQLite thread index files under `~/.codex/state_*.sqlite`. Codex saves thread `t-1` with rollout path `<stateDir>/codex-runtime/pane-abc123/sessions/2026/12/19/rollout-t1.jsonl`, even though the real file lives at `~/.codex/sessions/2026/12/19/rollout-t1.jsonl`. Before the pane closes and deletes `pane-abc123`, `pdd codex` calls `apply_codex_rollout_path_repairs` on `~/.codex/state_*.sqlite`, checks that the canonical file exists, and rewrites `t-1` to `~/.codex/sessions/2026/12/19/rollout-t1.jsonl` in one short transaction. If a previous pane died unexpectedly, the next `pdd codex resume --all` launch runs the same pass before Codex opens the index. **Every saved Codex conversation stays visible and resumable in `pdd codex resume --all` after its temporary PDD runtime folder is gone.**

### `plan_codex_rollout_path_repairs`

**Evaluates Codex thread rollout rows in strict order and plans canonical user-home rewrites only for verified `sessions` and `archived_sessions` files inside PDD runtime folders.**

```mermaid
flowchart TD
  A["Inspect rollout path"] --> B{"Already in user home?"}
  B -- Yes --> N1["Skip canonical path"]
  B -- No --> C{"Safe PDD session path?"}
  C -- No --> N2["Skip non-qualifying path"]
  C -- Yes --> D{"Target file exists?"}
  D -- No --> N3["Skip missing target"]
  D -- Yes --> E["Plan repair to user home"]
```

First check `user_codex_home` and `runtime_root`. If either is empty after trimming whitespace, skip every row in `rows` with `reason` `"outside-runtime-root"` and emit `0` repairs so an empty string never collapses to `"/"`. Otherwise normalize `user_codex_home` and `runtime_root` by replacing every `\` with `/` and stripping trailing `/` characters while preserving `"/"` if the normalized value is root. Define a root's prefix as `"/"` when the normalized root is `"/"`, and `<normalized_root>/` otherwise so sibling directories such as `/home/sam/.codex-other` never match `/home/sam/.codex`. `runtime_root` (`<stateDir>/codex-runtime`) is expected outside `user_codex_home`; nesting `runtime_root` inside `user_codex_home` is out of scope.

For each row in `rows`, normalize every `\` to `/` on a working copy of `row.rollout_path` for inspection while preserving `row.rollout_path` verbatim in `old_path` and `skipped.rollout_path` for exact SQLite matching. Prefix comparisons are case-sensitive (fail-safe), and every planned `new_path` uses forward slashes `/`.

Evaluate each row in strict top-to-bottom order and stop at the first matching rule:

| # | Case | Result |
|---|---|---|
| 1 | The normalized `rollout_path` starts with the `user_codex_home` prefix. | Skip with `reason` `"already-canonical"`. |
| 2 | The normalized `rollout_path` does not start with the `runtime_root` prefix. | Skip with `reason` `"outside-runtime-root"`. |
| 3 | Split the suffix after the `runtime_root` prefix by `/`. Any segment is empty (`""`, such as `//` or a trailing `/`), `"."`, or `".."`. | Skip with `reason` `"unsafe-path"`. |
| 4 | The suffix has fewer than `2` segments, or segment `0` (`runtime_dir`) does not start with `"pane-"` followed by at least `1` character or `"pdd-codex-"` followed by at least `1` character. | Skip with `reason` `"outside-runtime-root"`. |
| 5 | Segment `1` (`bucket`) is neither `"sessions"` nor `"archived_sessions"`, or there are fewer than `3` segments (`rest` is empty, such as `pane-abc/sessions` or `pane-abc/logs`). | Skip with `reason` `"not-session-rollout"`. |
| 6 | Build `new_path` as `<user_codex_home>/<bucket>/<rest joined by "/">` (or `"/<bucket>/<rest joined by "/">"` when `user_codex_home` is `"/"`). `row.user_file_exists` is `false`. | Skip with `reason` `"target-missing"` so the planner never rewrites to a non-existent file. |
| 7 | `row.user_file_exists` is `true`. | Add `{ thread_id: row.thread_id, old_path: row.rollout_path, new_path }` to `repairs`. |

Each skipped entry records `{ thread_id: row.thread_id, rollout_path: row.rollout_path, reason }`. Sort `repairs` in Unicode code-point order by `thread_id`, then `old_path`. Sort `skipped` in Unicode code-point order by `thread_id`, then `rollout_path`.

For example: with `user_codex_home` `"/home/sam/.codex"` and `runtime_root` `"/home/sam/.local/state/pdd/codex-runtime"`, thread `t-1` at `"/home/sam/.local/state/pdd/codex-runtime/pane-abc123/sessions/2026/12/19/rollout-t1.jsonl"` with `user_file_exists` `true` goes into `repairs` with `new_path` `"/home/sam/.codex/sessions/2026/12/19/rollout-t1.jsonl"`, while `"pane-abc/sessions"` goes into `skipped` with `reason` `"not-session-rollout"` and `"pane-/sessions/r.jsonl"` goes into `skipped` with `reason` `"outside-runtime-root"`.

### `apply_codex_rollout_path_repairs`

**Scans each `<user_codex_home>/state_*.sqlite` index read-only with a bounded busy timeout, verifies candidate target files on disk, and writes repairs in one short transaction per database while failing open on missing, locked, or unreadable files.**

`sqlite_paths` lists the `<user_codex_home>/state_*.sqlite` index files (excluding `-wal` and `-shm` siblings, since Codex's `sqlite_home` defaults to `user_codex_home`, `~/.codex`) and `runtime_root` is `<stateDir>/codex-runtime`. Clamp `busy_timeout_ms` to the closed range `[1, 2000]` (at least `1` and at most `2000` milliseconds) and pass that bounded timeout to both `sqlite.read_thread_rollouts` and `sqlite.update_thread_rollout_paths` so a locked database can never block launch or exit. Sort `sqlite_paths` in Unicode code-point order and process each `db_path` independently so one missing, locked, or failing database never stops later files from being repaired.

For each `db_path` in sorted order:

1. Call `sqlite.read_thread_rollouts` with `{ db_path, busy_timeout_ms: effective_timeout }` to read `{ status, rows }` read-only (`status` is `"ok"`, `"missing"`, `"locked"`, or `"error"`, where `"error"` covers a corrupt database, missing `threads` table, schema mismatch, read-only filesystem, or any other SQLite failure).
2. If `status` is `"missing"`, record `{ db_path, status: "skipped_missing", repaired_count: 0, skipped_count: 0 }` and continue to the next file without calling `fs.is_regular_file` or `sqlite.update_thread_rollout_paths`.
3. If `status` is `"locked"`, record `{ db_path, status: "skipped_locked", repaired_count: 0, skipped_count: 0 }` and continue to the next file without calling `fs.is_regular_file` or `sqlite.update_thread_rollout_paths`.
4. If `status` is any other non-`"ok"` value (including `"error"`), record `{ db_path, status: "skipped_error", repaired_count: 0, skipped_count: 0 }` and continue to the next file without calling `fs.is_regular_file` or `sqlite.update_thread_rollout_paths`.
5. When `status` is `"ok"`, inspect each row against the blank-root guard and Rules 1–5 of `plan_codex_rollout_path_repairs`. Only for rows that structurally pass Rules 1–5 and yield a candidate canonical `new_path`, call `fs.is_regular_file` with `{ path: new_path }` at scan time (following symlinks to verify a regular file exists) to set `user_file_exists`. For rows that fail the blank-root guard or Rules 1–5, skip the filesystem check and pass `user_file_exists: false`. The short window between scan-time `fs.is_regular_file` and the write transaction is accepted as safe because every SQLite update matches both `id` and `old_path`.
6. Run `plan_codex_rollout_path_repairs` with `{ user_codex_home, runtime_root, rows: enriched_rows }` to produce sorted `repairs` and `skipped`.
7. If `repairs` is empty, do not call `sqlite.update_thread_rollout_paths` (taking zero write lock) and record `{ db_path, status: "unchanged", repaired_count: 0, skipped_count: skipped.length }`.
8. When `repairs` is non-empty, call `sqlite.update_thread_rollout_paths` once for that database with `{ db_path, busy_timeout_ms: effective_timeout, repairs }` (`status` is `"ok"`, `"locked"`, or `"error"`). The update runs in one short transaction matching both `id = thread_id` and `rollout_path = old_path` on `threads.rollout_path`, leaving conversation contents, thread IDs, and archived flags untouched.
   - If `sqlite.update_thread_rollout_paths` returns `status` `"ok"`, record `{ db_path, status: "repaired", repaired_count: updated, skipped_count: skipped.length }`.
   - If `sqlite.update_thread_rollout_paths` returns `status` `"locked"`, fail open and record `{ db_path, status: "skipped_locked", repaired_count: 0, skipped_count: skipped.length }`.
   - If `sqlite.update_thread_rollout_paths` returns any other non-`"ok"` status (including `"error"`), fail open and record `{ db_path, status: "skipped_error", repaired_count: 0, skipped_count: skipped.length }`.
   - On any fail-open write (`"skipped_locked"` or `"skipped_error"`), `repaired_count` is `0` and `skipped_count` reports only `skipped.length` (the unapplied planned repairs are counted in neither `repaired_count` nor `skipped_count`).

Return `{ repaired_count, files }` where `files` is sorted in Unicode code-point order by `db_path` and top-level `repaired_count` is the sum of `file.repaired_count` across `files`.

For example: given `busy_timeout_ms` `9000` and four files (`state_1.sqlite` missing, `state_2.sqlite` locked on read, `state_2b.sqlite` returning `"error"` on read, and `state_3.sqlite` with one qualifying pane thread whose target file exists), both SQLite ports receive `busy_timeout_ms` `2000`, `files` reports `"skipped_missing"`, `"skipped_locked"`, `"skipped_error"`, and `"repaired"` (`repaired_count` `1`) in `db_path` order, and top-level `repaired_count` is `1`.
