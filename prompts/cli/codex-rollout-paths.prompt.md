# Codex rollout path normalization

Plans canonical user-home repairs for Codex SQLite thread rollout paths that point through a PDD temporary runtime folder.

When a Herdr pane closes and removes its temporary runtime folder, any saved conversation whose rollout path still points inside that folder disappears from `pdd codex resume --all` even though the real rollout file remains under `~/.codex`. Rewriting only verified runtime rollout paths back to `~/.codex` keeps saved conversations resumable without touching other paths or missing files.

**In short**
- Starts before `pdd codex` spawns `codex` and again on exit before removing a temporary `pane-*` runtime folder.
- Scope: only `pane-*` and `pdd-codex-*` runtime folders under `runtime_root`, only the `sessions` and `archived_sessions` buckets, and a single short SQLite update transaction with at most a `2`-second busy timeout.
- When a row does not qualify or its target file is missing: the planner skips it with a reason code and leaves the database row untouched.

![Inputs, outputs and dependencies of cli/codex-rollout-paths](../../.pdd/cards/cli/codex-rollout-paths.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan_codex_rollout_path_repairs` | `{ user_codex_home: text, runtime_root: text, rows: { thread_id: text, rollout_path: text, user_file_exists: bool }[] }` | `{ repairs: { thread_id: text, old_path: text, new_path: text }[], skipped: { thread_id: text, rollout_path: text, reason: text }[] }` | — | — |

</details>

## Keeping saved conversations resumable after a pane closes

Sam works in a Herdr pane running `pdd codex`, which launches Codex inside `<stateDir>/codex-runtime/pane-abc123` while sharing the SQLite thread index in `~/.codex`. Codex saves thread `t-1` with rollout path `<stateDir>/codex-runtime/pane-abc123/sessions/2026/12/19/rollout-t1.jsonl`, even though the real file lives at `~/.codex/sessions/2026/12/19/rollout-t1.jsonl`. Before the pane closes and deletes `pane-abc123`, `pdd codex` checks the index and rewrites `t-1` to `~/.codex/sessions/2026/12/19/rollout-t1.jsonl`. If a previous pane died unexpectedly, the next `pdd codex resume --all` launch runs the same pass before Codex opens the index. **Every saved Codex conversation stays visible and resumable in `pdd codex resume --all` after its temporary PDD runtime folder is gone.**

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

First normalize `user_codex_home` and `runtime_root` by replacing every `\` with `/` and stripping trailing `/` characters while preserving `"/"` if the normalized path is root. For each row in `rows`, normalize every `\` to `/` on a working copy of `rollout_path` for inspection while preserving the original `row.rollout_path` verbatim in `old_path` and `skipped.rollout_path`.

Evaluate each row in strict top-to-bottom order and stop at the first matching rule:

| # | Case | Result |
|---|---|---|
| 1 | The normalized `rollout_path` starts with `<user_codex_home>/` (or `"/"` when `user_codex_home` is `"/"`). | Skip with `reason` `"already-canonical"`. |
| 2 | The normalized `rollout_path` does not start with `<runtime_root>/` (or `"/"` when `runtime_root` is `"/"`). | Skip with `reason` `"outside-runtime-root"`. |
| 3 | Split the suffix after `<runtime_root>/` (or `"/"` when `runtime_root` is `"/"`) by `/`. Any segment is empty (`""`, such as `//`), `"."`, or `".."`. | Skip with `reason` `"unsafe-path"`. |
| 4 | The suffix has fewer than `3` segments `[runtime_dir, bucket, ...rest]`, or `runtime_dir` does not start with `"pane-"` or `"pdd-codex-"`. | Skip with `reason` `"outside-runtime-root"`. |
| 5 | `bucket` is neither `"sessions"` nor `"archived_sessions"`, or `rest` is empty. | Skip with `reason` `"not-session-rollout"`. |
| 6 | Build `new_path` as `<user_codex_home>/<bucket>/<rest joined by "/">` (or `"/<bucket>/<rest joined by "/">"` when `user_codex_home` is `"/"`). `row.user_file_exists` is `false`. | Skip with `reason` `"target-missing"` so the planner never rewrites to a non-existent file. |
| 7 | `row.user_file_exists` is `true`. | Add `{ thread_id: row.thread_id, old_path: row.rollout_path, new_path }` to `repairs`. |

Each skipped entry records `{ thread_id: row.thread_id, rollout_path: row.rollout_path, reason }`. Sort `repairs` lexicographically by `thread_id`, then `old_path`. Sort `skipped` lexicographically by `thread_id`, then `rollout_path`.

For example: with `user_codex_home` `"/home/sam/.codex"` and `runtime_root` `"/home/sam/.local/state/pdd/codex-runtime"`, thread `t-1` at `"/home/sam/.local/state/pdd/codex-runtime/pane-abc123/sessions/2026/12/19/rollout-t1.jsonl"` with `user_file_exists` `true` goes into `repairs` with `new_path` `"/home/sam/.codex/sessions/2026/12/19/rollout-t1.jsonl"`, while the same path with `user_file_exists` `false` goes into `skipped` with `reason` `"target-missing"`.

## Applying planned repairs to Codex's SQLite index

**`pdd codex` runs this repair pass on launch and on exit against `<sqlite_home>/state_*.sqlite`, updating only verified `threads.rollout_path` rows and failing open when the database is absent or locked.**

- On launch before spawning `codex`, `pdd codex` inspects `threads.rollout_path` in `<sqlite_home>/state_*.sqlite` so pre-existing or `SIGKILL`-orphaned pane paths are repaired before `pdd codex resume --all` reads the index.
- On exit after stopping any runtime app-server daemon and before deleting `pane-*`, `pdd codex` runs the same repair pass so conversations saved during the session point to `~/.codex` before the temporary folder disappears.
- Each pass scans the database read-only first so zero write lock is taken when `repairs` is empty.
- When `repairs` is non-empty, `pdd codex` updates only `threads.rollout_path` matching both `id` and `old_path` inside one short transaction with a busy timeout of at most `2` seconds, leaving conversation contents, thread IDs, and archived flags untouched.
- If a database file is missing or locked, the pass fails open without error so `pdd codex` is never blocked.
