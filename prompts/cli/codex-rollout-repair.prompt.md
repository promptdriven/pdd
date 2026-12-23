# Codex rollout path repair

Keeps Codex conversations accessible after a temporary PDD home is removed.

Codex may record the temporary path even though the history file lives in the user's Codex home. When that path disappears, the saved conversation can disappear from the picker.

**In short**
- Checks history before Codex starts and after it exits, before disposing of temporary homes.
- Checks each index read-only first, with a `2000` ms SQLite busy timeout per connection.
- Keeps a pane if an index could not be checked or still points into that pane.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/codex-rollout-repair](../../.pdd/cards/cli/codex-rollout-repair.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `canonicalize_rollout_path` | `{ rollout_path: text, user_codex_home: path, runtime_root?: path, active_runtime_dirs?: path[], existing_user_files: path[] }` | `{ rewritten: bool, target_path?: path, reason: "rewritten" \| "already_durable" \| "not_runtime_path" \| "unsafe_path" \| "missing_target" }` | — | — |
| `repair_codex_rollout_paths` | `{ user_codex_home: path, sqlite_home?: path, runtime_root?: path, active_runtime_dirs?: path[], rows: { id: text, rollout_path: text }[], skipped_rollout_rows?: { migration_id: text, rollout_path: text }[], existing_user_files: path[] }` | `{ scanned: int, repaired: int, skipped: int, updates: { id: text, old_path: text, new_path: text }[], skipped_rollouts_repaired: int, skipped_rollout_updates: { migration_id: text, old_path: text, new_path: text }[] }` | — | — |
| `plan_orphaned_pane_sweep` | `{ sqlite_clean: bool, referenced_panes: text[], current_pane_name?: text, entries: { name: text, is_dir: bool, is_symlink: bool, owned_by_user: bool, owner_alive?: bool, child_alive?: bool }[] }` | `{ remove: text[], keep: text[] }` | — | — |
| `filter_codex_hook_state_writeback` | `{ hook_state_keys: text[], managed_hook_keys: text[] }` | `{ keep: text[], strip: text[] }` | — | — |
| `apply_codex_rollout_path_repairs` | `{ user_codex_home: path, runtime_root: path, sqlite_paths: path[], busy_timeout_ms: int }` | `{ repaired_count: int, sqlite_clean: bool }` | — | `sqlite.read_thread_rollouts`, `fs.is_regular_file`, `sqlite.update_thread_rollout_paths` |

## External ports

- `sqlite.read_thread_rollouts` — `{ db_path: path, busy_timeout_ms: int }` → `{ status: text, rows: { thread_id: text, rollout_path: text }[] }`
- `fs.is_regular_file` — `{ path: path }` → `{ exists: bool }`
- `sqlite.update_thread_rollout_paths` — `{ db_path: path, busy_timeout_ms: int, repairs: { thread_id: text, old_path: text, new_path: text }[] }` → `{ status: text, updated: int }`

## Dependencies

- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)

</details>

## Healing a Herdr pane conversation with Alex

Alex saves "Release checklist" in a Codex pane. Codex writes the history to `home/.codex/sessions/2026/12/19/rollout-1.jsonl` and records its temporary path through `state/codex-runtime/pane-ab12c`. When Codex exits, PDD verifies the saved file and updates the index before disposing of the pane. **Alex can reopen "Release checklist" with `pdd codex resume --all` in a new pane.**

## Path canonicalization rules

### `canonicalize_rollout_path`

Decides whether one recorded `rollout_path` value points through any temporary PDD Codex runtime home and maps it safely to the user's durable `~/.codex` path.

**Check safety, already-durable status, temporary-home prefix match, relative-path containment, and durable file existence in strict order.**

```mermaid
flowchart TD
  A["Inspect rollout_path"] --> B{"Clean non-blank path?"}
  B -- No --> U["Return unsafe_path"]
  B -- Yes --> C{"Already under user_codex_home?"}
  C -- Yes --> D["Return already_durable"]
  C -- No --> E{"Under PDD temporary Codex home?"}
  E -- No --> N["Return not_runtime_path"]
  E -- Yes --> F{"Safe relative tail?"}
  F -- No --> U
  F -- Yes --> G{"Target file exists?"}
  G -- No --> M["Return missing_target"]
  G -- Yes --> R["Return rewritten + target_path"]
```

Check these rules from top to bottom:

1. Treat a blank user Codex home as `unsafe_path`. Normalize `\` separators to `/` for matching (stripping trailing `/` from `user_codex_home`, `runtime_root`, and `active_runtime_dirs`). If `rollout_path` is blank after trimming or contains a NUL byte or ASCII control character (`0x00..=0x1f`, `0x7f`) → `{ rewritten: false, reason: "unsafe_path" }`.
2. If `rollout_path` starts with `<user_codex_home>/sessions/` or `<user_codex_home>/archived_sessions/` → `{ rewritten: false, reason: "already_durable" }`.
3. Extract `(<segment>, <bucket>, <rel>)` where `<bucket>` is `"sessions"` or `"archived_sessions"` only when `rollout_path` matches one of:
   - `<active_dir>/<bucket>/<rel>` for any directory in `active_runtime_dirs`
   - `<runtime_root>/<child>/<bucket>/<rel>` where `<child>` is one non-empty path segment (such as `pane-ab12c`, `pdd-codex-pin-123`, `pdd-codex-501`, or `local-xyz`)
   - `<runtime_root_parent>/codex-home/<bucket>/<rel>` when `runtime_root` has a parent directory
   - Any path containing `/codex-runtime/<child>/<bucket>/<rel>` (or starting with `codex-runtime/<child>/<bucket>/<rel>`) where `<child>` starts with `pane-` or `pdd-codex-` followed by at least one character (this covers moved roots and path aliases)
   - Any path containing `/agy-runtime/<session>/home/.codex/<bucket>/<rel>` or `/agy-rt/<session>/h/.codex/<bucket>/<rel>` (or starting with `agy-runtime/<session>/home/.codex/` or `agy-rt/<session>/h/.codex/`) where `<session>` is one non-empty path segment
   - Any path containing `/pdd/codex-home/<bucket>/<rel>` (or starting with `pdd/codex-home/<bucket>/<rel>`).
   If none match → `{ rewritten: false, reason: "not_runtime_path" }`.
4. Validate `<segment>` (`<child>` or `<session>`) and `<rel>`: `<segment>` must be non-empty, must not be `.` or `..`, and must not contain `:`; `<rel>` must be non-empty, must not start with `/`, and must contain zero empty, `.`, `..`, or `:` path segments. If invalid → `{ rewritten: false, reason: "unsafe_path" }`.
5. Construct `target_path = <user_codex_home>/<bucket>/<rel>`. If `target_path` is not present in `existing_user_files` (on disk: not a regular non-symlink file inside canonical `user_codex_home`) → `{ rewritten: false, reason: "missing_target" }`.
6. Otherwise return `{ rewritten: true, target_path, reason: "rewritten" }`.

For example: `rollout_path: "state/codex-runtime/pane-ab12c/sessions/2026/12/19/rollout-1.jsonl"` with `user_codex_home: "home/.codex"` and `existing_user_files: ["home/.codex/sessions/2026/12/19/rollout-1.jsonl"]` returns `{ rewritten: true, target_path: "home/.codex/sessions/2026/12/19/rollout-1.jsonl", reason: "rewritten" }`.

## Batch SQLite repair

### `repair_codex_rollout_paths`

Scans candidate `threads` rows and optional `skipped_rollout_rows` (`rollout_migration_skipped_rollouts`), calls `canonicalize_rollout_path` for each row in order, and returns `{ scanned, repaired, skipped, updates, skipped_rollouts_repaired, skipped_rollout_updates }`.

**Every row is evaluated independently, non-matching or unsafe rows stay untouched, and real SQLite updates across both tables commit together in one atomic `IMMEDIATE` transaction with compare-and-swap predicates.**

- `scanned` equals the total number of input `rows` (from `threads`).
- For each `threads` row `{ id, rollout_path }`, evaluate `canonicalize_rollout_path`. When `rewritten` is `true`, append `{ id, old_path: rollout_path, new_path: target_path }` to `updates` and increment `repaired`; otherwise increment `skipped`.
- For each optional `skipped_rollout_rows` entry `{ migration_id, rollout_path }` (defaulting to empty `[]`), evaluate `canonicalize_rollout_path`. When `rewritten` is `true`, skip it if `(migration_id, target_path)` already exists in `skipped_rollout_rows` or was already claimed by an earlier update for the same `migration_id`; otherwise record `(migration_id, target_path)` as claimed, append `{ migration_id, old_path: rollout_path, new_path: target_path }` to `skipped_rollout_updates`, and increment `skipped_rollouts_repaired`.
- In real execution, check regular `state_*.sqlite` files in the selected SQLite home. An absolute `sqlite_home` override on the Codex command line takes precedence over `config.toml`, then `CODEX_SQLITE_HOME`, then the user Codex home. If a selected location cannot be determined safely, keep the pane. Reject database and sidecar symlinks. Older indexes without the optional migration table are valid. Missing required columns and read, row decoding, update or commit errors make the pass incomplete.
- Read each database with `SQLITE_OPEN_READ_ONLY`. When there are zero qualifying updates, do not take a write lock or open read-write. Otherwise open the same database read-write without creating it and apply updates in one transaction across both tables. Each update matches the previous path and row identity when the schema provides one. Preserve the previous path verbatim for that comparison.
- A missing durable file or a migration uniqueness conflict leaves the original row intact. Read both tables again inside a write transaction to identify any remaining pane references before committing. A skipped database, a failed write or an update that did not match makes the overall repair incomplete even if other databases succeeded. Never delete rows or change conversation content.

For example: given `3` `threads` rows — one dead `pane-1` row, one `agy-runtime/session-9/home/.codex` row, and one already-durable row — plus `1` `skipped_rollout_rows` entry pointing into `pdd/codex-home`, `repair_codex_rollout_paths` returns `{ scanned: 3, repaired: 2, skipped: 1, updates: [...], skipped_rollouts_repaired: 1, skipped_rollout_updates: [...] }`.

## Orphaned pane cleanup

### `plan_orphaned_pane_sweep`

Classifies direct children of `codex-runtime/` into `{ remove, keep }` so `pdd codex` startup cleans up leaked `pane-*` folders left by SIGKILLed or crashed panes without touching active panes or symlinks.

**Remove a dead pane only after every database was checked successfully and no inspected row still points into that pane.**

When `sqlite_clean` is `false`, return every entry in `keep` and an empty `remove`. Otherwise check each entry in input order. Remove a directory only when all of these hold:

- Its name starts with `pane-` and has at least one more character.
- It is not the current pane, a symlink, a foreign-owned directory, or in `referenced_panes`.
- Both `owner_alive` and `child_alive` are explicitly `false`.

PDD records the launcher PID, the Codex child PID after it starts, the injected hook group index, and the selected SQLite home in the private `.pdd-pane.pid` file. A wrapper can be killed while its child still runs, so keep the pane when either PID is alive or unknown. Keep older panes without both PIDs; their age does not establish that Codex is gone. Keep a tracked pane if it recorded a different or unknown SQLite home. Identify orphan candidates before reading SQLite so a pane that exits during the check waits for a later pass. If a candidate has app-server artifacts, require the daemon stop to succeed and check the index again before removal. Keep a current pane that cannot be safely removed at shutdown.

## Hook state writeback hygiene

### `filter_codex_hook_state_writeback`

Classifies approval keys using exact keys for the Herdr resume hook PDD injected.

**Remove only the matching approval for PDD's injected hook and preserve the other approvals and settings.**

Keep the approvals for personal hooks, plugins, and personal hooks copied into the same pane. A key that merely resembles a PDD path stays in `keep`. Retain input order in both lists. Normalize path separators for matching while preserving the original keys. PDD derives the managed keys from the pane's own `hooks.json` path and recorded injected hook group index. An older pane with no record of the managed hook does not authorize removing its approvals. Edit matching TOML entries in place and keep comments and unrelated settings.

## Opening the index

### `apply_codex_rollout_path_repairs`

**Only an index with a qualifying repair is opened for writing.**

For the port-backed check, sort database paths by Unicode code point and check each independently. Clamp the timeout to `1` through `2000` ms for both SQLite calls. Use `sqlite.read_thread_rollouts` first. Only `ok` is a successful read. For each structurally eligible row, call `fs.is_regular_file` for the durable target. Build updates with the original `thread_id`, verbatim `old_path`, and durable `new_path`, sorted by `thread_id` then `old_path`. Call `sqlite.update_thread_rollout_paths` once per database with nonempty updates. Sum only the `updated` count from successful writes. Return `sqlite_clean: false` when the database list is empty, any read or write returns a status other than `ok`, or any planned update did not apply. With one successfully checked index containing only working paths, return `{ repaired_count: 0, sqlite_clean: true }`.
