# Codex rollout path repair

Canonicalizes temporary PDD Codex runtime rollout paths back to the user's durable `~/.codex/sessions/` and `~/.codex/archived_sessions/` files, repairs `threads.rollout_path` and `rollout_migration_skipped_rollouts.rollout_path` in Codex SQLite state databases, plans safe cleanup of orphaned `pane-*` directories, and strips temporary runtime `hooks.state` entries from `~/.codex/config.toml` writeback.

When `pdd codex` runs inside a Herdr pane (`codex-runtime/pane-*`), a pinned runtime folder (`codex-runtime/pdd-codex-pin-*`), a PDD-managed `pdd/codex-home`, or an AGY session (`agy-runtime/<session>/home/.codex` / `agy-rt/<session>/h/.codex`), `codex` writes the temporary symlinked path into `threads.rollout_path` and `rollout_migration_skipped_rollouts.rollout_path` inside `~/.codex/state_*.sqlite`, and may also write temporary `hooks.state` entries into `~/.codex/config.toml`. Once a temporary folder is removed or SIGKILLed, `pdd codex resume --all` loses the conversation with `missing source rollout`, leaked `pane-*` folders pile up in `codex-runtime/`, and dead `pane-*` hook entries pollute `~/.codex/config.toml`.

**In short**
- Starts on `pdd codex` startup (before launching `codex`, including `resume --all` — repairing SQLite paths strictly BEFORE sweeping dead `pane-*` directories) and on `pdd codex` exit (after stopping the pane app-server daemon, stripping temporary `hooks.state` writeback entries, and before deleting the temporary runtime directory).
- Limits: never creates SQLite files, never follows symlinked databases, sidecars, pane folders, or rollout targets, rejects `..` traversal, uses a `2000` ms SQLite busy timeout, keeps live/current/recent legacy `pane-*` folders untouched (`3600` s stale threshold for legacy folders without `.pdd-pane.pid`), and updates only rows whose durable file exists under `~/.codex`.
- When a database or table is absent, busy, or has no matching columns: it fails open without error so `pdd codex` always starts and exits cleanly.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/codex-rollout-repair](../../.pdd/cards/cli/codex-rollout-repair.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `canonicalize_rollout_path` | `{ rollout_path: text, user_codex_home: path, runtime_root?: path, active_runtime_dirs?: path[], existing_user_files: path[] }` | `{ rewritten: bool, target_path?: path, reason: "rewritten" \| "already_durable" \| "not_runtime_path" \| "unsafe_path" \| "missing_target" }` | — | — |
| `repair_codex_rollout_paths` | `{ user_codex_home: path, sqlite_home?: path, runtime_root?: path, active_runtime_dirs?: path[], rows: { id: text, rollout_path: text }[], skipped_rollout_rows?: { migration_id: text, rollout_path: text }[], existing_user_files: path[] }` | `{ scanned: int, repaired: int, skipped: int, updates: { id: text, old_path: text, new_path: text }[], skipped_rollouts_repaired: int, skipped_rollout_updates: { migration_id: text, old_path: text, new_path: text }[] }` | — | — |
| `plan_orphaned_pane_sweep` | `{ now_epoch_secs: int, legacy_stale_secs?: int, current_pane_name?: text, entries: { name: text, is_dir: bool, is_symlink: bool, owned_by_user: bool, owner_pid?: int, pid_alive?: bool, mtime_epoch_secs: int }[] }` | `{ remove: text[], keep: text[] }` | — | — |
| `filter_codex_hook_state_writeback` | `{ user_codex_home: path, runtime_codex_home?: path, hook_state_keys: text[] }` | `{ keep: text[], strip: text[] }` | — | — |

## Dependencies

- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)

</details>

## Healing a Herdr pane conversation with Alex

Alex runs `pdd codex` inside a Herdr pane. PDD creates `state/codex-runtime/pane-ab12c` with a `0600` `.pdd-pane.pid` marker (ignored by config writeback), launches `codex` with `CODEX_HOME` set to `pane-ab12c` and `sqlite_home` set to `home/.codex`. Codex writes the session file through the `sessions` symlink into `home/.codex/sessions/2026/12/19/rollout-1.jsonl` and records `state/codex-runtime/pane-ab12c/sessions/2026/12/19/rollout-1.jsonl` in `threads.rollout_path`. When Alex exits Codex, before PDD removes `pane-ab12c`, `filter_codex_hook_state_writeback` strips any `[hooks.state.".../pane-ab12c/..."]` pollution from `home/.codex/config.toml` while preserving real `~/.codex/hooks.json` and plugin hooks, and `repair_codex_rollout_paths` verifies `home/.codex/sessions/2026/12/19/rollout-1.jsonl` exists and rewrites `threads.rollout_path` and `rollout_migration_skipped_rollouts.rollout_path` atomically to `home/.codex/sessions/2026/12/19/rollout-1.jsonl`. Later, when Alex opens a new pane and runs `pdd codex resume --all`, startup repair first heals any pre-existing dead `codex-runtime/*`, `agy-runtime/*/home/.codex`, `agy-rt/*/h/.codex`, and `pdd/codex-home` rows, and then `plan_orphaned_pane_sweep` sweeps dead `pane-*` folders left behind by SIGKILLed panes without touching live panes or symlinks. **No row is ever rewritten unless its durable target file exists inside the user's `~/.codex` directory.**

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

1. Trim leading and trailing whitespace and normalize `\` separators to `/` for matching (stripping trailing `/` from `user_codex_home`, `runtime_root`, and `active_runtime_dirs`). If `rollout_path` is blank or contains a NUL byte or ASCII control character (`0x00..=0x1f`, `0x7f`) → `{ rewritten: false, reason: "unsafe_path" }`.
2. If `rollout_path` starts with `<user_codex_home>/sessions/` or `<user_codex_home>/archived_sessions/` → `{ rewritten: false, reason: "already_durable" }`.
3. Extract `(<segment>, <bucket>, <rel>)` where `<bucket>` is `"sessions"` or `"archived_sessions"` only when `rollout_path` matches one of:
   - `<active_dir>/<bucket>/<rel>` for any directory in `active_runtime_dirs`
   - `<runtime_root>/<child>/<bucket>/<rel>` where `<child>` is one non-empty path segment (such as `pane-ab12c`, `pdd-codex-pin-123`, `pdd-codex-501`, or `local-xyz`)
   - `<runtime_root_parent>/codex-home/<bucket>/<rel>` when `runtime_root` has a parent directory
   - Any path containing `/codex-runtime/<child>/<bucket>/<rel>` (or starting with `codex-runtime/<child>/<bucket>/<rel>`) where `<child>` is one non-empty path segment (this heals dead pane paths even across macOS `/var` vs `/private/var` aliases or moved state roots)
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
- In real execution against `sqlite_home` (defaulting to `user_codex_home`), discover regular non-symlink `state*.sqlite` files in `sqlite_home` (skipping any DB with symlinked `-wal`, `-shm`, or `-journal` sidecars), open read-write (never creating new files) with a `2000` ms busy timeout, inspect `PRAGMA table_info(threads)` and `PRAGMA table_info(rollout_migration_skipped_rollouts)`, and apply updates for whichever tables exist inside ONE `IMMEDIATE` transaction:
  - `threads`: `UPDATE threads SET rollout_path = ?1 WHERE id = ?2 AND rollout_path = ?3`
  - `rollout_migration_skipped_rollouts`: `UPDATE OR IGNORE rollout_migration_skipped_rollouts SET rollout_path = ?1 WHERE migration_id = ?2 AND rollout_path = ?3` (or `WHERE rollout_path = ?2` if the table has `rollout_path` without `migration_id`).
  Never delete rows, never modify conversation text, and fail open if a database or table is absent or temporarily locked.

For example: given `3` `threads` rows — one dead `pane-1` row, one `agy-runtime/session-9/home/.codex` row, and one already-durable row — plus `1` `skipped_rollout_rows` entry pointing into `pdd/codex-home`, `repair_codex_rollout_paths` returns `{ scanned: 3, repaired: 2, skipped: 1, updates: [...], skipped_rollouts_repaired: 1, skipped_rollout_updates: [...] }`.

## Orphaned pane cleanup

### `plan_orphaned_pane_sweep`

Classifies direct children of `codex-runtime/` into `{ remove, keep }` so `pdd codex` startup cleans up leaked `pane-*` folders left by SIGKILLed or crashed panes without touching active panes or symlinks.

**Run only AFTER `repair_codex_rollout_paths` has healed SQLite state, and never remove the current pane, a live-PID pane, a recent legacy pane, a symlink, or a foreign-owned directory.**

Check each entry in input order:
1. Default `legacy_stale_secs` to `3600` when omitted.
2. Keep the entry (append `name` to `keep`) if ANY of these hold:
   - `name` does not start with `"pane-"` or equals `"pane-"`
   - `current_pane_name` is set and `name == current_pane_name`
   - `is_symlink` is `true`
   - `is_dir` is `false`
   - `owned_by_user` is `false`.
3. If `owner_pid` is present and `owner_pid > 0`:
   - If `pid_alive` is `false` → append `name` to `remove`.
   - Otherwise (`pid_alive` is `true` or omitted) → append `name` to `keep`.
4. If `owner_pid` is absent or `<= 0` (legacy `pane-*` created without `.pdd-pane.pid`):
   - If `now_epoch_secs - mtime_epoch_secs >= legacy_stale_secs` → append `name` to `remove`.
   - Otherwise → append `name` to `keep`.

On disk, `pane_home` writes a `0600` `.pdd-pane.pid` file containing the launcher PID inside each new `pane-*` folder (ignored by `codex_mirror` as `.pdd-*` bookkeeping), and before deleting a dead `pane-*` folder that contains `app-server-*` or `ipc` entries, the sweeper stops any orphaned `codex app-server` daemon inside it cleanly first and then removes the folder without following symlinks.

## Hook state writeback hygiene

### `filter_codex_hook_state_writeback`

Classifies `hooks.state` keys from `~/.codex/config.toml` into `{ keep, strip }` so temporary PDD runtime paths never pollute `~/.codex/config.toml` while real user and plugin hook trust entries stay intact.

**Preserve user `~/.codex` and plugin hook entries verbatim; strip every key referencing the active runtime home or any temporary PDD Codex runtime path.**

For each key in `hook_state_keys` in input order:
1. Normalize `\` to `/` and trim trailing `/` from `user_codex_home` and `runtime_codex_home`.
2. If the normalized key starts with `<user_codex_home>/` → append to `keep`.
3. Otherwise append to `strip` if ANY of these match:
   - `runtime_codex_home` is non-empty and the normalized key starts with `<runtime_codex_home>/`
   - The normalized key contains (at start or immediately after `/`) any of:
     - `codex-runtime/pane-<child>/`
     - `codex-runtime/pdd-codex-pin-<child>/`
     - `codex-runtime/pdd-codex-<child>/`
     - `agy-runtime/<session>/home/.codex/`
     - `agy-rt/<session>/h/.codex/`
     - `pdd/codex-home/`
     where `<child>` / `<session>` is one non-empty path segment other than `.` or `..`.
4. Otherwise (such as plugin keys like `gitkraken-hooks@gitkraken:hooks/hooks.json:session_start:0:0` or custom external hook paths) → append to `keep`.

On disk during `normalize_codex_config_writeback`, stripped keys are omitted from `hooks.state` (removing empty `[hooks.state]` / `[hooks]` tables if no keys remain), surgically removed without disturbing user comments whenever exact TOML equivalence holds, and self-healed even when `config.toml` already contained pre-existing dead `pane-*` hook entries before launch.
