# Codex rollout path repair

Canonicalizes temporary PDD Codex runtime rollout paths back to the user's durable `~/.codex/sessions/` and `~/.codex/archived_sessions/` files and repairs `threads.rollout_path` entries in Codex SQLite state databases.

When `pdd codex` runs inside a Herdr pane (`codex-runtime/pane-*`) or a pinned runtime folder (`codex-runtime/pdd-codex-pin-*`), `codex` writes the temporary symlinked path into `threads.rollout_path` inside `~/.codex/state_*.sqlite`. Once that temporary folder is removed on exit, `pdd codex resume --all` loses the conversation with `missing source rollout` even though the rollout JSONL file still exists under `~/.codex/sessions/`.

**In short**
- Starts on `pdd codex` startup (before launching `codex`, including `resume --all`) and on `pdd codex` exit (after stopping the pane app-server daemon and before deleting the temporary runtime directory).
- Limits: never creates SQLite files, never follows symlinked databases or rollout targets, rejects `..` traversal, uses a `2000` ms SQLite busy timeout, and updates only rows whose durable file exists under `~/.codex`.
- When a database is absent, busy, or has no `threads` table: it fails open without error so `pdd codex` always starts and exits cleanly.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/codex-rollout-repair](../../.pdd/cards/cli/codex-rollout-repair.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `canonicalize_rollout_path` | `{ rollout_path: text, user_codex_home: path, runtime_root?: path, active_runtime_dirs?: path[], existing_user_files: path[] }` | `{ rewritten: bool, target_path?: path, reason: "rewritten" \| "already_durable" \| "not_runtime_path" \| "unsafe_path" \| "missing_target" }` | — | — |
| `repair_codex_rollout_paths` | `{ user_codex_home: path, sqlite_home?: path, runtime_root?: path, active_runtime_dirs?: path[], rows: { id: text, rollout_path: text }[], existing_user_files: path[] }` | `{ scanned: int, repaired: int, skipped: int, updates: { id: text, old_path: text, new_path: text }[] }` | — | — |

## Dependencies

- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)

</details>

## Healing a Herdr pane conversation with Alex

Alex runs `pdd codex` inside a Herdr pane. PDD launches `codex` with `CODEX_HOME` set to `state/codex-runtime/pane-ab12c` and `sqlite_home` set to `home/.codex`. Codex writes the session file through the `sessions` symlink into `home/.codex/sessions/2026/12/19/rollout-1.jsonl` and records `state/codex-runtime/pane-ab12c/sessions/2026/12/19/rollout-1.jsonl` in `threads.rollout_path`. When Alex exits Codex, before PDD removes `pane-ab12c`, `repair_codex_rollout_paths` verifies `home/.codex/sessions/2026/12/19/rollout-1.jsonl` exists and rewrites `threads.rollout_path` atomically to `home/.codex/sessions/2026/12/19/rollout-1.jsonl`. Later, when Alex opens a new pane and runs `pdd codex resume --all`, startup repair also heals any pre-existing dead `codex-runtime/pane-*` rows from older sessions so every saved conversation appears under Active with its full history intact. **No row is ever rewritten unless its durable target file exists inside the user's `~/.codex` directory.**

## Path canonicalization rules

### `canonicalize_rollout_path`

Decides whether one recorded `threads.rollout_path` value points through a PDD Codex runtime directory and maps it safely to the user's durable `~/.codex` path.

**Check safety, already-durable status, runtime-prefix match, relative-path containment, and durable file existence in strict order.**

```mermaid
flowchart TD
  A["Inspect rollout_path"] --> B{"Clean non-blank path?"}
  B -- No --> U["Return unsafe_path"]
  B -- Yes --> C{"Already under user_codex_home?"}
  C -- Yes --> D["Return already_durable"]
  C -- No --> E{"Under PDD codex-runtime?"}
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
3. Extract `(<bucket>, <rel>)` where `<bucket>` is `"sessions"` or `"archived_sessions"` only when `rollout_path` matches one of:
   - `<active_dir>/<bucket>/<rel>` for any directory in `active_runtime_dirs`
   - `<runtime_root>/<child>/<bucket>/<rel>` where `<child>` is one non-empty path segment (such as `pane-ab12c`, `pdd-codex-pin-123`, `pdd-codex-501`, or `local-xyz`)
   - Any path containing `/codex-runtime/<child>/<bucket>/<rel>` (or starting with `codex-runtime/<child>/<bucket>/<rel>`) where `<child>` is one non-empty path segment (this heals dead pane paths even across macOS `/var` vs `/private/var` aliases or moved state roots).
   If none match → `{ rewritten: false, reason: "not_runtime_path" }`.
4. Validate `<rel>`: it must be non-empty, must not start with `/`, and must contain zero empty, `.`, or `..` path segments (and `<child>` must not be `.` or `..`). If invalid → `{ rewritten: false, reason: "unsafe_path" }`.
5. Construct `target_path = <user_codex_home>/<bucket>/<rel>`. If `target_path` is not present in `existing_user_files` (on disk: not a regular non-symlink file inside canonical `user_codex_home`) → `{ rewritten: false, reason: "missing_target" }`.
6. Otherwise return `{ rewritten: true, target_path, reason: "rewritten" }`.

For example: `rollout_path: "state/codex-runtime/pane-ab12c/sessions/2026/12/19/rollout-1.jsonl"` with `user_codex_home: "home/.codex"` and `existing_user_files: ["home/.codex/sessions/2026/12/19/rollout-1.jsonl"]` returns `{ rewritten: true, target_path: "home/.codex/sessions/2026/12/19/rollout-1.jsonl", reason: "rewritten" }`.

## Batch SQLite repair

### `repair_codex_rollout_paths`

Scans candidate `threads` rows, calls `canonicalize_rollout_path` for each row in order, and returns `{ scanned, repaired, skipped, updates }` containing every safe compare-and-swap update `{ id, old_path, new_path }`.

**Every row is evaluated independently, non-matching or unsafe rows stay untouched, and real SQLite updates commit atomically with compare-and-swap predicates.**

- `scanned` equals the total number of input `rows`.
- For each row `{ id, rollout_path }`, evaluate `canonicalize_rollout_path`. When `rewritten` is `true`, append `{ id, old_path: rollout_path, new_path: target_path }` to `updates` and increment `repaired`; otherwise increment `skipped`.
- In real execution against `sqlite_home` (defaulting to `user_codex_home`), discover regular non-symlink `state*.sqlite` files in `sqlite_home`, skip files whose `threads` table lacks `id` or `rollout_path`, open read-write (never creating new files) with a `2000` ms busy timeout, and apply all updates inside one `IMMEDIATE` transaction using `UPDATE threads SET rollout_path = ?1 WHERE id = ?2 AND rollout_path = ?3` so concurrent Codex updates are never clobbered. Never delete rows, never modify conversation text, and fail open if a database is absent or temporarily locked.

For example: given `3` rows — one dead `pane-1` row with an existing durable file, one already-durable row, and one unrelated path — `repair_codex_rollout_paths` returns `{ scanned: 3, repaired: 1, skipped: 2, updates: [...] }`.
