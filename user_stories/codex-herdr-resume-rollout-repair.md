# Keep Codex conversations resumable after a Herdr pane closes

As a developer using `pdd codex` in Herdr panes, I want saved conversations across all PDD temporary Codex homes to keep durable `~/.codex/sessions/` paths in both `threads` and `rollout_migration_skipped_rollouts`, leaked dead `pane-*` directories to auto-sweep safely after repair, and temporary runtime `hooks.state` entries to stay out of `~/.codex/config.toml`, so that `pdd codex resume --all` finds and opens every saved conversation with its history intact and without leaving clutter behind.

## Acceptance criteria

1. **rewrite-pane-rollout-on-exit** `canonicalize_rollout_path` rewrites a Herdr runtime path `state/codex-runtime/pane-ab12c/sessions/2026/12/19/rollout-1.jsonl` to `home/.codex/sessions/2026/12/19/rollout-1.jsonl` (`rewritten: true`, `reason: "rewritten"`) when that durable file exists.
2. **auto-heal-vanished-pane-rows** `repair_codex_rollout_paths` heals existing dead `pane-*`, `pdd-codex-pin-*`, `agy-runtime/*/home/.codex`, `pdd/codex-home`, and `archived_sessions` rows in `threads` AND repairs `rollout_migration_skipped_rollouts` rows in one batch while leaving already-durable `home/.codex/sessions/...` rows untouched and avoiding duplicate target conflicts.
3. **skip-missing-target-file** When the durable file does not exist under `home/.codex/sessions/`, `canonicalize_rollout_path` leaves the row unchanged (`rewritten: false`, `reason: "missing_target"`).
4. **reject-path-traversal** Malicious traversal paths like `state/codex-runtime/pane-ab12c/sessions/../../etc/passwd` and `state/agy-runtime/../home/.codex/sessions/2026/12/19/rollout-1.jsonl` are refused (`rewritten: false`, `reason: "unsafe_path"`).
5. **preserve-unrelated-paths** A rollout path outside PDD temporary Codex homes such as `custom/other/sessions/rollout-9.jsonl` is left untouched (`rewritten: false`, `reason: "not_runtime_path"`).
6. **sweep-dead-pane-dirs-safely** `plan_orphaned_pane_sweep` marks dead PID-tracked `pane-*` folders and legacy `pane-*` folders older than 1 hour for removal while keeping the active current pane, live-PID panes, recent legacy panes, symlinked `pane-*` entries, foreign-owned dirs, and non-`pane-*` directories.
7. **strip-temp-runtime-hook-state** `filter_codex_hook_state_writeback` strips `hooks.state` keys referencing `codex-runtime/pane-*`, `codex-runtime/pdd-codex-pin-*`, `codex-runtime/pdd-codex-*`, `agy-runtime/*/home/.codex`, `pdd/codex-home`, or the active runtime home while preserving real user `~/.codex/hooks.json:...` and plugin `gitkraken-hooks@...` entries.

## Rules to check

- Repair never rewrites a row whose durable file is missing or escapes `~/.codex`. Forbidden: emitting an update for `missing_target`, `unsafe_path`, `already_durable`, or `not_runtime_path`.
- Repair never drops rows or alters conversation content; only `threads.rollout_path` and `rollout_migration_skipped_rollouts.rollout_path` are canonicalized atomically via compare-and-swap.
- Orphaned pane cleanup never removes the current pane, any live-PID pane, recent legacy panes, symlinks, foreign-owned entries, or non-`pane-*` directories.
- Config writeback normalization never removes real user `~/.codex/hooks.json:...` or plugin hook entries.
