# Keep Codex conversations resumable after a Herdr pane closes

As a developer using `pdd codex` in Herdr panes, I want saved conversations to keep durable `~/.codex/sessions/` paths after a pane closes and existing vanished pane entries to self-heal, so that `pdd codex resume --all` finds and opens every saved conversation with its history intact.

## Acceptance criteria

1. **rewrite-pane-rollout-on-exit** `canonicalize_rollout_path` rewrites a Herdr runtime path `state/codex-runtime/pane-ab12c/sessions/2026/12/19/rollout-1.jsonl` to `home/.codex/sessions/2026/12/19/rollout-1.jsonl` (`rewritten: true`, `reason: "rewritten"`) when that durable file exists.
2. **auto-heal-vanished-pane-rows** `repair_codex_rollout_paths` heals existing dead `pane-*`, `pdd-codex-pin-*`, and `archived_sessions` rows in one batch while leaving already-durable `home/.codex/sessions/...` rows untouched.
3. **skip-missing-target-file** When the durable file does not exist under `home/.codex/sessions/`, `canonicalize_rollout_path` leaves the row unchanged (`rewritten: false`, `reason: "missing_target"`).
4. **reject-path-traversal** A malicious traversal path like `state/codex-runtime/pane-ab12c/sessions/../../etc/passwd` is refused (`rewritten: false`, `reason: "unsafe_path"`).
5. **preserve-unrelated-paths** A rollout path outside PDD `codex-runtime/` such as `custom/other/sessions/rollout-9.jsonl` is left untouched (`rewritten: false`, `reason: "not_runtime_path"`).

## Rules to check

- Repair never rewrites a row whose durable file is missing or escapes `~/.codex`. Forbidden: emitting an update for `missing_target`, `unsafe_path`, `already_durable`, or `not_runtime_path`.
- Repair never drops rows or alters conversation content; only `threads.rollout_path` is canonicalized atomically via compare-and-swap.
