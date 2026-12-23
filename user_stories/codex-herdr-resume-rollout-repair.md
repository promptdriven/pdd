# Keep Codex conversations resumable after a Herdr pane closes

As a developer using Codex in Herdr, I want to reopen a saved conversation from a new pane, so that I can continue with its history intact.

## Acceptance criteria

1. **rewrite-pane-rollout-on-exit** After Alex's Herdr pane closes, `pdd codex resume --all` can reopen "Release checklist" from the saved history under `home/.codex/sessions/2026/12/19/rollout-1.jsonl`.
2. **auto-heal-vanished-pane-rows** Opening the picker also recovers older conversations whose panes are already gone, including archived history. Existing working paths are left alone, and a history index with zero repairs is opened read-only.
3. **skip-missing-target-file** If the saved file is missing, the existing history entry is left alone. Paths outside PDD's temporary homes are left alone, and paths that try to escape a temporary home are refused.
4. **sweep-dead-pane-dirs-safely** PDD clears dead panes after successfully checking the history index. If an index is missing, cannot be checked or repaired, or still points into a pane, PDD keeps the affected directories and still opens Codex. It also keeps panes whose Codex process may still be running.
5. **strip-temp-runtime-hook-state** PDD removes the trust entry for its injected Herdr resume hook and preserves personal and plugin approvals, including personal hooks copied into the same pane.
6. **windows-history-paths** A saved history path from a Windows runtime can be found using either Windows or forward-slash separators.
