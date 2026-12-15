# Reopen PDD agent panes in Herdr

As a terminal user who works in Herdr panes, I want each PDD agent to reopen its conversation through PDD, so that my restored pane uses the PDD gateway.

## Acceptance criteria

1. **claude-pane** A Herdr pane running `pdd claude` with conversation `claude-42` offers Herdr the command `["pdd", "claude", "--resume", "claude-42"]`.
2. **codex-pane** A Herdr pane running `pdd codex` with conversation `codex-42` offers Herdr the command `["pdd", "codex", "resume", "codex-42"]`.
3. **agy-pane** A Herdr pane running `pdd agy` with conversation `agy-42` offers Herdr the command `["pdd", "agy", "--conversation", "agy-42"]`.
4. **outside-herdr** A PDD agent without a Herdr socket offers no resume command.
