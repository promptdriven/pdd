# Detect and refresh stale PDD instruction blocks

As a developer using PDD with coding agents, I want `pdd doctor` to flag outdated `<!-- pdd:start -->` blocks and `pdd init` / `pdd setup` to refresh only the managed span, so that my agents never chase retired commands and my custom instructions stay intact.

## Acceptance criteria

1. **doctor-warns-stale-repo-block** `pdd doctor` flags a stale repository `AGENTS.md` block referencing `pdd run`, `pdd workflow run`, `RUNBOOK.md`, and `pdd-prompting` with `stale-pdd-block`, recommends `pdd init`, exits with code 1, and writes zero files.
2. **doctor-warns-stale-global-block** `pdd doctor` flags stale global `~/.codex/AGENTS.md` and `~/.agents/AGENTS.md` blocks with `stale-pdd-block`, recommends `pdd setup`, exits with code 1, and writes zero files.
3. **init-refreshes-repo-block** `pdd init` replaces only the `<!-- pdd:start -->` to `<!-- pdd:end -->` span in the repository `AGENTS.md` with the current Prompt Space block while keeping custom user lines above and below unchanged.
4. **setup-refreshes-global-blocks** `pdd setup --update` refreshes only the `<!-- pdd:start -->` to `<!-- pdd:end -->` spans in existing stale global files (`~/.codex/AGENTS.md`, `~/.agents/AGENTS.md`), preserves user lines outside the markers, creates no `~/.claude/CLAUDE.md`, and leaves repository files untouched.
5. **doctor-clean-after-refresh** After refreshing the repository and global blocks, `pdd doctor` reports clean instructions with zero `stale-pdd-block` findings.

## Rules to check

- `pdd doctor` is strictly read-only. Forbidden: writing or modifying any repository or global file during `pdd doctor`.
- `pdd setup` refreshes only existing global managed blocks. Forbidden: modifying repository files or altering user text outside `<!-- pdd:start -->` and `<!-- pdd:end -->`.

```pdd-boundary
prompts/cli/doctor.prompt.md
prompts/cli/project-setup.prompt.md
```
