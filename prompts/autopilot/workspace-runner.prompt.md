# Autopilot workspace runner and OS process-group boundary

Own `src/autopilot/workspace-runner.mjs`. It builds strictly allowlisted secret-free child environments, creates/removes flat 1-hop git worktrees (supporting stacked Prompt-Space -> Code-Space branches), enforces OS process-group reaping (`SIGTERM -> SIGKILL`) and optional low CPU priority (`nice +10`) on laptops, classifies runner failures cleanly, and executes AI stages with clean file handoffs (`input.json` -> `out.json`).

## Domain decisions

- **Secret-free child environment (`buildChildEnv`).** Copies only safe runtime variables (`HOME`, `PATH`, `USER`, `LOGNAME`, `SHELL`, `TMPDIR`, `LANG`, `LC_*`, `TERM`, `COLORTERM`, `TZ`, `XDG_*`, proxies, TLS certs) and provider-scoped config/endpoint variables (`CODEX_HOME`, `CLAUDE_CONFIG_DIR`, `GEMINI_CLI_HOME`, `AGY_HOME`, etc.), unconditionally stripping `GH_TOKEN`, `GITHUB_TOKEN`, API keys, parent harness markers, and generic secret-suffix keys. Appends existing non-symlink `~/.cargo/bin` and `~/.local/bin` directories to child `PATH` when missing so non-login SSH/systemd shells can find installed toolchains (`cargo`, `uv`, etc.). Sets `GH_CONFIG_DIR: '/nonexistent'` on agent subprocesses so agents never inherit `~/.config/gh/hosts.yml` credentials, and when `noPr: true`, additionally sets `PDD_AUTOPILOT_NO_PR=1` and git push disable (`GIT_CONFIG_COUNT=1`, `remote.origin.pushurl=DISABLED`).
- **Flat 1-hop worktrees (`createIssueWorktree`, `removeIssueWorktree`).** Never modifies uncommitted edits in the user's checkout. Supports creating a branch off `origin/<base>` or stacking a Code-Space branch directly on top of a Prompt-Space `baseBranch` commit (Greg's 2-PR style). Safely symlinks existing untracked local dependency directories (`node_modules`, `.venv`, `venv`) from the source repo into fresh worktrees while keeping `git status --porcelain` clean via `info/exclude` (and unlinking symlinks cleanly on removal without touching the source repo). Validates `worktreeRoot`, rejects symlinks, and cleans up bounded `after_create` / `before_remove` hooks.
- **OS process-group reaping (`SIGTERM -> SIGKILL`).** Spawns every child detached in its own OS process group on POSIX; timeouts, stalls, aborts, cap violations, or completion reap `-child.pid` (`SIGTERM`, wait `graceMs`, then `SIGKILL`) so zero orphan dev servers or zombie processes remain. On laptops (`osLowPriority: true`), runs children with OS low priority (`nice -n 10` when available).
- **Clean stage execution and file handoffs (`runStageInWorktree`).** Acquires a non-credit provider account lease (`allow_reset_credits: false` hard lock), passes `outJsonPath` for Anthropic-harness file handoff, auto-retries once without `--effort` if a provider rejects `--effort` as unsupported for the active model (without consuming a repair round), enforces turn/cost/timeout/stall/output caps, classifies failures into `outage` / `cap` / `code`, redacts all outputs, and releases leases cleanly in `finally`.

## Public contract

- Exports `buildChildEnv`, `createIssueWorktree`, `removeIssueWorktree`, `classifyRunnerFailure`, and `runStageInWorktree`.

## Dependencies

- [Account pool adapter](account-pool-adapter.prompt.md), [Providers](providers.prompt.md), and [Secret redaction](secret-redaction.prompt.md).
