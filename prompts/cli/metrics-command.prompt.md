# Universal Autopilot metrics CLI

Own `src/cli/metrics-command.mjs`. Provide `pdd metrics` to measure Autopilot PR quality, merge conversion, post-merge reverts, and local ledger run outcomes for any GitHub repository and any custom timezone, day boundary, and window. Never emit targets or hardcode repository/host names.

## Domain decisions

- **Repository discovery.** Accept repeatable or comma-separated `--repo OWNER/REPO` values validated via `validateRepoName` (deduplicated case-insensitively, preserving first-seen order). When `--repo` is omitted, resolve the current checkout's GitHub repository from `git remote origin` via `resolvePinnedRepo`. If neither is available, exit `2` with a clear usage error asking for `--repo OWNER/REPO` or a GitHub checkout.
- **Configuration precedence.** Load optional `WORKFLOW.md` defaults (`metrics.timezone`, `metrics.day_start`, `metrics.window`, and `label`) via `loadWorkflow` when inside a git checkout (failing open to defaults outside a repo or if `WORKFLOW.md` is absent). Precedence:
  1. Timezone: `--tz` > `WORKFLOW.md` `metrics.timezone` > `Intl.DateTimeFormat().resolvedOptions().timeZone` > `'UTC'`.
  2. Day start: `--day-start` > `WORKFLOW.md` `metrics.day_start` > `'00:00'`.
  3. Window: explicit `--since`/`--until` > `--window` > `WORKFLOW.md` `metrics.window` > `'7d'`.
- **Dual-source graceful collection (GitHub + local ledger).**
  - **Local ledger:** Check whether `<stateRoot>/ledger/<shortHash(repo.toLowerCase())>.jsonl` exists; when present, read entries via `readLedger({ stateRoot, repoKey, limit: 5000, fs, env })` and mark `ledgerAvailable: true`. Never write to the ledger.
  - **GitHub API (skipped when `--offline` is true):** Use injected `deps.ghApi` or `createGhApi({ purpose: 'other', env, stateRoot })`. For each repository:
    - Paginate `GET repos/<owner>/<repo>/pulls?state=all&sort=updated&direction=desc&per_page=100&page=P` (up to 10 pages, stopping early once a page contains a PR with `updated_at < sinceMs` and no later PRs follow).
    - Query open issue count via GraphQL `repository.issues(states: OPEN).totalCount` (non-fatal; falls back to `null`).
    - When at least one merged Autopilot PR exists in the window, fetch `GET repos/<owner>/<repo>/commits?since=<sinceIso>&per_page=100` for revert detection (non-fatal if unavailable).
  - **Offline / degraded resilience:** When `--offline` is set, compute from local ledger entries (synthesizing PR records from ledger `prNumber` ticks when GitHub is skipped). When GitHub fails on a repo that has a local ledger, degrade gracefully with `sources.github = 'unavailable'` and record the concise error in `sources.warnings`. When GitHub fails and no local ledger exists for any requested repo, return exit `1` with an actionable stderr message (mentioning `gh auth login` or `--offline`).
- **Output modes & exit codes.**
  - Exit `0`: prints terminal summary (default), Markdown (`--markdown`), or indented JSON (`--json`, schema `pdd.metrics.v1`) to `stdout`, with empty `stderr`.
  - Exit `2`: invalid options, mutually exclusive flags (`--json` + `--markdown`, `--window` + `--since`/`--until`), invalid `--repo`/`--tz`/`--day-start`/`--window`/`--since`/`--until`, or no repository found.
  - Exit `1`: all data sources failed unexpectedly.

## Public contract

- `runMetricsCommand({ options, cwd, env, deps }) -> Promise<{ exitCode: number, stdout: string, stderr: string, report?: object }>`
  - `options`: parsed CLI flags (`--repo`, `--tz`, `--day-start`, `--window`, `--since`, `--until`, `--json`, `--markdown`, `--offline`).
  - `deps`: optional DI overrides (`now`, `fs`, `stateRoot`, `gitExec`, `ghApi`, `baseRef`, `systemTimezone`).

## Dependencies

- [Autopilot metrics model](metrics-model.prompt.md): pure window resolution, Autopilot PR classification, revert matching, aggregation, and text/Markdown formatting.
- [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md): `readLedger`.
- [Autopilot claims and trust](../autopilot/claims-and-trust.prompt.md): `resolvePinnedRepo`, `createGhApi`, `unwrapEnvelope`.
- [Autopilot workflow loader](../autopilot/workflow-loader.prompt.md): `loadWorkflow`.
- `src/shared/github-repo.mjs` (`validateRepoName`) and `src/shared/state-dir.mjs` (`autopilotStateRoot`, `shortHash`).
