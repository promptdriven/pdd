# Universal Autopilot metrics CLI

Own `src/cli/metrics-command.mjs`. Provide `pdd metrics` to measure issue pool, taken rate, PR creation, merge conversion, in-review backlog, post-merge regressions, and local ledger run outcomes for any GitHub repository with user-configurable timezone, day boundary, daily/weekly grouping, range, and scope. Never emit targets or hardcode repository/host names.

## Domain decisions

- **User machine config (`~/.config/pdd/machine.json`).** Read optional `metrics` defaults from `PDD_MACHINE_CONFIG` > `join(XDG_CONFIG_HOME, 'pdd', 'machine.json')` > `join(HOME, '.config', 'pdd', 'machine.json')`. Ignore absent files and reject symlinks cleanly without failing. When the file exists and contains a `metrics` object, validate supported keys (`timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope`, `repos`) and reject invalid values with `MetricsInputError` (`exitCode: 2`), while ignoring unrelated top-level keys in `machine.json`.
- **Repository discovery.** Accept repeatable or comma-separated `--repo OWNER/REPO` values validated via `validateRepoName` (deduplicated case-insensitively, preserving first-seen order). When `--repo` is omitted, resolve the current checkout's GitHub repository from `git remote origin` via `resolvePinnedRepo`; if outside a GitHub checkout, fall back to validated `metrics.repos` from `machine.json`. If neither is available, exit `2` with a clear usage error asking for `--repo OWNER/REPO` or a GitHub checkout.
- **Configuration precedence.** Load optional `WORKFLOW.md` defaults (`metrics.timezone`, `metrics.day_start`, `metrics.window`, `metrics.days`, `metrics.weeks`, `metrics.by`, `metrics.scope`, and `label`) via `loadWorkflow` when inside a git checkout (failing open to defaults outside a repo or if `WORKFLOW.md` is absent). Precedence:
  1. Timezone: `--tz` > `WORKFLOW.md` `metrics.timezone` > `machine.json` `metrics.timezone` > `Intl.DateTimeFormat().resolvedOptions().timeZone` > `'UTC'`.
  2. Day start: `--day-start` > `WORKFLOW.md` `metrics.day_start` > `machine.json` `metrics.day_start` > `'00:00'`.
  3. Group by: `--by` > (inferred `'week'` when CLI `--weeks` or `--window <N>w` is passed, or `'day'` when CLI `--days` / `--window <N>d|today|yesterday|<N>h` is passed) > `WORKFLOW.md` `metrics.by` > `machine.json` `metrics.by` > default.
  4. Range: explicit CLI (`--since`/`--until`, `--window`, `--days`, `--weeks`) > `WORKFLOW.md` (`window`/`days`/`weeks`) > `machine.json` (`window`/`days`/`weeks`) > default (`4w` when `by === 'week'`, else `7d`). Reject conflicting selectors within the same layer (`exitCode: 2`).
  5. Scope: `--scope` > `WORKFLOW.md` `metrics.scope` > `machine.json` `metrics.scope` > `'autopilot'`.
- **Dual-source graceful collection (GitHub + local ledger).**
  - **Local ledger:** Check whether `<stateRoot>/ledger/<shortHash(repo.toLowerCase())>.jsonl` exists as a non-symlink regular file; when present, read entries via `readLedger({ stateRoot, repoKey, limit: 5000, fs, env })` and mark `ledgerAvailable: true`. Never write to the ledger.
  - **GitHub API (skipped when `--offline` is true):** Use injected `deps.ghApi` or `createGhApi({ purpose: 'other', env, stateRoot })`. For each repository:
    - Query GraphQL for paginated `pullRequests` (`UPDATED_AT DESC`, up to 15 pages, stopping early once `updatedAt < sinceMs`), including `closingIssuesReferences` with `REOPENED_EVENT` timeline items for reopened-issue regression detection.
    - Query GraphQL for paginated `openIssues` (`states: OPEN`, up to 20 pages) and `closedIssues` (`states: CLOSED, filterBy: { since: $sinceIso }`, up to 20 pages) to compute exact historical `Pool` per window and current `openIssues` total. Record a concise warning if pagination hits the page cap while `hasNextPage` remains true.
    - Fall back to REST `GET repos/<owner>/<repo>/pulls?state=all&sort=updated&direction=desc&per_page=100&page=P` when GraphQL is unavailable (leaving `issues: null` so `Pool` renders `-`).
    - When at least one merged matched PR exists, paginate `GET repos/<owner>/<repo>/commits?since=<sinceIso>&per_page=100&page=P` (up to 5 pages) for revert detection (non-fatal if unavailable).
  - **Offline / degraded resilience:** When `--offline` is set, compute from local ledger entries (synthesizing PR records from ledger `prNumber` ticks when GitHub is skipped, with `issues: null`). When GitHub fails on a repo that has a local ledger, degrade gracefully with `sources.github = 'unavailable'` and record the concise error in `sources.warnings`. When GitHub fails and no local ledger exists for any requested repo, return exit `1` with an actionable stderr message (mentioning `gh auth login` or `--offline`).
- **Output modes & exit codes.**
  - Exit `0`: prints tidy terminal table (default), Markdown (`--markdown`), or indented JSON (`--json`, schema `pdd.metrics.v1`) to `stdout`, with empty `stderr`. Pass `{ details: options['--details'] === true }` to text/Markdown formatters.
  - Exit `2`: invalid options, mutually exclusive flags (`--json` + `--markdown`, conflicting range flags), invalid `--repo`/`--tz`/`--day-start`/`--days`/`--weeks`/`--by`/`--window`/`--since`/`--until`/`--scope`, invalid `machine.json` `metrics`, or no repository found.
  - Exit `1`: all data sources failed unexpectedly.

## Public contract

- `resolveMachineMetricsConfigPath({ env, home }) -> string`
- `loadMachineMetricsConfig({ env, fs, home, path }) -> { metrics: object, path: string, exists: boolean }`
- `runMetricsCommand({ options, cwd, env, deps }) -> Promise<{ exitCode: number, stdout: string, stderr: string, report?: object }>`
  - `options`: parsed CLI flags (`--repo`, `--tz`, `--day-start`, `--days`, `--weeks`, `--by`, `--window`, `--since`, `--until`, `--scope`, `--details`, `--json`, `--markdown`, `--offline`).
  - `deps`: optional DI overrides (`now`, `fs`, `stateRoot`, `machineConfigPath`, `gitExec`, `ghApi`, `baseRef`, `systemTimezone`).

## Dependencies

- [Autopilot metrics model](metrics-model.prompt.md): pure window resolution, issue Pool math, Autopilot/all PR classification, revert + reopened-issue matching, aggregation, and text/Markdown formatting.
- [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md): `readLedger`.
- [Autopilot claims and trust](../autopilot/claims-and-trust.prompt.md): `resolvePinnedRepo`, `createGhApi`, `unwrapEnvelope`.
- [Autopilot workflow loader](../autopilot/workflow-loader.prompt.md): `loadWorkflow`.
- `src/shared/github-repo.mjs` (`validateRepoName`) and `src/shared/state-dir.mjs` (`autopilotStateRoot`, `shortHash`).
