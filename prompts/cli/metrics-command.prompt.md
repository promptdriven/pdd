# Universal Autopilot metrics CLI

Provides `pdd metrics` to measure Autopilot PR quality, merge conversion, post-merge reverts, and local ledger outcomes for any GitHub repository and timezone window. Degrades gracefully offline or on partial-source failures without emitting targets or hardcoded repository/host names.

## Dependencies

- [Autopilot metrics model](metrics-model.prompt.md): window resolution, PR classification, revert matching, aggregation, and formatting.
- [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md): `readLedger`.
- [Autopilot claims and trust](../autopilot/claims-and-trust.prompt.md): `resolvePinnedRepo`, `createGhApi`, `unwrapEnvelope`.
- [Autopilot workflow loader](../autopilot/workflow-loader.prompt.md): `loadWorkflow`.
- `src/shared/github-repo.mjs` (`validateRepoName`) and `src/shared/state-dir.mjs` (`autopilotStateRoot`, `shortHash`).

## Domain decisions

### Repository discovery and precedence

- Never emit targets or hardcode repository or host names.
- Accept repeatable or comma-separated `--repo OWNER/REPO` values validated via `validateRepoName`, deduplicated case-insensitively in first-seen order.
- When `--repo` is omitted, resolve the checkout repo from `git remote origin` via `resolvePinnedRepo`; if neither resolves, exit `2` asking for `--repo OWNER/REPO` or a GitHub checkout.
- Load optional `WORKFLOW.md` defaults (`metrics.timezone`, `metrics.day_start`, `metrics.window`, `label`) via `loadWorkflow` inside a git checkout, failing open outside a repo or when absent.

| Setting | Precedence |
|---|---|
| Timezone | `--tz` > `WORKFLOW.md` `metrics.timezone` > `deps.systemTimezone` / `Intl.DateTimeFormat().resolvedOptions().timeZone` > `'UTC'` |
| Day start | `--day-start` > `WORKFLOW.md` `metrics.day_start` > `'00:00'` |
| Window | `--since`/`--until` > `--window` > `WORKFLOW.md` `metrics.window` > `'7d'` |

### Dual-source collection and fallback

```mermaid
flowchart TD
  Start["Resolve repos and config"] --> Val["Validate flags and window"]
  Val -->|Invalid| Err2["Exit with usage error"]
  Val -->|Valid| Led["Read local ledger read-only"]
  Led --> Off{"Offline mode?"}
  Off -->|Yes| Synth["Synthesize PRs from ledger"]
  Off -->|No| GH["Query GitHub API"]
  GH -->|Success| Out["Calculate and format report"]
  GH -->|Fail with ledger| Deg["Degrade GitHub and warn"]
  GH -->|Fail without ledger| Err1["Exit with source error"]
  Deg --> Out
  Synth --> Out
```

- **Local ledger:** Check `<stateRoot>/ledger/<shortHash(repo.toLowerCase())>.jsonl` (`deps.stateRoot` or `autopilotStateRoot`). When present, read via `readLedger({ stateRoot, repoKey, limit: 5000, fs, env })` and mark `ledgerAvailable: true`. Never write to the ledger.
- **GitHub API (skipped when `--offline` is true):** Use `deps.ghApi` or `createGhApi({ purpose: 'other', env, stateRoot })` with `unwrapEnvelope`. Per repo:
  - Paginate `GET repos/<owner>/<repo>/pulls?state=all&sort=updated&direction=desc&per_page=100&page=P` up to `10` pages, stopping early once a page has a PR with `updated_at` before `sinceMs` and no later PRs follow.
  - Fetch open issue count via GraphQL `repository.issues(states: OPEN).totalCount` (non-fatal; falls back to `null`).
  - When at least one merged Autopilot PR exists in the window, fetch `GET repos/<owner>/<repo>/commits?since=<sinceIso>&per_page=100` for revert detection (non-fatal if unavailable).
- **Offline:** Synthesize PR records from ledger `prNumber` ticks when GitHub is skipped.
- **Degraded fallback:** If GitHub fails for a repo with a ledger, set `sources.github` to `'unavailable'` and record a concise error in `sources.warnings`. If GitHub fails and no ledger exists for any requested repo, return exit `1` mentioning `gh auth login` or `--offline`.

### Output modes and exit codes

| Exit | Condition | `stdout` | `stderr` |
|---|---|---|---|
| `0` | Success | Terminal text (default), Markdown (`--markdown`), or indented `pdd.metrics.v1` JSON (`--json`) | Empty |
| `2` | Invalid or mutually exclusive flags (`--json` + `--markdown`, `--window` + `--since`/`--until`), invalid `--repo`/`--tz`/`--day-start`/`--window`/`--since`/`--until`, or no repo | Empty | Usage error |
| `1` | All data sources failed unexpectedly | Empty | Source error |

## Operations

Module: `src/cli/metrics-command.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `runMetricsCommand` | `options` (`--repo`, `--tz`, `--day-start`, `--window`, `--since`, `--until`, `--json`, `--markdown`, `--offline`), `cwd`, `env`, optional `deps` (`now`, `fs`, `stateRoot`, `gitExec`, `ghApi`, `baseRef`, `systemTimezone`) | `Promise<{ exitCode: number, stdout: string, stderr: string, report?: object }>` | `validateRepoName`, `resolvePinnedRepo`, `loadWorkflow`, `autopilotStateRoot`, `shortHash`, `readLedger`, `createGhApi`, `unwrapEnvelope`, `resolveTimeWindow`, `calculateMetricsReport`, `formatMetricsText`, `formatMetricsMarkdown` | Exit `1`, Exit `2` |
