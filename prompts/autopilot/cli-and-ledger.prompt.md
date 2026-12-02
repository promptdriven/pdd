# Autopilot CLI, workpad, and ledger

Formats the single persistent redacted GitHub workpad, stores append-only redacted JSONL ledger entries with zero private database, and orchestrates all seven Autopilot subcommands (`eject`, `cluster`, `tick`, `status`, `start`, `stop`, `investigate`) under fail-closed safety rules and zero English-judgment regexes.

## Dependencies

- Node built-ins: `node:child_process`, `node:crypto`, `node:fs`, `node:os`, `node:path`; Layer-0: `src/shared/atomic-fs.mjs`, `src/shared/state-dir.mjs`.
- [Workflow loader](./workflow-loader.prompt.md), [Secret redaction](./secret-redaction.prompt.md), [Claims and trust](./claims-and-trust.prompt.md), [Providers](./providers.prompt.md).
- [Workspace runner](./workspace-runner.prompt.md), [Verify gate](./verify-gate.prompt.md), [Merge gate](./merge-and-protected-gate.prompt.md), [Post-merge breaker](./post-merge-breaker.prompt.md).

## Domain decisions

The rules below govern `formatWorkpadComment`, `appendLedgerEntry`, `readLedger`, and `runAutopilotCommand`. Never execute self-mutating commands (`npm install -g`, `git pull --ff-only`) or use SQLite/private databases.

### Workpad formatting and append-only JSONL ledger

- **`formatWorkpadComment`:** Start with `## PDD Autopilot Workpad`, render structured fields (`Issue`, `Stage`, `Mode`, `Status`, `Bundle`, `Blocked-By`, `Protected-Hold`, `PR` — `prUrl`, then non-empty string `pr`, then `prNumber` — `HEAD`, `Checks`, `Next`, `Updated`, optional `Question` prompt/options/recommended).
  - Include optional `### Refined Spec` from `specMarkdown`/`spec_markdown` redacted via `redactOutbound` before capping at `12,000` chars.
  - Pass all text through `redactOutbound` (fail-closed preserves header + `FAIL_CLOSED_REDACTED`), demote any later optionally indented `## PDD Autopilot Workpad` to `### PDD Autopilot Workpad`, PATCH updates in place, and save newly POSTed IDs locally.
- **`appendLedgerEntry` / `readLedger`:** Validate non-empty control-free `repoKey` and optional `stateRoot`; store at `<stateRoot or autopilotStateRoot()>/ledger/<shortHash(lowercased repoKey)>.jsonl` with `assertSafePrivateDir` (`0700`), `isPathAtOrInside`, symlink/non-file refusal, and `O_WRONLY | O_CREAT | O_APPEND | O_NOFOLLOW` (`0600`) writes via `redactJsonLine`.
  - `readLedger` returns empty list on `ENOENT`, refuses symlinks/non-files, skips blank or torn JSON lines, and returns the last `limit` plain objects.

### Boundary, flags, mode precedence, and trust

- Register env secrets via `registerEnvSecrets(env)` before work; normalize camelCase/kebab-case flags (`--dry-run`/`dryRun`, `--issue`, `--provider`/`--agent`, `--mode`, `--apply`, `--limit`, `--force`, `--once`, `--json`).
- Use `deps.ghApi` or shared `createGhApi` (`purpose: "autopilot"`, `timeout: 45_000`) and `unwrapEnvelope`, bridging `ghGraphql` over `ghApi` `POST graphql` when `deps.ghGraphql` is omitted.
- Load `WORKFLOW.md` and playbooks strictly from trusted `origin/<base>` with bundled fallback; strip untrusted fork comments via `filterTrustedComments` before prompt assembly on primary issues, bundled children, and PRs.
- Default claim `machine` to `m-<first 12 hex of shortHash(hostname())>` so raw hostnames never leak on public GitHub comments (`deps.machine` stays injectable).
- **Mode precedence:** Non-dry-run `--mode observe` calls `clearBreakerState` (clearing sticky `auto`), while `--mode observe --dry-run` enforces `observe` without disk writes; an active breaker forces `observe`.
  - `--mode auto` fails closed (exit `2`) unless trusted `WORKFLOW.md` sets `auto`; `status --json` reports `mode` (`effectiveMode`), `configuredMode`, `effectiveMode`, `breaker`, `runner`, and `recentLedger`.
- **Reviewer availability:** Never collapse `availableProviders` to `[builderName]` just because `--provider` chose the builder; use explicit `deps.availableProviders`, else all configured providers when `deps.runStage`/`deps.spawnFn` is injected.
  - Otherwise probe regular executables on `PATH` (via `unwrapEnvArgv`) so cross-family review runs whenever installed and falls back to single-provider `observe` only when no other family exists.

### Subcommand workflows (`runAutopilotCommand`)

| Subcommand | Core flow and fail-closed guards |
|---|---|
| `eject`, `status`, `start`, `stop` | Trusted `WORKFLOW.md`, atomic runner JSON state, zero self-update, bounded local control and ledger audit. |
| `cluster` | Skip comment fetches when own `comments` is `0`; pass `repo_files` (<= `2,000`), `repo_files_truncated`, `recent_commits` (<= `30` redacted non-merge subjects on `origin/<base>` else `HEAD`), `protected_paths`. Validate exact 5-bucket JSON (positive `issue`, distinct `duplicate_of`, non-empty `children`, disjoint 6-slot placement) and run `detectDependencyCycles` fail-closed across `dependencies` + `bundles` (`[child, parent]`). Under `--apply`, pre-query `fetchBlockedBy` for open batch issues, verify cycles across accumulated + planned + bundle edges before `linkBlockedBy`, and log bundles. |
| `tick` (issue) | Reject closed issues/PRs on `--issue N` with zero mutations/SOLVE calls; pass `open_issues_summary` (<= `50`), `base_branch`, `repo_files` (<= `2,000`), `repo_files_truncated`, `recent_commits` to triage. When `--issue` omitted, skip handled workpad statuses (`needs-person`, `duplicate`, `already-fixed`, `cross-repo`, `held-observe`, `held-protected`, `held-breaker`, `review-before-exec-hold`, `blocked`, `enqueue-mq`, `merge-squash`, `merge-commit`, `repair-exhausted`, `failed`, `land-failed`), re-enabling `needs-person` on a newer trusted non-claim/non-workpad comment. |
| `tick` (execute) | Validate `ISSUE-CLASSIFIER` (6 classes, 3 modes) and `ISSUE-BEEFER` (`ready`/`needs-person`), post `specMarkdown` to workpad, return `beef` JSON. Enforce nested `try/finally` custody for lock, claim lease, and worktree; abort (`claim-lost`) on failed heartbeat; skip bundled children and GraphQL-blocked issues; filter hydrated `bundledChildren` (drop closed/PR, `pdd:working`, externally blocked except solely by parent, or untargeted handled children). Normalize `"#N"` in `SOLVE` `closed_issues`, pass `base_branch`, `protected_paths`, `untrusted_script_globs`, `recent_commits` to `SOLVE` (and `base_branch`, `protected_paths`, `recent_commits` to `BREAK-IT`; `recent_commits` to `REVIEW`), guard 0-commit `SOLVE`, honor `--dry-run`, park Bucket-2 `outage` without burning `max_repair_rounds`, read changed files via `-z` diff (LF/CRLF fallback), share exact-SHA `verifyAndReview(sha)` across `SOLVE` and post-`LAND` SHA changes (on `reviewBeforeExecRequired`, push `wt.branchName` best-effort and record branch name in workpad before cleanup; feed `BREAK-IT` diagnostics; send 120 KB diff + `base_branch` + `protected_paths` to `REVIEW`, requiring empty `must_fix` and <= `7` findings). |
| `tick` (PR / `LAND`) | Build mode-appropriate PR title (`Fix`/`Feat`/`Docs`/`Chore #N: ...`) normalized and trimmed before and after the `120`-char cap, plus redacted body (`+A/-D` across `F` files, `--focused` disclosure, `BREAK-IT` count, `REVIEW` verdict/family, choices, `Not proved:`, `Closes #N`) and log `mergeSha`. When `--issue` omitted and no issue is eligible, inspect open non-draft same-repo PRs targeting `cfg.base` without `pdd:working` (prioritizing `cfg.label`), hydrate `GET /pulls/{pr}` if mergeability absent, query GraphQL `reviewThreads(first: 100)` + `comments(first: 100)` (fail-closed on truncation) and `check-runs`, strip untrusted comments, honor `--dry-run`, claim remotely (releasing in `finally`) before running `LAND.md` in an isolated `origin/<headRef>` worktree, and update workpad/ledger. |
| `investigate` | Map watched merges via `mergeSha` fallback `headSha`, run zero-LLM `checkPostMergeHealth`, trip breaker on regression, and run optional read-only `INVESTIGATE.md`. |

- Stage failures surface concise causes (`timedOut`/`stalled`/`exit`/error/schema/stderr) and `command_failed` preserves redacted `stderr`.

## Operations

Export `formatWorkpadComment`, `appendLedgerEntry`, `readLedger`, and `runAutopilotCommand` from `src/autopilot/cli-and-ledger.mjs`.

| Operation | Input | Output | Calls |
|---|---|---|---|
| `formatWorkpadComment` | `state` (default `{}`), `extraSecrets` (default `[]`), `options` (default `{}`) | Redacted workpad markdown text | `redactOutbound` |
| `appendLedgerEntry` | `{stateRoot?, repoKey, entry, now?, fs?, env?, extraSecrets?}` (`now` default `Date.now`) | `{ledgerPath, line, entry}` | `redactJsonLine`, `autopilotStateRoot`, `shortHash` |
| `readLedger` | `{stateRoot?, repoKey, limit?, fs?, env?}` (`limit` default `50`) | List of plain ledger entries | `autopilotStateRoot`, `shortHash` |
| `runAutopilotCommand` | `{subcommand, args?, flags?, cwd?, env?, deps?}` | Promise of `{exitCode, stdout, stderr, json}` | `loadWorkflow`, `loadPlaybook`, `ejectPlaybook`, `registerEnvSecrets`, `redactOutbound`, `createGhApi`, `unwrapEnvelope`, `resolvePinnedRepo`, `filterTrustedComments`, `claimIssue`, `heartbeatClaim`, `releaseClaim`, `acquireLocalTickLock`, `releaseLocalTickLock`, `fetchBlockedBy`, `detectDependencyCycles`, `linkBlockedBy`, `resolveBundleClaim`, `selectReviewerProvider`, `createIssueWorktree`, `removeIssueWorktree`, `runStageInWorktree`, `runVerifyGate`, `executeMergeGate`, `checkPostMergeHealth`, `tripCircuitBreaker`, `readBreakerState`, `clearBreakerState` |
