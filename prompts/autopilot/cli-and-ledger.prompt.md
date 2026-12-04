# Autopilot CLI, workpad, and ledger

Own `src/autopilot/cli-and-ledger.mjs`. It provides single persistent redacted
GitHub workpad formatting, plain append-only redacted JSONL ledger storage with
zero private database, and orchestration of all seven Autopilot subcommands
(`eject`, `cluster`, `tick`, `status`, `start`, `stop`, `investigate`) with
fail-closed safety enforcement and zero English-judgment regexes.

## Domain decisions

- **Single persistent redacted workpad (`formatWorkpadComment`).** Always starts with
  `## PDD Autopilot Workpad`, renders structured fields (Issue, Stage, Mode, Status, Bundle,
  Blocked-By, Protected-Hold, PR — `prUrl`, then non-empty string `pr`, then `prNumber`, HEAD,
  Checks, Next, Updated, optional Question with prompt/options/recommended, and optional
  `### Refined Spec` from `specMarkdown`/`spec_markdown` redacted via `redactOutbound` before
  capping at 12,000 chars), passes all text through `redactOutbound` (fail-closed preserves
  header + `FAIL_CLOSED_REDACTED`), and demotes any subsequent (optionally indented)
  `## PDD Autopilot Workpad` line to `### PDD Autopilot Workpad` so strictly one workpad heading
  exists. Updates PATCH in place and record newly POSTed IDs locally so updates never duplicate.
- **Plain append-only redacted JSONL ledger (`appendLedgerEntry`, `readLedger`).** Validates
  non-empty control-free `repoKey` and optional `stateRoot`, hashes lowercased `repoKey` via
  `shortHash` under `<stateRoot|autopilotStateRoot()>/ledger/<hash>.jsonl`, enforces
  `assertSafePrivateDir` (`0700`), `isPathAtOrInside`, symlink/non-regular refusal, and
  `O_WRONLY | O_CREAT | O_APPEND | O_NOFOLLOW` (`0600`) writes strictly through `redactJsonLine`.
  `readLedger` returns `[]` on `ENOENT`, refuses symlinks/non-files, skips blank or torn JSON
  lines, and returns the last `limit` plain objects. Never uses SQLite or a private database.
- **Unified GitHub and Git boundary.** Registers env secrets via `registerEnvSecrets(env)` before
  work. Normalizes camelCase and kebab-case flags (`--dry-run`/`dryRun`, `--issue`, `--provider`/
  `--agent`, `--mode`, `--apply`, `--limit`, `--force`, `--once`, `--json`). Uses `deps.ghApi` or
  shared `createGhApi` (`purpose: 'autopilot'`, `timeout: 45_000`) / `unwrapEnvelope` from `claims-and-trust.mjs`,
  bridging `ghGraphql` over `ghApi('POST', 'graphql', ...)` when `deps.ghGraphql` is omitted.
- **Fail-closed subcommand safety and resource custody.** Never executes self-mutating commands
  (`npm install -g`, `git pull --ff-only`). Loads `WORKFLOW.md` and playbooks strictly from
  trusted `origin/<base>` with bundled fallback. Enforces mode precedence: non-dry-run
  `--mode observe` calls `clearBreakerState` (clearing sticky `auto`), while `--mode observe
  --dry-run` enforces `observe` without mutating disk; an active breaker forces `observe`;
  `status --json` reports top-level `mode` (`effectiveMode`), `configuredMode`, `effectiveMode`, `breaker`, `runner`,
  `capacity` (live machine headroom & throttle reasons via `parallel-scheduler.mjs`), and `recentLedger`; `start` persists
  resolved resource limits (`--profile`, `--concurrency`, `--min-free-ram-gb`, `--min-free-disk-gb`, `--max-cpu-load`);
  `--mode auto` fails closed (exit `2`) when trusted `WORKFLOW.md` is not `auto`. Strips untrusted fork comments via
  `filterTrustedComments` before prompt assembly on primary issues and bundled children. Default claim `machine` is
  `m-${shortHash(hostname()).slice(0, 12)}` (never leaks raw hostnames on public GitHub comments; `deps.machine` remains
  injectable). `cluster` skips comment fetches when own `comments === 0`, passes `repo_files` (<=2,000),
  `repo_files_truncated`, `recent_commits` (<=30 redacted non-merge subjects on `origin/<base>` else `HEAD`), and
  `protected_paths`, validates exact 5-bucket JSON (positive `issue`, distinct `duplicate_of`, non-empty `children`,
  disjoint 6-slot placement), runs `detectDependencyCycles` fail-closed across `dependencies` + `bundles` (`[child, parent]`),
  under `--apply` pre-queries `fetchBlockedBy` for open batch issues and checks cycles across `[...acc, ...planned, ...bundleEdges]`
  before `linkBlockedBy`, and logs `independent`, `bundles`, and `dependencies`. `tick` rejects closed issues/PRs on
  `--issue N` with zero mutations/SOLVE calls, honors machine-constraint flags (throttling non-dry-run ticks when live
  RAM/disk/CPU/pressure headroom is insufficient), passes `open_issues_summary` (<=50), `base_branch`, `repo_files` (<=2,000),
  `repo_files_truncated`, and `recent_commits` to triage, and when `--issue` is omitted delegates zero-cost pre-filtering
  and ordering (`selectTickCandidates`) to `parallel-scheduler.mjs`: skips `pdd:working`, `exclude_labels`, missing
  `cfg.label` when `require_label` is true, open-PR-linked issues (closing keywords, Autopilot title/branch `issue-N`, or
  best-effort GraphQL `closingIssuesReferences`), ledger quiet `out-of-scope` skips unless `updated_at` changed or `cfg.label`
  was newly added, bundled children, GraphQL-blocked issues, and handled workpad statuses (`needs-person`, `duplicate`,
  `already-fixed`, `cross-repo`, `held-observe`, `held-protected`, `held-breaker`, `review-before-exec-hold`, `blocked`,
  `enqueue-mq`, `merge-squash`, `merge-commit`, `repair-exhausted`, `failed`, `land-failed`), re-enabling `needs-person` on
  a newer trusted non-claim/non-workpad comment. Orders candidates by `cfg.label` first then latest `cluster` `independent`
  and `bundles` parents, and scans a bounded triage batch (`max_triage_per_tick`, default `10`): runs read-only
  `ISSUE-CLASSIFIER` (7 classes including `out-of-scope`, 3 modes) before claiming so `out-of-scope` records a quiet ledger
  skip (`issueUpdatedAt`, `hadLabel`, `reason`) with zero GitHub comments or labels; claims remaining candidates for
  `ISSUE-BEEFER` (`ready`/`needs-person`), workpad updates (with concise `classification.summary`), and `SOLVE`, releasing
  each non-ready claim and continuing until ready work is found or the batch exhausts (`triaged-batch` when no PR needs
  `LAND`). When untargeted non-dry-run `maxParallel > 1` with multiple eligible issues, `executeParallelTick` schedules
  disjoint ready issues concurrently via `runParallelPool` with live RAM/disk/CPU/quota guards, file/area conflict
  avoidance, per-issue worktrees, and active-worker registry cleanup while processing all non-ready candidates cleanly.
  On `repair-exhausted`, workpad `Checks` includes a concise redacted `priorFindings` summary. Posts `specMarkdown` to the
  single workpad and returns `beef` JSON, enforces nested `try/finally` custody for local lock, claim lease, active-worker
  registration, and worktree, aborts (`claim-lost`) on failed heartbeat, filters hydrated `bundledChildren`, normalizes
  `"#N"` in `SOLVE` `closed_issues`, passes `base_branch`, `protected_paths`, `untrusted_script_globs` (`UNTRUSTED_SCRIPT_GLOBS`),
  and `recent_commits` to `SOLVE` (`base_branch`, `protected_paths`, `recent_commits` to `BREAK-IT`; `recent_commits` to
  `REVIEW`), guards 0-commit `SOLVE`, honors `--dry-run`, parks Bucket-2 `outage` without burning `max_repair_rounds`, reads
  changed files via `-z` diff (with `\r?\n` fallback), shares exact-SHA `verifyAndReview(sha)` across `SOLVE` and post-`LAND`
  SHA changes (on `reviewBeforeExecRequired`, pushes `wt.branchName` to `origin` best-effort and includes it in the workpad;
  feeds `BREAK-IT` diagnostics; passes 120 KB diff + `base_branch` + `protected_paths` to `REVIEW`, enforcing `must_fix === []`
  and `<= 7` findings). Reviewer selection never collapses `availableProviders` to `[builderName]` merely because `--provider`
  chose the builder: uses explicit `deps.availableProviders`, else all configured providers when `deps.runStage`/`deps.spawnFn`
  is injected, else probes regular executables on `PATH` (via `unwrapEnvArgv`) so cross-family review runs whenever another
  family is installed and falls back to single-provider `observe` otherwise. `openOrUpdatePr` builds mode-appropriate titles
  (`Fix`/`Feat`/`Docs`/`Chore #N: ...`), trimmed before and after the 120-char slice, and redacted PR bodies (`+A/-D` across
  `F` file(s), checks disclosing `--focused`, `BREAK-IT` count, `REVIEW` verdict/family, choices, `Not proved:`, `Closes #N`)
  and logs `mergeSha`. When `--issue` is omitted and no ready issue is solved, `tick` inspects open non-draft same-repo PRs
  targeting `cfg.base` without `pdd:working` (prioritizing `cfg.label`), hydrates `GET /pulls/{pr}` when mergeability is
  absent, queries GraphQL `reviewThreads(first: 100)` + `comments(first: 100)` (fail-closed on truncation) and `check-runs`,
  strips untrusted comments across all surfaces (skipping handled/clean PRs), honors `--dry-run`, claims remotely (releasing
  in `finally`) before running `LAND.md` in an isolated `origin/<headRef>` worktree, and updates workpad/ledger.
  `investigate` maps watched merges via `mergeSha ?? headSha`, runs `checkPostMergeHealth`, and optional `INVESTIGATE.md`.
  Stage failures surface concise causes (`timedOut`/`stalled`/`exit`/error/schema/stderr) and `command_failed` keeps redacted `stderr`.

| Subcommand / API | Safety / custody invariant | Primary outcome |
|---|---|---|
| `formatWorkpadComment` | Header invariant + unconditional `redactOutbound` | Single persistent workpad body (PATCH in place) |
| `appendLedgerEntry` / `readLedger` | `shortHash`, `0700`/`0600`, `O_NOFOLLOW`, `redactJsonLine` | Plain append-only JSONL; torn-line safe |
| `eject` / `status` / `start` / `stop` | Trusted `WORKFLOW.md`, atomic runner JSON, zero self-update | Bounded local setup/control + ledger audit |
| `cluster` | Read-only planner, cycle fail-closed, `--apply` gate | Validated 5-bucket plan + optional `addBlockedBy` |
| `tick` | Nested lock/claim/worktree `finally`, `--dry-run` read-only | Full classify -> beef -> solve -> verify -> break -> review -> merge-gate |
| `investigate` | Zero-LLM `checkPostMergeHealth` + read-only `INVESTIGATE.md` | Breaker trip on regression + redacted forensic brief |

## Public contract

- `formatWorkpadComment(state = {}, extraSecrets = [], options = {}) -> string`
- `appendLedgerEntry({ stateRoot?, repoKey, entry, now = Date.now, fs?, env?, extraSecrets? } = {}) -> { ledgerPath: string, line: string, entry: object }`
- `readLedger({ stateRoot?, repoKey, limit = 50, fs?, env? } = {}) -> Array<object>`
- `runAutopilotCommand({ subcommand, args = [], flags = {}, cwd = process.cwd(), env = process.env, deps = {} } = {}) -> Promise<{ exitCode: number, stdout: string, stderr: string, json: object|null }>`

## Dependencies

- Node built-ins: `node:child_process`, `node:crypto`, `node:fs`, `node:os`, `node:path`.
- Layer-0 shared primitives: `src/shared/atomic-fs.mjs`, `src/shared/state-dir.mjs`.
- [Autopilot workflow loader](./workflow-loader.prompt.md)
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md)
- [Autopilot claims, trust, and native backlog ordering](./claims-and-trust.prompt.md)
- [Autopilot pluggable providers](./providers.prompt.md)
- [Autopilot workspace runner](./workspace-runner.prompt.md)
- [Autopilot external verification gate](./verify-gate.prompt.md)
- [Autopilot merge and protected-path gate](./merge-and-protected-gate.prompt.md)
- [Autopilot post-merge circuit breaker](./post-merge-breaker.prompt.md)
- [Autopilot parallel scheduler and machine resource guard](./parallel-scheduler.prompt.md)
- [Native machine configuration](./rust-machine-config.prompt.md) supplies setup, config (including scripted worker edits), doctor and bundled-workflow role defaults. Preserve legacy commands and trusted custom providers. Native tick and start with `--once` accept `--no-pr` to execute local stages without branch publication or other GitHub writes. Refuse `--no-pr` on start without `--once` before saving runner state.

Native tick text reports the selected reviewer and why it was chosen when review is reached. Parallel tick summaries include the review selections reported by their completed workers.

Native `autopilot stop ISSUE [--json]` requests cancellation of that active issue job. The existing stop form controls the repository runner. Native status lists issues and last activity in text and JSON.
