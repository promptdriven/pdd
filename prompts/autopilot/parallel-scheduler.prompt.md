# Autopilot parallel scheduler and machine resource guard

Own `src/autopilot/parallel-scheduler.mjs`. It resolves user-adjustable machine
constraints (`laptop`, `vm`, or `custom` profiles), evaluates live RAM, disk,
CPU load, pressure, and quota-backoff headroom via `src/machine-resources.mjs`,
auto-prunes stale finished Autopilot worktrees on low disk safely, tracks live
local workers atomically and redacted without a database, pre-filters and orders
untargeted tick candidates, prevents file/area overlap across parallel workers,
and executes bounded concurrent issue pools cleanly.

## Domain decisions

- **User-adjustable profiles and precedence (`RESOURCE_PROFILES`, `resolveResourceLimits`, `extractExplicitCliResources`, `resolveLimitsForRepo`).**
  Provides frozen presets: `laptop` (`maxParallel: 2`, `minFreeRamGb: 4`,
  `minFreeDiskGb: 5`, `maxCpuLoadRatio: 0.75`, `minCpuLoadFloor: 2`,
  `quotaBackoffMs: 60_000`) and `vm` (`maxParallel: 6`, `minFreeRamGb: 4`,
  `minFreeDiskGb: 15`, `maxCpuLoadRatio: 0.9`, `minCpuLoadFloor: 4`,
  `quotaBackoffMs: 60_000`). Merges settings with strict precedence:
  CLI flags (`--profile`/`profile`, `--concurrency`/`maxParallel`,
  `--min-free-ram-gb`/`minFreeRamGb`, `--min-free-disk-gb`/`minFreeDiskGb`,
  `--max-cpu-load`/`maxCpuLoad`) > `pdd.json` `autopilot.resources` >
  `WORKFLOW.md` `resources` > persisted explicit runner overrides (ignored when
  a higher-precedence layer selects a profile) > explicit profile preset >
  `WORKFLOW.md` `max_concurrent` (when no profile was explicitly selected) >
  `laptop` defaults. Rejects unknown `pdd.json` keys and enforces strict bounds
  fail-closed (`profile` in `laptop`/`vm`/`custom` — rejecting `null`;
  `maxParallel` int `1..16`; `minFreeRamGb` finite `0.25..512`;
  `minFreeDiskGb` finite `0.5..4096`; `maxCpuLoad` `null` or `0.1..256`,
  default `max(minCpuLoadFloor, round1(cpuCount * maxCpuLoadRatio))`;
  `quotaBackoffMs` int `0..3_600_000`).
- **Base-trusted `pdd.json` resource loading (`loadPddAutopilotResources`).**
  Reads `autopilot.resources` strictly from `origin/<base>:pdd.json` (never from
  the dirty working tree), refusing symlinks/non-blobs via `git ls-tree` +
  `git cat-file blob` on live git repos. Returns `undefined` when absent.
- **Live machine headroom guard & safe stale worktree pruning (`evaluateMachineHeadroom`, `pruneStaleWorktrees`, `makeHeadroomEvaluator`, `computeStatusCapacity`).**
  Measures live host/cgroup RAM, disk at `worktreeRoot`/`cwd`, 1m CPU load, and
  OS pressure via `readMachineResources`. Uses `min(memory.available, cgroup.memoryFree)`
  when Linux cgroup v2 memory is tighter; caps concurrency to `1` when RAM is
  unreadable; caps to `activeWorkers` (preventing new spawns) when free RAM is
  below `minFreeRamGb`, CPU load exceeds `maxCpuLoad` (compared unrounded so
  exact boundary never false-throttles), or OS pressure level is `>= 2`. On low
  disk (`freeDiskGb < minFreeDiskGb`), when `allowPrune !== false` and `worktreeRoot`
  is present, `pruneStaleWorktrees` removes only non-symlink directories strictly
  inside `worktreeRoot` not in `activePaths` (via `git worktree remove --force`
  + `git worktree prune`), then re-measures disk once before throttling.
  `computeStatusCapacity` passes `allowPrune: false` so read-only `status`
  never mutates disk. Active quota backoff (`now < quotaBackoffUntilMs`) caps
  concurrency to `1` and reports remaining seconds. Always produces a concise
  user-visible `summary` (e.g. `workers=2/4 (capped by free RAM: 3.8 GB < 4.0 GB min)`).
- **Local active-worker registry (`readActiveWorkers`, `registerActiveWorker`, `unregisterActiveWorker`).**
  Zero-DB JSON file under `<stateRoot>/workers/<shortHash(repoKey)>.json`.
  Validates non-empty control-free `repoKey` and optional `stateRoot`, positive
  safe-integer `issue` and `pid`, and dense own-index `touchedFiles`. Enforces
  `assertSafePrivateDir` (`0700`), `isPathAtOrInside`, symlink/non-file refusal,
  `O_RDONLY | O_NOFOLLOW` + `fstatSync().isFile()` reads (refusing FIFOs), and
  `redactJsonLine` + `writeAtomicPrivate` (`0600`), pruning dead PIDs (`ESRCH`).
- **Candidate pre-filtering and ordering (`extractOpenPrIssues`, `selectTickCandidates`).**
  Extracts open-PR linked issue numbers from REST open PR titles/bodies (closing
  keywords, Autopilot `Fix|Feat|Docs|Chore #N`, `issue-N` branch) and GraphQL
  `closingIssuesReferences` (same-repo check). `selectTickCandidates` builds
  `plannerRank` from latest ledger `cluster` `independent` + `bundles` parents
  and `quietSkips` from `tick` `out-of-scope` ledger rows, filters out
  `pdd:working`, open-PR-linked issues, `exclude_labels`, missing `cfg.label`
  when `require_label` is true, and unchanged `out-of-scope` skips (re-triggering
  when `updated_at` changes or `cfg.label` was newly added), and orders by
  `cfg.label` first then `plannerRank`.
- **File and area conflict avoidance (`hasFileConflict`, `extractTouchedFiles`).**
  Ignores non-string entries, trims before stripping repeated `./` and `/`
  prefixes, normalizes `\` to `/`, lowercases, iterates dense own indices, and
  compares both exact paths and owning module/prompt stems (`prompts/<stem>.prompt.md`
  and `src/<stem>.*`). Treats empty/unknown `touchedFiles` conservatively as
  conflicting whenever any other worker is active.
- **Bounded concurrent issue pool (`runParallelPool`, `executeParallelTick`, `executeTickBatch`).**
  Keys active workers with unique `Symbol('job')` tokens (preventing duplicate
  key overwrite), supports `initialQuotaBackoffUntilMs` / `initialQuotaBackoffs`,
  re-evaluates `evaluateMachineHeadroom` before every spawn, skips/defers items
  that overlap files or stems with active workers (and already-completed
  same-tick workers when `deferConflicts` is `true`), arms `quotaBackoffUntilMs`
  on any worker returning `{ outage: true }` or `{ status: 'parked' }`, and
  returns `{ results, deferred, throttled, quotaBackoffs, finalHeadroom }`.
  `executeParallelTick` handles empty `eligible` safely, propagates preflight
  classifier outages into `runParallelPool` quota backoff, and processes ALL
  non-ready `otherItems` through `processCandidate` even when `readyItems` is
  empty (delegating via `{ delegate }` only for a single non-ready stop, else
  returning `{ exitCode, message, json, noReady: true }` with `status: 'triaged-batch'`
  and all `results`/`triaged` entries so zero non-ready candidates are dropped), and delegates directly to `processCandidate(readyItems[0])` when exactly one ready item exists with no preflight outage. `executeTickBatch` dispatches untargeted parallel ticks (`maxParallel > 1` with `>= 2` eligible items) via `executeParallelTick` and sequential/targeted/dry-run ticks via the bounded `maxTriage` loop, falling through to `shepherdOpenPr`, `triaged-batch`, or `idle` cleanly.

## Public contract

- `RESOURCE_PROFILES` — deeply frozen `{ laptop, vm }` preset map.
- `defaultWorktreeRoot(cwd, env?, fs?) -> string`
- `loadPddAutopilotResources({ cwd, baseRef?, gitExec?, env? }) -> object|undefined`
- `extractExplicitCliResources(flags) -> object`
- `resolveResourceLimits({ profile?, configResources?, pddJsonResources?, runnerResources?, cliFlags?, workflowMaxConcurrent?, cpuCount? }) -> frozen limits`
- `resolveLimitsForRepo({ cwd, baseRef?, cfg?, flags?, runner?, ignoreRunner?, deps? }) -> frozen limits`
- `pruneStaleWorktrees({ repoRoot, worktreeRoot, activePaths?, gitExec?, env?, fs? }) -> { pruned: string[], errors: string[] }`
- `evaluateMachineHeadroom({ cwd, worktreeRoot?, allowPrune = true, limits, activeWorkers?, activePaths?, quotaBackoffUntilMs?, now?, readResources?, pruneStale?, gitExec?, env?, fs? }) -> Promise<{ canSpawn: boolean, effectiveLimit: number, allowedNew: number, reasons: string[], live: object, prunedWorktrees: string[], summary: string }>`
- `makeHeadroomEvaluator({ cwd, stateRoot?, repoKey?, limits, env?, deps? }) -> (state?) => Promise<headroom>`
- `computeStatusCapacity({ cwd, stateRoot, repoKey, baseRef?, cfg?, runner?, env?, deps? }) -> Promise<{ limits: object, activeWorkers: Array<object>, canSpawn: boolean, effectiveLimit: number, allowedNew: number, reasons: string[], live: object, prunedWorktrees: string[], summary: string }>`
- `readActiveWorkers({ stateRoot, repoKey, env?, fs?, isPidAlive? }) -> Array<object>`
- `registerActiveWorker({ stateRoot, repoKey, worker, env?, fs?, isPidAlive? }) -> Array<object>`
- `unregisterActiveWorker({ stateRoot, repoKey, issue, pid?, env?, fs?, isPidAlive? }) -> Array<object>`
- `extractOpenPrIssues(pulls, gql, repoFull) -> Set<number>`
- `selectTickCandidates({ openIssues, openPulls?, gqlPulls?, repoFullName, cfg, ledgerRows, hasLbl }) -> { candidates: Array<object>, latestCluster: object|undefined }`
- `extractTouchedFiles(classification, beef?) -> string[]`
- `hasFileConflict(candidateFiles, activeWorkers) -> { conflict: boolean, reason: string|null, matched: string[], conflictingIssue: number|null }`
- `runParallelPool({ items, limits, evaluateHeadroom, deferConflicts = true, initialQuotaBackoffUntilMs = 0, initialQuotaBackoffs = 0, onConflictSkip?, onThrottle?, workerFn, now? }) -> Promise<{ results: Array<object>, deferred: Array<object>, throttled: Array<object>, quotaBackoffs: number, finalHeadroom: object|null }>`
- `executeParallelTick({ eligible, classifyEntry, processCandidate, limits, evalHr, repoFullName, effectiveMode, log, now? }) -> Promise<{ delegate: object } | { exitCode: number, message: string, json: object, noReady?: boolean }>`
- `executeTickBatch({ candidates, reqIssue?, dryRun?, maxTriage?, limits, nextEligible, classifyEntry, processCandidate, shepherdOpenPr, evalHr, repoFullName, effectiveMode, log, makeReply, asJson, now?, triaged? }) -> Promise<object>`

## Dependencies

- Node built-ins: `node:child_process`, `node:fs`, `node:os`, `node:path`.
- Layer-0 shared primitives: `src/shared/atomic-fs.mjs`, `src/shared/state-dir.mjs`.
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md)
- [Machine resource observations](../cli/machine-resources.prompt.md)
