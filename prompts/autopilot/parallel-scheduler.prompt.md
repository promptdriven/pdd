# Autopilot parallel scheduler and machine resource guard

Own `src/autopilot/parallel-scheduler.mjs`. It resolves user-adjustable machine
constraints (`laptop`, `vm`, or `custom` profiles), evaluates live RAM, disk,
CPU load, pressure, and quota-backoff headroom via `src/machine-resources.mjs`,
auto-prunes stale finished Autopilot worktrees on low disk safely, tracks live
local workers atomically and redacted without a database, prevents file/area
overlap across parallel workers, and executes bounded concurrent issue pools cleanly.

## Domain decisions

- **User-adjustable profiles and precedence (`RESOURCE_PROFILES`, `resolveResourceLimits`, `extractExplicitCliResources`, `resolveLimitsForRepo`).**
  Provides frozen presets: `laptop` (`maxParallel: 2`, `minFreeRamGb: 4`,
  `minFreeDiskGb: 10`, `maxCpuLoadRatio: 0.75`, `minCpuLoadFloor: 2`,
  `quotaBackoffMs: 60_000`) and `vm` (`maxParallel: 4`, `minFreeRamGb: 4`,
  `minFreeDiskGb: 15`, `maxCpuLoadRatio: 0.9`, `minCpuLoadFloor: 4`,
  `quotaBackoffMs: 60_000`). Merges settings with strict precedence:
  CLI flags (`--profile`/`profile`, `--concurrency`/`maxParallel`,
  `--min-free-ram-gb`/`minFreeRamGb`, `--min-free-disk-gb`/`minFreeDiskGb`,
  `--max-cpu-load`/`maxCpuLoad`) > `pdd.json` `autopilot.resources` >
  `WORKFLOW.md` `resources` > persisted explicit runner overrides (ignored when
  a higher-precedence layer selects a profile) > explicit profile preset >
  `WORKFLOW.md` `max_concurrent` > default `laptop` preset. Clamps default CPU
  load ceiling to `<= 256` for large VMs (`>= 285` cores). Validates all bounds
  and schemas fail-closed via own-property lookups (`profile` in
  `laptop`/`vm`/`custom` — rejecting `null`; `maxParallel` int `1..16`;
  `minFreeRamGb` finite `0.25..512`; `minFreeDiskGb` finite `0.5..4096`;
  `maxCpuLoad` `null` or finite `0.1..256` — rejecting `""`; `quotaBackoffMs`
  int `0..3_600_000`; rejecting non-object or unknown keys in `pdd.json`
  `autopilot.resources`) and freezes the result. `extractExplicitCliResources`
  extracts only explicitly passed CLI overrides so `start` persists clean
  overrides without freezing stale defaults.
- **Base-trusted `pdd.json` resource loading (`loadPddAutopilotResources`).**
  Reads optional `autopilot.resources` strictly from regular git blob
  `origin/<base>:pdd.json` with `GIT_TERMINAL_PROMPT=0` (verifying `git ls-tree`
  mode `100644`/`100755` on real git repos and refusing symlinks `120000`,
  returning `undefined` when absent and returning raw `autopilot.resources` when
  present so schema validation fails closed; never reading PR working-tree overrides).
- **Live headroom guard, status summary, and stale-worktree auto-pruning (`defaultWorktreeRoot`, `evaluateMachineHeadroom`, `makeHeadroomEvaluator`, `computeStatusCapacity`, `pruneStaleWorktrees`).**
  `defaultWorktreeRoot` resolves `join(autopilotStateRoot({ env }), 'worktrees', shortHash(realRepoRoot))`
  matching `workspace-runner.mjs`. Reuses `readMachineResources` (`includeGuard: true`)
  as the single observation source. Uses `min(memory.available, cgroup.memoryFree)`
  when Linux cgroup v2 sets a lower bound, and compares unrounded `obs.load > limits.maxCpuLoad`
  to avoid false-positive rounding throttles. Before throttling on low disk
  (`freeDiskGb < minFreeDiskGb`), when `allowPrune !== false` and `worktreeRoot`
  is set, `pruneStaleWorktrees` calls `lstatSync(raw)` BEFORE `realpathSync(raw)`
  (rejecting symlinks and non-directories), guards against `/`, `repoRoot`,
  paths outside `worktreeRoot`, and active worker paths (unioned with live
  `readActiveWorkers` paths in `makeHeadroomEvaluator`), passes `'--'` before
  paths to `git worktree remove --force`, and re-measures disk once.
  `computeStatusCapacity` passes `allowPrune: false` so read-only `status`
  never mutates worktrees. Caps `effectiveLimit` smoothly when RAM, disk, CPU
  load, macOS memory pressure (`level >= 2`), unreadable memory observation
  (fail-safe cap `1`), or active quota backoff applies, emitting human-readable
  `reasons` and a concise status `summary` (`workers=A/M` plus throttle reason).
- **Atomic redacted active-worker registry (`readActiveWorkers`, `registerActiveWorker`, `unregisterActiveWorker`).**
  Validates non-empty control-free `repoKey` and optional `stateRoot`, positive
  safe-integer `issue` and `pid`, and dense own-index `touchedFiles`. Stores
  entries under `<stateRoot>/workers/<shortHash(repoKey)>.json` via
  `assertSafePrivateDir` (`0700`), `isPathAtOrInside`, symlink/non-file refusal,
  `O_RDONLY | O_NOFOLLOW` + `fstatSync().isFile()` reads (refusing FIFOs), and
  `redactJsonLine` + `writeAtomicPrivate` (`0600`), pruning dead PIDs (`ESRCH`).
- **File and area conflict avoidance (`hasFileConflict`, `extractTouchedFiles`).**
  Ignores non-string entries, trims before stripping repeated `./` and `/`
  prefixes, normalizes `\` to `/`, lowercases, iterates dense own indices, and
  compares both exact paths and owning module/prompt stems (`prompts/<stem>.prompt.md`
  and `src/<stem>.*`). Treats empty/unknown `touchedFiles` conservatively as
  conflicting whenever any other worker is active.
- **Bounded concurrent issue pool (`runParallelPool`, `executeParallelTick`).**
  Keys active workers with unique `Symbol('job')` tokens (preventing duplicate
  key overwrite), supports `initialQuotaBackoffUntilMs` / `initialQuotaBackoffs`,
  re-evaluates `evaluateMachineHeadroom` before every spawn, skips/defers items
  that overlap files or stems with active workers (and already-completed
  same-tick workers when `deferConflicts` is `true`), arms `quotaBackoffUntilMs`
  on any worker returning `{ outage: true }` or `{ status: 'parked' }`, and
  returns `{ results, deferred, throttled, quotaBackoffs, finalHeadroom }`.
  `executeParallelTick` handles empty `eligible` safely, propagates preflight
  classifier outages into `runParallelPool` quota backoff, and returns either
  `{ delegate }` (when delegating a single non-ready stop) or
  `{ exitCode, message, json }`.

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
- `extractTouchedFiles(classification, beef?) -> string[]`
- `hasFileConflict(candidateFiles, activeWorkers) -> { conflict: boolean, reason: string|null, matched: string[], conflictingIssue: number|null }`
- `runParallelPool({ items, limits, evaluateHeadroom, deferConflicts = true, initialQuotaBackoffUntilMs = 0, initialQuotaBackoffs = 0, onConflictSkip?, onThrottle?, workerFn, now? }) -> Promise<{ results: Array<object>, deferred: Array<object>, throttled: Array<object>, quotaBackoffs: number, finalHeadroom: object|null }>`
- `executeParallelTick({ eligible, classifyEntry, processCandidate, limits, evalHr, repoFullName, effectiveMode, log, now? }) -> Promise<{ delegate: object } | { exitCode: number, message: string, json: object }>`

## Dependencies

- Node built-ins: `node:child_process`, `node:fs`, `node:os`, `node:path`.
- Layer-0 shared primitives: `src/shared/atomic-fs.mjs`, `src/shared/state-dir.mjs`.
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md)
- [Machine resource observations](../cli/machine-resources.prompt.md)
