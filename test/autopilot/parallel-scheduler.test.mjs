import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';

import {
  RESOURCE_PROFILES,
  computeStatusCapacity,
  evaluateMachineHeadroom,
  executeParallelTick,
  extractTouchedFiles,
  hasFileConflict,
  loadPddAutopilotResources,
  pruneStaleWorktrees,
  readActiveWorkers,
  registerActiveWorker,
  resolveResourceLimits,
  runParallelPool,
  unregisterActiveWorker,
} from '../../src/autopilot/parallel-scheduler.mjs';

const GIB = 1024 ** 3;

function makeTempDir(t, prefix = 'pdd-ap-par-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function makeResources({ ramGb = 16, diskGb = 50, load = 1.0, cpuCount = 8, pressureLevel = 0, cgroupRamGb = null } = {}) {
  return async () => ({
    cpuCount,
    load,
    memory: { available: ramGb === null ? null : ramGb * GIB, total: 32 * GIB },
    disk: { available: diskGb === null ? null : diskGb * GIB, total: 200 * GIB },
    pressure: { io: 0, memory: 0, level: pressureLevel },
    cgroup: { cpus: null, memoryMax: null, memoryFree: cgroupRamGb === null ? null : cgroupRamGb * GIB },
  });
}

test('RESOURCE_PROFILES and resolveResourceLimits enforce laptop/vm presets, precedence, and fail-closed bounds', () => {
  assert.equal(Object.isFrozen(RESOURCE_PROFILES), true);
  assert.equal(RESOURCE_PROFILES.laptop.maxParallel, 2);
  assert.equal(RESOURCE_PROFILES.laptop.minFreeDiskGb, 5);
  assert.equal(RESOURCE_PROFILES.vm.maxParallel, 6);

  // Default laptop preset
  const def = resolveResourceLimits({ cpuCount: 8 });
  assert.equal(def.profile, 'laptop');
  assert.equal(def.maxParallel, 2);
  assert.equal(def.minFreeRamGb, 4);
  assert.equal(def.minFreeDiskGb, 5);
  assert.equal(def.maxCpuLoad, 6);
  assert.equal(def.quotaBackoffMs, 60_000);
  assert.equal(Object.isFrozen(def), true);

  // Explicit --profile vm overrides workflow default max_concurrent=2
  const vm = resolveResourceLimits({ cliFlags: { '--profile': 'vm' }, workflowMaxConcurrent: 2, cpuCount: 16 });
  assert.equal(vm.profile, 'vm');
  assert.equal(vm.maxParallel, 6);
  assert.equal(vm.minFreeDiskGb, 15);
  assert.equal(vm.maxCpuLoad, 14.4);

  // Strict precedence: CLI > pdd.json > WORKFLOW.md resources > runner > workflowMaxConcurrent > preset
  const prec = resolveResourceLimits({
    cliFlags: { '--concurrency': '5', '--min-free-ram-gb': '6.5' },
    pddJsonResources: { maxParallel: 4, minFreeRamGb: 3, minFreeDiskGb: 12 },
    configResources: { max_parallel: 3, min_free_disk_gb: 20, max_cpu_load: null },
    runnerResources: { maxParallel: 1, quotaBackoffMs: 30_000 },
    workflowMaxConcurrent: 2,
    cpuCount: 8,
  });
  assert.equal(prec.maxParallel, 5);
  assert.equal(prec.minFreeRamGb, 6.5);
  assert.equal(prec.minFreeDiskGb, 12);
  assert.equal(prec.maxCpuLoad, null);
  assert.equal(prec.quotaBackoffMs, 30_000);

  // Respects workflowMaxConcurrent=1 when no explicit profile or resources override
  const singleWf = resolveResourceLimits({ workflowMaxConcurrent: 1, cpuCount: 8 });
  assert.equal(singleWf.maxParallel, 1);

  // Prototype-pollution immunity: custom-prototype objects fail closed; null-prototype objects work cleanly
  const polluted = Object.create({ maxParallel: 16, profile: 'vm' });
  assert.throws(() => resolveResourceLimits({ pddJsonResources: polluted, cpuCount: 4 }), err => err.code === 'invalid_flag');
  const nullProto = Object.assign(Object.create(null), { maxParallel: 3 });
  assert.equal(resolveResourceLimits({ pddJsonResources: nullProto, cpuCount: 4 }).maxParallel, 3);

  // Fail-closed validation: invalid profiles (incl null), out-of-range, empty string maxCpuLoad, unknown pdd.json keys, non-object pdd.json
  for (const bad of [
    { cliFlags: { '--profile': 'turbo' } },
    { cliFlags: { '--profile': null } },
    { pddJsonResources: { profile: null } },
    { pddJsonResources: 'vm' },
    { pddJsonResources: { max_parrallel: 4 } },
    { cliFlags: { '--concurrency': '0' } },
    { cliFlags: { '--concurrency': '17' } },
    { cliFlags: { '--concurrency': '2.5' } },
    { cliFlags: { '--min-free-ram-gb': '0.1' } },
    { cliFlags: { '--min-free-ram-gb': 'NaN' } },
    { cliFlags: { '--min-free-disk-gb': '0.1' } },
    { cliFlags: { '--max-cpu-load': '-1' } },
    { cliFlags: { '--max-cpu-load': '' } },
    { pddJsonResources: { quotaBackoffMs: -5 } },
  ]) {
    assert.throws(() => resolveResourceLimits(bad), err => err.code === 'invalid_flag');
  }

  // Large VM (>= 285 vCPU) clamps defaultCpuLoad to <= 256 instead of crashing
  const hugeVm = resolveResourceLimits({ profile: 'vm', cpuCount: 320 });
  assert.equal(hugeVm.maxCpuLoad, 256);

  // Higher-precedence explicit profile drops stale lower-precedence runnerResources
  const switched = resolveResourceLimits({
    cliFlags: { '--profile': 'vm' },
    runnerResources: { profile: 'laptop', maxParallel: 2, minFreeDiskGb: 10, maxCpuLoad: 6 },
    cpuCount: 8,
  });
  assert.equal(switched.profile, 'vm');
  assert.equal(switched.maxParallel, 6);
  assert.equal(switched.minFreeDiskGb, 15);
  assert.equal(switched.maxCpuLoad, 7.2);
});

test('loadPddAutopilotResources reads strictly from origin/<base>:pdd.json, ignores dirty tree, and refuses committed symlinks', t => {
  const root = makeTempDir(t, 'pdd-ap-pddres-');
  const bare = join(root, 'origin.git');
  const repo = join(root, 'repo');
  mkdirSync(bare, { recursive: true });
  mkdirSync(repo, { recursive: true });
  const git = (cwd, args) => execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', ...args], { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  git(bare, ['init', '--bare']);
  git(repo, ['init', '-b', 'main']);
  git(repo, ['remote', 'add', 'origin', bare]);

  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({ autopilot: { resources: { profile: 'vm', maxParallel: 3, minFreeRamGb: 6 } } }) + '\n');
  git(repo, ['add', 'pdd.json']);
  git(repo, ['commit', '-m', 'seed base resources']);
  git(repo, ['push', '-u', 'origin', 'main']);

  // Dirty working-tree tampering must be ignored
  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({ autopilot: { resources: { maxParallel: 16, minFreeRamGb: 0.25 } } }) + '\n');
  const loaded = loadPddAutopilotResources({ cwd: repo, baseRef: 'main' });
  assert.deepEqual(loaded, { profile: 'vm', maxParallel: 3, minFreeRamGb: 6 });

  // Committed git symlink pdd.json on origin/symbranch must be refused cleanly -> {}
  git(repo, ['checkout', '-b', 'symbranch']);
  writeFileSync(join(repo, 'target.json'), JSON.stringify({ autopilot: { resources: { maxParallel: 12 } } }));
  rmSync(join(repo, 'pdd.json'));
  symlinkSync('target.json', join(repo, 'pdd.json'));
  git(repo, ['add', 'target.json', 'pdd.json']);
  git(repo, ['commit', '-m', 'symlink pdd.json']);
  git(repo, ['push', '-u', 'origin', 'symbranch']);
  assert.equal(loadPddAutopilotResources({ cwd: repo, baseRef: 'symbranch' }), undefined);
});

test('evaluateMachineHeadroom enforces RAM, cgroup v2, disk (+ stale worktree prune recovery), CPU load, OS pressure, unreadable RAM, and quota backoff', async t => {
  const vmLimits = resolveResourceLimits({ profile: 'vm', cpuCount: 8 }); // maxParallel=6, minFreeRamGb=4, minFreeDiskGb=15, maxCpuLoad=7.2

  // 1. Healthy host
  const healthy = await evaluateMachineHeadroom({ limits: vmLimits, activeWorkers: 1, readResources: makeResources({ ramGb: 12, diskGb: 40, load: 2.0 }) });
  assert.equal(healthy.canSpawn, true);
  assert.equal(healthy.effectiveLimit, 6);
  assert.equal(healthy.allowedNew, 5);
  assert.equal(healthy.summary, 'workers=1/6');

  // 2. Low RAM message matches user-visible format
  const lowRam = await evaluateMachineHeadroom({ limits: vmLimits, activeWorkers: 2, readResources: makeResources({ ramGb: 3.8, diskGb: 40, load: 1.0 }) });
  assert.equal(lowRam.canSpawn, false);
  assert.equal(lowRam.effectiveLimit, 2);
  assert.equal(lowRam.summary, 'workers=2/6 (capped by free RAM: 3.8 GB < 4.0 GB min)');

  // 3. Linux cgroup v2 tighter than host RAM
  const cgroupTight = await evaluateMachineHeadroom({ limits: vmLimits, activeWorkers: 0, readResources: makeResources({ ramGb: 32, cgroupRamGb: 2.5, diskGb: 40, load: 1.0 }) });
  assert.equal(cgroupTight.canSpawn, false);
  assert.match(cgroupTight.reasons[0], /capped by free RAM: 2\.5 GB < 4\.0 GB min/);

  // 4. Unreadable memory fails safe to cap 1
  const noRam = await evaluateMachineHeadroom({ limits: vmLimits, activeWorkers: 0, readResources: makeResources({ ramGb: null, diskGb: 40, load: 1.0 }) });
  assert.equal(noRam.canSpawn, true);
  assert.equal(noRam.effectiveLimit, 1);
  assert.match(noRam.reasons[0], /capped to 1: free RAM unavailable/);

  // 5. High CPU load (unrounded exact-boundary must not false-throttle) & OS memory pressure
  const exactCpuLimits = resolveResourceLimits({ cliFlags: { '--max-cpu-load': '6.25' }, cpuCount: 8 });
  const exactCpuOk = await evaluateMachineHeadroom({ limits: exactCpuLimits, activeWorkers: 0, readResources: makeResources({ ramGb: 16, diskGb: 40, load: 6.25 }) });
  assert.equal(exactCpuOk.canSpawn, true, 'load=6.25 with maxCpuLoad=6.25 must not false-throttle via 1-decimal rounding');

  const highCpu = await evaluateMachineHeadroom({ limits: vmLimits, activeWorkers: 1, readResources: makeResources({ ramGb: 16, diskGb: 40, load: 9.5 }) });
  assert.equal(highCpu.canSpawn, false);
  assert.match(highCpu.reasons[0], /capped by CPU load: 9\.5 > 7\.2 max/);

  const highPress = await evaluateMachineHeadroom({ limits: vmLimits, activeWorkers: 0, readResources: makeResources({ ramGb: 16, diskGb: 40, load: 1.0, pressureLevel: 2 }) });
  assert.equal(highPress.canSpawn, false);
  assert.match(highPress.reasons[0], /OS memory pressure level 2/);

  // allowPrune: false never prunes even when disk is low (used by read-only status)
  let pruneCalledOnReadOnly = false;
  const roLowDisk = await evaluateMachineHeadroom({
    cwd: makeTempDir(t, 'pdd-ap-ro-'),
    worktreeRoot: makeTempDir(t, 'pdd-ap-ro-wt-'),
    allowPrune: false,
    limits: vmLimits,
    activeWorkers: 0,
    readResources: makeResources({ ramGb: 16, diskGb: 5.0, load: 1.0 }),
    pruneStale: async () => { pruneCalledOnReadOnly = true; return { pruned: [], errors: [] }; },
  });
  assert.equal(pruneCalledOnReadOnly, false);
  assert.equal(roLowDisk.canSpawn, false);

  // 6. Quota backoff steps concurrency down to 1
  const nowMs = 1_700_000_000_000;
  const backoff = await evaluateMachineHeadroom({ limits: vmLimits, activeWorkers: 1, quotaBackoffUntilMs: nowMs + 45_000, now: () => nowMs, readResources: makeResources({ ramGb: 16, diskGb: 40, load: 1.0 }) });
  assert.equal(backoff.canSpawn, false);
  assert.equal(backoff.effectiveLimit, 1);
  assert.match(backoff.reasons[0], /quota backoff \(45s remaining\)/);

  // 7. Low disk auto-prunes stale worktrees and re-measures before throttling
  const wtRoot = makeTempDir(t, 'pdd-ap-wtroot-');
  let reads = 0;
  const recovered = await evaluateMachineHeadroom({
    cwd: wtRoot,
    worktreeRoot: wtRoot,
    limits: vmLimits,
    activeWorkers: 0,
    readResources: async () => {
      reads += 1;
      return (await makeResources({ ramGb: 16, diskGb: reads === 1 ? 8.0 : 22.0, load: 1.0 })());
    },
    pruneStale: async () => ({ pruned: [join(wtRoot, 'issue-99')], errors: [] }),
  });
  assert.equal(reads, 2);
  assert.equal(recovered.canSpawn, true);
  assert.deepEqual(recovered.prunedWorktrees, [join(wtRoot, 'issue-99')]);
  assert.equal(recovered.live.freeDiskGb, 22);
});

test('pruneStaleWorktrees removes only inactive worktrees inside worktreeRoot on a real git repo', t => {
  const root = makeTempDir(t, 'pdd-ap-prune-');
  const repo = join(root, 'repo');
  const wtRoot = join(root, 'worktrees');
  const outsideWt = join(root, 'outside-wt');
  mkdirSync(repo, { recursive: true });
  mkdirSync(wtRoot, { recursive: true });
  const git = (cwd, args) => execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', ...args], { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  git(repo, ['init', '-b', 'main']);
  writeFileSync(join(repo, 'README.md'), '# demo\n');
  git(repo, ['add', 'README.md']);
  git(repo, ['commit', '-m', 'init']);

  const activeWt = join(wtRoot, 'issue-10');
  const staleWt = join(wtRoot, 'issue-11');
  git(repo, ['worktree', 'add', '-b', 'autopilot/issue-10', activeWt, 'main']);
  git(repo, ['worktree', 'add', '-b', 'autopilot/issue-11', staleWt, 'main']);
  git(repo, ['worktree', 'add', '-b', 'manual/outside', outsideWt, 'main']);

  // Safety refusal on worktreeRoot === repoRoot or '/'
  assert.deepEqual(pruneStaleWorktrees({ repoRoot: repo, worktreeRoot: repo }).pruned, []);
  assert.deepEqual(pruneStaleWorktrees({ repoRoot: repo, worktreeRoot: '/' }).pruned, []);

  const res = pruneStaleWorktrees({ repoRoot: repo, worktreeRoot: wtRoot, activePaths: [activeWt] });
  assert.equal(res.pruned.length, 1);
  assert.equal(existsSync(staleWt), false, 'stale worktree must be pruned');
  assert.equal(existsSync(activeWt), true, 'active worktree must be preserved');
  assert.equal(existsSync(outsideWt), true, 'worktree outside worktreeRoot must never be touched');

  // Symlinked worktree path targeting inside worktreeRoot must NEVER be passed to git worktree remove
  const symTarget = join(wtRoot, 'real-dir');
  mkdirSync(symTarget, { recursive: true });
  const symLink = join(root, 'sneaky-link');
  symlinkSync(symTarget, symLink);
  const removedArgs = [];
  const symRes = pruneStaleWorktrees({
    repoRoot: repo,
    worktreeRoot: wtRoot,
    gitExec: args => {
      if (args[0] === 'worktree' && args[1] === 'list') return `worktree ${repo}\nworktree ${symLink}\n`;
      if (args[0] === 'worktree' && args[1] === 'remove') removedArgs.push(args);
      return '';
    },
  });
  assert.equal(symRes.pruned.length, 0);
  assert.equal(removedArgs.length, 0, 'symlinked worktree path must be rejected before realpath');

  // Cleanup remaining test worktrees
  git(repo, ['worktree', 'remove', '--force', activeWt]);
  git(repo, ['worktree', 'remove', '--force', outsideWt]);
});

test('active-worker registry tracks live workers, prunes dead PIDs, redacts secrets, refuses symlinks, and feeds computeStatusCapacity without pruning', async t => {
  const stateRoot = makeTempDir(t, 'pdd-ap-workers-');
  const repoKey = 'acme-oss/demo';

  registerActiveWorker({ stateRoot, repoKey, worker: { issue: 10, pid: 1001, worktreePath: '/tmp/wt-10', touchedFiles: ['src/a.mjs'] }, isPidAlive: p => p === 1001 || p === 1002 });
  registerActiveWorker({ stateRoot, repoKey, worker: { issue: 11, pid: 1002, worktreePath: '/tmp/wt-11', touchedFiles: ['src/b.mjs'] }, isPidAlive: p => p === 1001 || p === 1002 });
  assert.deepEqual(readActiveWorkers({ stateRoot, repoKey, isPidAlive: p => p === 1001 }).map(w => w.issue), [10]);

  const cap = await computeStatusCapacity({
    cwd: stateRoot,
    stateRoot,
    repoKey,
    cfg: { base: 'main', max_concurrent: 2 },
    deps: { pddJsonResources: { profile: 'vm' }, readResources: makeResources({ ramGb: 3.5, diskGb: 5.0, load: 1.0 }), isPidAlive: p => p === 1001 },
  });
  assert.equal(cap.limits.profile, 'vm');
  assert.equal(cap.live.activeWorkers, 1);
  assert.equal(cap.canSpawn, false);
  assert.deepEqual(cap.prunedWorktrees, [], 'read-only status must never prune worktrees');
  assert.match(cap.summary, /workers=1\/6 \(capped by free RAM: 3\.5 GB < 4\.0 GB min/);

  unregisterActiveWorker({ stateRoot, repoKey, issue: 10, pid: 1001, isPidAlive: () => true });
  assert.deepEqual(readActiveWorkers({ stateRoot, repoKey, isPidAlive: p => p === 1001 }).map(w => w.issue), []);

  // Symlink refusal on worker registry file & invalid worker validation
  const symState = makeTempDir(t, 'pdd-ap-sym-workers-');
  const workersDir = join(symState, 'workers');
  mkdirSync(workersDir, { recursive: true, mode: 0o700 });
  const targetFile = join(symState, 'outside.json');
  writeFileSync(targetFile, '{"v":1,"workers":[{"issue":9,"pid":999}]}');
  const { shortHash } = await import('../../src/shared/state-dir.mjs');
  symlinkSync(targetFile, join(workersDir, `${shortHash(repoKey)}.json`));
  assert.deepEqual(readActiveWorkers({ stateRoot: symState, repoKey, isPidAlive: () => true }), [], 'readActiveWorkers must refuse symlink registry');
  assert.throws(
    () => registerActiveWorker({ stateRoot: symState, repoKey, worker: { issue: 1, pid: 100 }, isPidAlive: () => true }),
    err => err.code === 'symlink_rejected',
  );
  assert.throws(
    () => registerActiveWorker({ stateRoot, repoKey, worker: { issue: -1, pid: 100 } }),
    err => err.code === 'invalid_worker',
  );
});

test('hasFileConflict detects exact overlaps, normalized paths, prompt-vs-code stem overlap, non-string/sparse inputs, and unknown scopes', () => {
  assert.deepEqual(extractTouchedFiles({ touched_files: ['src/a.mjs', 'src/a.mjs'] }, { touched_files: ['prompts/a.prompt.md'] }), ['src/a.mjs', 'prompts/a.prompt.md']);

  const active = [{ issue: 10, touchedFiles: ['src/autopilot/verify-gate.mjs'] }];
  assert.equal(hasFileConflict(['src/autopilot/providers.mjs'], active).conflict, false);
  assert.equal(hasFileConflict([' ././src\\autopilot\\verify-gate.mjs '], active).conflict, true);
  assert.equal(hasFileConflict(['/src/autopilot/verify-gate.mjs'], active).conflict, true);

  const stemOverlap = hasFileConflict(['prompts/autopilot/verify-gate.prompt.md'], active);
  assert.equal(stemOverlap.conflict, true);
  assert.equal(stemOverlap.reason, 'overlapping-files');
  assert.equal(stemOverlap.conflictingIssue, 10);

  // Non-string entries [{}] or [123] must not bypass unknown-scope fail-closed check
  assert.equal(hasFileConflict([{}], active).reason, 'unknown-scope-while-active');
  assert.equal(hasFileConflict([123], active).reason, 'unknown-scope-while-active');
  assert.equal(hasFileConflict([], active).reason, 'unknown-scope-while-active');
  assert.equal(hasFileConflict([], []).conflict, false);
  assert.equal(hasFileConflict(['src/x.mjs'], [{ issue: 12, touchedFiles: [] }]).reason, 'active-worker-unknown-scope');
});

test('runParallelPool proves true concurrent overlap on disjoint issues, defers conflicts, throttles on low headroom, and applies quota backoff', async () => {
  const limits = resolveResourceLimits({ cliFlags: { '--concurrency': '2' }, cpuCount: 8 });
  let inFlight = 0;
  let maxObserved = 0;
  let releaseBoth;
  const bothStarted = new Promise(r => { releaseBoth = r; });
  let startedCount = 0;
  let gateOpen;
  const holdGate = new Promise(r => { gateOpen = r; });
  const conflictLog = [];

  const items = [
    { issue: 10, touchedFiles: ['src/alpha.mjs'] },
    { issue: 11, touchedFiles: ['src/beta.mjs'] },
    { issue: 12, touchedFiles: ['prompts/alpha.prompt.md'] }, // overlaps #10 via stem!
    { issue: 13, touchedFiles: ['src/gamma.mjs'] },
  ];

  const poolPromise = runParallelPool({
    items,
    limits,
    deferConflicts: true,
    evaluateHeadroom: ({ activeWorkers, quotaBackoffUntilMs }) => evaluateMachineHeadroom({
      limits,
      activeWorkers,
      quotaBackoffUntilMs,
      readResources: makeResources({ ramGb: 16, diskGb: 50, load: 1.0 }),
    }),
    onConflictSkip: (it, c) => conflictLog.push({ issue: it.issue, conflictingIssue: c.conflictingIssue }),
    workerFn: async it => {
      inFlight += 1;
      maxObserved = Math.max(maxObserved, inFlight);
      if (it.issue === 10 || it.issue === 11) {
        startedCount += 1;
        if (startedCount === 2) releaseBoth();
        await holdGate;
      }
      inFlight -= 1;
      return { ok: true, issue: it.issue, status: 'held-observe' };
    },
  });

  await bothStarted;
  assert.equal(inFlight, 2, 'disjoint issues #10 and #11 must be in-flight simultaneously');
  gateOpen();
  const pool = await poolPromise;
  assert.equal(maxObserved, 2);
  assert.deepEqual(pool.results.map(r => r.item.issue).sort((a, b) => a - b), [10, 11, 13]);
  assert.deepEqual(pool.deferred.map(d => d.item.issue), [12]);
  assert.equal(conflictLog.length, 1);
  assert.equal(conflictLog[0].conflictingIssue, 10);

  // Quota backoff when a worker hits outage (3 items with concurrency 2: #20 fails fast with outage, arming backoff before #22 spawns)
  let seenBackoffUntil = 0;
  let seenEffectiveDuringBackoff = null;
  const nowMs = 1_700_000_000_000;
  const outageLimits = resolveResourceLimits({ cliFlags: { '--concurrency': '2' }, cpuCount: 8 });
  const outagePool = await runParallelPool({
    items: [
      { issue: 20, touchedFiles: ['src/one.mjs'] },
      { issue: 21, touchedFiles: ['src/two.mjs'] },
      { issue: 22, touchedFiles: ['src/three.mjs'] },
    ],
    limits: outageLimits,
    now: () => nowMs,
    evaluateHeadroom: async ({ activeWorkers, quotaBackoffUntilMs }) => {
      seenBackoffUntil = Math.max(seenBackoffUntil, quotaBackoffUntilMs);
      const hr = await evaluateMachineHeadroom({ limits: outageLimits, activeWorkers, quotaBackoffUntilMs, now: () => nowMs, readResources: makeResources() });
      if (quotaBackoffUntilMs > nowMs) seenEffectiveDuringBackoff = hr.effectiveLimit;
      return hr;
    },
    workerFn: async it => {
      if (it.issue === 20) return { ok: true, issue: 20, status: 'parked', outage: true };
      await new Promise(r => setTimeout(r, 10));
      return { ok: true, issue: it.issue, status: 'held-observe' };
    },
  });
  assert.equal(outagePool.quotaBackoffs, 1);
  assert.equal(seenBackoffUntil, nowMs + 60_000);
  assert.equal(seenEffectiveDuringBackoff, 1, 'quota backoff must step effectiveLimit down to 1');

  // Zero-headroom throttling skips spawning completely
  const throttledPool = await runParallelPool({
    items: [{ issue: 30, touchedFiles: ['src/x.mjs'] }],
    limits,
    evaluateHeadroom: ({ activeWorkers }) => evaluateMachineHeadroom({ limits, activeWorkers, readResources: makeResources({ ramGb: 1.0 }) }),
    workerFn: async () => { throw new Error('must not spawn when throttled'); },
  });
  assert.equal(throttledPool.results.length, 0);
  assert.equal(throttledPool.throttled.length, 1);

  // Duplicate issue numbers never overwrite active Map entries, and setWorktreePath protects live worktrees from mid-tick disk pruning
  const seenPruneActivePaths = [];
  const dupCompleted = [];
  const dupLimits = resolveResourceLimits({ cliFlags: { '--concurrency': '2' }, cpuCount: 8 });
  const wtRoot = mkdtempSync(join(tmpdir(), 'pdd-ap-midprune-'));
  try {
    let evalCount = 0;
    const dupPool = await runParallelPool({
      items: [
        { issue: 77, touchedFiles: ['src/p1.mjs'] },
        { issue: 77, touchedFiles: ['src/p2.mjs'] },
      ],
      limits: dupLimits,
      evaluateHeadroom: ({ activeWorkers, activePaths }) => {
        evalCount += 1;
        return evaluateMachineHeadroom({
          cwd: wtRoot,
          worktreeRoot: wtRoot,
          limits: dupLimits,
          activeWorkers,
          activePaths,
          readResources: makeResources({ ramGb: 16, diskGb: evalCount === 2 ? 4.0 : 40.0, load: 1.0 }),
          pruneStale: async ({ activePaths: ap }) => { seenPruneActivePaths.push([...ap]); return { pruned: [], errors: [] }; },
        });
      },
      workerFn: async (it, { setWorktreePath }) => {
        setWorktreePath(join(wtRoot, 'issue-77'));
        await new Promise(r => setTimeout(r, 15));
        dupCompleted.push(it.touchedFiles[0]);
        return { ok: true, issue: it.issue };
      },
    });
    assert.equal(dupPool.results.length, 2, 'duplicate issue keys must never overwrite active worker Map entries');
    assert.deepEqual(dupCompleted.sort(), ['src/p1.mjs', 'src/p2.mjs']);
    assert.ok(seenPruneActivePaths.some(ap => ap.includes(join(wtRoot, 'issue-77'))), `active worker worktreePath must be protected during mid-tick disk prune: ${JSON.stringify(seenPruneActivePaths)}`);
  } finally {
    rmSync(wtRoot, { recursive: true, force: true });
  }
});

test('laptop preset allows 6-9 GB free disk without throttling to 0 workers while still throttling below 5 GB', async () => {
  const laptopLimits = resolveResourceLimits({ profile: 'laptop', cpuCount: 8 });
  assert.equal(laptopLimits.minFreeDiskGb, 5);
  const okAt7Gb = await evaluateMachineHeadroom({ limits: laptopLimits, activeWorkers: 0, readResources: makeResources({ ramGb: 12, diskGb: 7.0, load: 1.0 }) });
  assert.equal(okAt7Gb.canSpawn, true, 'laptop with 7.0 GB free disk must not be throttled to 0 workers');
  assert.equal(okAt7Gb.effectiveLimit, 2);
  const throttledAt4Gb = await evaluateMachineHeadroom({ limits: laptopLimits, activeWorkers: 0, readResources: makeResources({ ramGb: 12, diskGb: 4.5, load: 1.0 }) });
  assert.equal(throttledAt4Gb.canSpawn, false, 'laptop below 5.0 GB free disk must still throttle');
  assert.match(throttledAt4Gb.reasons[0], /capped by free disk: 4\.5 GB < 5\.0 GB min/);
});

test('executeParallelTick processes ALL non-ready candidates when readyItems is empty instead of dropping otherItems[1..]', async () => {
  const limits = resolveResourceLimits({ profile: 'vm', cpuCount: 8 });
  const processed = [];
  const logged = [];
  const res = await executeParallelTick({
    eligible: [
      { issue: 101, cand: { number: 101 } },
      { issue: 102, cand: { number: 102 } },
      { issue: 103, cand: { number: 103 } },
    ],
    classifyEntry: async e => {
      if (e.issue === 101) return { ok: true, json: { class: 'out-of-scope', mode: 'small-change', summary: 'Ops task' } };
      if (e.issue === 102) return { ok: true, json: { class: 'duplicate', mode: 'bug', summary: 'Dup of #99' } };
      return { ok: true, json: { class: 'needs-person', mode: 'feature', summary: 'Needs UX choice' } };
    },
    processCandidate: async e => {
      processed.push(e.issue);
      const cls = e.preClsRes.json.class;
      return { exitCode: 0, json: { ok: true, issue: e.issue, status: cls, summary: e.preClsRes.json.summary } };
    },
    limits,
    evalHr: async () => { throw new Error('pool must not run when readyItems is empty'); },
    repoFullName: 'acme/demo',
    effectiveMode: 'observe',
    log: entry => logged.push(entry),
  });
  assert.deepEqual(processed, [101, 102, 103], 'all non-ready candidates must be triaged without silently dropping otherItems[1..]');
  assert.equal(res.delegate, undefined);
  assert.equal(res.exitCode, 0);
  assert.equal(res.noReady, true);
  assert.equal(res.json.status, 'triaged-batch');
  assert.equal(res.json.results.length, 3);
  assert.deepEqual(res.json.triaged.map(t => [t.issue, t.status]), [[101, 'out-of-scope'], [102, 'duplicate'], [103, 'needs-person']]);
  assert.equal(logged.length, 1);

  // Mid-batch preflight outage still processes both earlier non-ready item and the outage item, recording quotaBackoffs=1
  const processedOutage = [];
  const resOut = await executeParallelTick({
    eligible: [{ issue: 201 }, { issue: 202 }, { issue: 203 }],
    classifyEntry: async e => (e.issue === 201
      ? { ok: true, json: { class: 'duplicate', mode: 'bug', summary: 'Dup' } }
      : { ok: false, failure: { bucket: 'outage', reason: 'rate_limited' } }),
    processCandidate: async e => {
      processedOutage.push(e.issue);
      return { exitCode: 0, json: { ok: true, issue: e.issue, status: e.preClsRes.ok ? 'duplicate' : 'parked' } };
    },
    limits,
    evalHr: async () => { throw new Error('pool must not run'); },
    repoFullName: 'acme/demo',
    effectiveMode: 'observe',
  });
  assert.deepEqual(processedOutage, [201, 202]);
  assert.equal(resOut.json.quotaBackoffs, 1);

  // Single non-ready item still delegates cleanly
  const single = await executeParallelTick({
    eligible: [{ issue: 301 }],
    classifyEntry: async () => ({ ok: true, json: { class: 'needs-person', mode: 'bug', summary: 'Clarify' } }),
    processCandidate: async e => ({ exitCode: 0, json: { ok: true, issue: e.issue, status: 'needs-person' } }),
    limits,
    evalHr: async () => { throw new Error('pool must not run'); },
    repoFullName: 'acme/demo',
    effectiveMode: 'observe',
  });
  assert.deepEqual(single.delegate, { exitCode: 0, json: { ok: true, issue: 301, status: 'needs-person' } });
});
