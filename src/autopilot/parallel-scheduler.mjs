// Prompt: prompts/autopilot/parallel-scheduler.prompt.md

import { execFileSync } from 'node:child_process';
import * as nativeFs from 'node:fs';
import { cpus } from 'node:os';
import { join, resolve, sep } from 'node:path';
import { readMachineResources } from '../machine-resources.mjs';
import { assertSafePrivateDir, isPathAtOrInside, writeAtomicPrivate } from '../shared/atomic-fs.mjs';
import { autopilotStateRoot, shortHash } from '../shared/state-dir.mjs';
import { redactJsonLine } from './secret-redaction.mjs';

const GIB = 1024 ** 3;
const PROFILE_NAMES = new Set(['laptop', 'vm', 'custom']);
const BRANCH_RE = /^[A-Za-z0-9_][A-Za-z0-9._/+-]{0,199}$/;
const PDD_RES_KEYS = new Set(['profile', 'maxParallel', 'max_parallel', 'minFreeRamGb', 'min_free_ram_gb', 'minFreeDiskGb', 'min_free_disk_gb', 'maxCpuLoad', 'max_cpu_load', 'quotaBackoffMs', 'quota_backoff_ms']);

export const RESOURCE_PROFILES = Object.freeze({
  laptop: Object.freeze({ maxParallel: 2, minFreeRamGb: 4, minFreeDiskGb: 5, maxCpuLoadRatio: 0.75, minCpuLoadFloor: 2, quotaBackoffMs: 60_000 }),
  vm: Object.freeze({ maxParallel: 6, minFreeRamGb: 4, minFreeDiskGb: 15, maxCpuLoadRatio: 0.9, minCpuLoadFloor: 4, quotaBackoffMs: 60_000 }),
});

const own = (o, k) => (o !== null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const posInt = v => Number.isSafeInteger(v) && v > 0;
const fail = (msg, code = 'invalid_flag') => { throw Object.assign(new Error(msg), { code }); };
const round1 = n => Math.round(n * 10) / 10;
const fmtGb = n => `${round1(n).toFixed(1)} GB`;
const pick = (...vals) => vals.find(v => v !== undefined);
const ownDef = (o, ...ks) => { for (const k of ks) { const v = own(o, k); if (v !== undefined) return v; } return undefined; };

function isValidBranch(branch) {
  if (typeof branch !== 'string' || !BRANCH_RE.test(branch)) return false;
  if (branch === 'HEAD' || branch.startsWith('refs/') || /\/$|\.$|\/\/|\.\./.test(branch)) return false;
  return branch.split('/').every(seg => seg.length > 0 && !seg.startsWith('.') && !seg.endsWith('.lock'));
}

function parseNumOpt(raw, { min, max, integer = false, allowNull = false, name }) {
  if (raw === undefined) return undefined;
  if (raw === null) return allowNull ? null : fail(`Invalid ${name}: null`);
  if (raw === '') fail(`Invalid ${name}: ""`);
  const n = typeof raw === 'number' ? raw : (typeof raw === 'string' && /^-?(?:0|[1-9]\d*)(?:\.\d+)?$/.test(raw.trim()) ? Number(raw.trim()) : Number.NaN);
  if (!Number.isFinite(n) || (integer && !Number.isSafeInteger(n)) || n < min || n > max) fail(`Invalid ${name}: ${String(raw)} (expected ${integer ? 'int' : 'number'} ${min}..${max})`);
  return n === 0 ? 0 : n;
}

function readFlag(flags, ...keys) {
  const f = ownOpts(flags);
  for (const k of keys) { if (own(f, k) !== undefined) return own(f, k); if (own(f, `--${k}`) !== undefined) return own(f, `--${k}`); }
  return undefined;
}

export function defaultWorktreeRoot(cwd = process.cwd(), env = process.env, fs = nativeFs) {
  let realRepo = resolve(cwd);
  try { realRepo = fs.realpathSync(cwd); } catch {}
  return join(autopilotStateRoot({ env }), 'worktrees', shortHash(realRepo));
}

export function loadPddAutopilotResources({ cwd = process.cwd(), baseRef = 'main', gitExec, env = process.env } = {}) {
  const branch = typeof baseRef === 'string' && baseRef.startsWith('origin/') ? baseRef.slice(7) : String(baseRef ?? 'main');
  if (!isValidBranch(branch)) return undefined;
  const runGit = gitExec ?? ((args, opts) => execFileSync('git', args, { encoding: 'utf8', shell: false, stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 2 * 1024 * 1024, env: { ...env, GIT_TERMINAL_PROMPT: '0' }, ...opts }));
  const ref = `origin/${branch}`;
  let raw = null;
  try {
    if (!gitExec) {
      const ls = String(runGit(['ls-tree', '--full-tree', '-z', ref, '--', 'pdd.json'], { cwd }) ?? '');
      const entries = ls.split('\0').filter(Boolean);
      const m = entries.length === 1 ? /^(\d{6}) (blob|tree|commit) ([0-9a-f]{4,64})\t(.+)$/.exec(entries[0]) : null;
      if (!m || m[4] !== 'pdd.json' || m[2] !== 'blob' || (m[1] !== '100644' && m[1] !== '100755')) return undefined;
      raw = String(runGit(['cat-file', 'blob', m[3]], { cwd }) ?? '');
    } else {
      const out = runGit(['show', `${ref}:pdd.json`], { cwd });
      if (typeof out === 'string' && out.trim()) raw = out;
    }
  } catch { return undefined; }
  if (!raw || !raw.trim()) return undefined;
  try {
    const parsed = JSON.parse(raw), ap = isPlainObj(parsed) ? own(parsed, 'autopilot') : undefined;
    if (!isPlainObj(ap) || !Object.hasOwn(ap, 'resources')) return undefined;
    return ap.resources;
  } catch { return undefined; }
}

export function extractExplicitCliResources(flags = {}) {
  const out = {}, p = readFlag(flags, 'profile'), c = readFlag(flags, 'concurrency', 'maxParallel', 'max-parallel'), r = readFlag(flags, 'minFreeRamGb', 'min-free-ram-gb'), d = readFlag(flags, 'minFreeDiskGb', 'min-free-disk-gb'), cpu = readFlag(flags, 'maxCpuLoad', 'max-cpu-load');
  if (p !== undefined) out.profile = p; if (c !== undefined) out.maxParallel = c; if (r !== undefined) out.minFreeRamGb = r; if (d !== undefined) out.minFreeDiskGb = d; if (cpu !== undefined) out.maxCpuLoad = cpu;
  return out;
}

export function resolveResourceLimits(rawOpts = {}) {
  const opts = ownOpts(rawOpts), cli = ownOpts(opts.cliFlags);
  let pddRes = {};
  if (opts.pddJsonResources !== undefined) {
    if (!isPlainObj(opts.pddJsonResources)) fail('pdd.json autopilot.resources must be an object');
    for (const k of Object.keys(opts.pddJsonResources)) if (!PDD_RES_KEYS.has(k)) fail(`Unknown pdd.json autopilot.resources key "${k}"`);
    pddRes = opts.pddJsonResources;
  }
  const cfgRes = isPlainObj(opts.configResources) ? opts.configResources : {};
  const higherProfile = pick(opts.profile, readFlag(cli, 'profile'), own(pddRes, 'profile'), own(cfgRes, 'profile'));
  // Drop lower-precedence runner overrides when a higher-precedence layer explicitly selects a profile.
  const runRes = higherProfile === undefined && isPlainObj(opts.runnerResources) ? opts.runnerResources : {};
  const explicitProfile = pick(higherProfile, own(runRes, 'profile'));
  const rawProfile = explicitProfile === undefined ? 'laptop' : explicitProfile;
  if (typeof rawProfile !== 'string' || !PROFILE_NAMES.has(rawProfile.trim().toLowerCase())) fail(`Invalid profile "${String(rawProfile)}": expected laptop, vm, or custom`);
  const profile = rawProfile.trim().toLowerCase(), preset = profile === 'vm' ? RESOURCE_PROFILES.vm : RESOURCE_PROFILES.laptop;
  const hostCpus = posInt(opts.cpuCount) ? opts.cpuCount : Math.max(1, cpus().length || 1);

  const maxParallelRaw = pick(
    readFlag(cli, 'concurrency', 'maxParallel', 'max-parallel'),
    ownDef(pddRes, 'maxParallel', 'max_parallel'),
    ownDef(cfgRes, 'max_parallel', 'maxParallel'),
    ownDef(runRes, 'maxParallel', 'max_parallel'),
    explicitProfile !== undefined ? preset.maxParallel : (opts.workflowMaxConcurrent ?? preset.maxParallel),
  );
  const maxParallel = parseNumOpt(maxParallelRaw, { min: 1, max: 16, integer: true, name: 'maxParallel' });
  const minFreeRamGb = parseNumOpt(
    pick(readFlag(cli, 'minFreeRamGb', 'min-free-ram-gb'), ownDef(pddRes, 'minFreeRamGb', 'min_free_ram_gb'), ownDef(cfgRes, 'min_free_ram_gb', 'minFreeRamGb'), ownDef(runRes, 'minFreeRamGb'), preset.minFreeRamGb),
    { min: 0.25, max: 512, name: 'minFreeRamGb' },
  );
  const minFreeDiskGb = parseNumOpt(
    pick(readFlag(cli, 'minFreeDiskGb', 'min-free-disk-gb'), ownDef(pddRes, 'minFreeDiskGb', 'min_free_disk_gb'), ownDef(cfgRes, 'min_free_disk_gb', 'minFreeDiskGb'), ownDef(runRes, 'minFreeDiskGb'), preset.minFreeDiskGb),
    { min: 0.5, max: 4096, name: 'minFreeDiskGb' },
  );
  const defaultCpuLoad = Math.min(256, round1(Math.max(preset.minCpuLoadFloor, hostCpus * preset.maxCpuLoadRatio)));
  const rawCpu = pick(readFlag(cli, 'maxCpuLoad', 'max-cpu-load'), ownDef(pddRes, 'maxCpuLoad', 'max_cpu_load'), ownDef(cfgRes, 'max_cpu_load', 'maxCpuLoad'), ownDef(runRes, 'maxCpuLoad'), defaultCpuLoad);
  const maxCpuLoad = parseNumOpt(rawCpu, { min: 0.1, max: 256, allowNull: true, name: 'maxCpuLoad' });
  const quotaBackoffMs = parseNumOpt(
    pick(ownDef(pddRes, 'quotaBackoffMs', 'quota_backoff_ms'), ownDef(cfgRes, 'quota_backoff_ms', 'quotaBackoffMs'), ownDef(runRes, 'quotaBackoffMs'), preset.quotaBackoffMs),
    { min: 0, max: 3_600_000, integer: true, name: 'quotaBackoffMs' },
  );
  return Object.freeze({ profile, maxParallel, minFreeRamGb, minFreeDiskGb, maxCpuLoad, quotaBackoffMs });
}

export function resolveLimitsForRepo({ cwd = process.cwd(), baseRef, cfg, flags, runner, ignoreRunner = false, env = process.env, deps = {} } = {}) {
  const pddJsonResources = own(deps, 'pddJsonResources') !== undefined
    ? own(deps, 'pddJsonResources')
    : loadPddAutopilotResources({ cwd, baseRef: baseRef ?? own(cfg, 'base') ?? 'main', gitExec: own(deps, 'gitExec'), env });
  const runnerRes = ignoreRunner ? undefined : (isPlainObj(own(runner, 'resourceOverrides')) ? own(runner, 'resourceOverrides') : own(runner, 'resources'));
  return resolveResourceLimits({
    cliFlags: flags,
    pddJsonResources,
    configResources: own(cfg, 'resources'),
    runnerResources: runnerRes,
    workflowMaxConcurrent: own(cfg, 'max_concurrent'),
    cpuCount: own(deps, 'cpuCount'),
  });
}

export function pruneStaleWorktrees({ repoRoot, worktreeRoot, activePaths = [], gitExec, env = process.env, fs = nativeFs } = {}) {
  const pruned = [], errors = [];
  if (typeof repoRoot !== 'string' || !repoRoot || hasCtrl(repoRoot) || typeof worktreeRoot !== 'string' || !worktreeRoot || hasCtrl(worktreeRoot)) return { pruned, errors };
  try { const rSt = fs.lstatSync(worktreeRoot); if (rSt.isSymbolicLink() || !rSt.isDirectory()) return { pruned, errors }; } catch { return { pruned, errors }; }
  let realRepo, realRoot;
  try { realRepo = fs.realpathSync(repoRoot); realRoot = fs.realpathSync(worktreeRoot); } catch { return { pruned, errors }; }
  if (realRoot === '/' || realRoot === realRepo || realRepo.startsWith(realRoot + sep)) return { pruned, errors };
  const activeSet = new Set();
  if (Array.isArray(activePaths)) for (let i = 0; i < activePaths.length; i += 1) { const p = own(activePaths, i); if (typeof p !== 'string' || !p) continue; activeSet.add(resolve(p)); try { activeSet.add(fs.realpathSync(p)); } catch {} }
  const runGit = gitExec ?? ((args, opts) => execFileSync('git', args, { encoding: 'utf8', shell: false, stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 2 * 1024 * 1024, env: { ...env, GIT_TERMINAL_PROMPT: '0' }, ...opts }));
  let porcelain = '';
  try { porcelain = String(runGit(['worktree', 'list', '--porcelain'], { cwd: realRepo }) ?? ''); } catch (e) { errors.push(e?.message || 'worktree list failed'); return { pruned, errors }; }
  for (const line of porcelain.split(/\r?\n/)) {
    if (!line.startsWith('worktree ')) continue;
    const raw = line.slice(9).trim(); if (!raw) continue;
    let st, canon; try { st = fs.lstatSync(raw); if (st.isSymbolicLink() || !st.isDirectory()) continue; canon = fs.realpathSync(raw); } catch { continue; }
    if (canon === realRepo || !canon.startsWith(realRoot + sep) || activeSet.has(canon) || activeSet.has(resolve(raw))) continue;
    try { runGit(['worktree', 'remove', '--force', '--', canon], { cwd: realRepo }); pruned.push(canon); } catch (e) { errors.push(e?.message || `remove failed: ${canon}`); }
  }
  try { runGit(['worktree', 'prune'], { cwd: realRepo }); } catch {}
  return { pruned, errors };
}

export async function evaluateMachineHeadroom(rawOpts = {}) {
  const opts = ownOpts(rawOpts), f = opts.fs ?? nativeFs, limits = opts.limits ?? resolveResourceLimits();
  const activeWorkers = Number.isSafeInteger(opts.activeWorkers) && opts.activeWorkers >= 0 ? opts.activeWorkers : 0;
  const nowMs = typeof opts.now === 'function' ? opts.now() : (opts.now ?? Date.now()), readRes = opts.readResources ?? readMachineResources;
  const allowPrune = opts.allowPrune !== false;
  const probeCwd = typeof opts.worktreeRoot === 'string' && opts.worktreeRoot && f.existsSync(opts.worktreeRoot) ? opts.worktreeRoot : (opts.cwd ?? process.cwd());
  let obs = await readRes({ cwd: probeCwd }, { includeGuard: true });
  let prunedWorktrees = [];
  const ramBytesOf = o => {
    const m = own(own(o, 'memory'), 'available'), cg = own(own(o, 'cgroup'), 'memoryFree');
    if (typeof m === 'number' && Number.isFinite(m) && typeof cg === 'number' && Number.isFinite(cg)) return Math.min(m, cg);
    return typeof m === 'number' && Number.isFinite(m) ? m : (typeof cg === 'number' && Number.isFinite(cg) ? cg : null);
  };
  const diskBytesOf = o => { const d = own(own(o, 'disk'), 'available'); return typeof d === 'number' && Number.isFinite(d) ? d : null; };
  let diskBytes = diskBytesOf(obs);
  if (allowPrune && diskBytes !== null && diskBytes / GIB < limits.minFreeDiskGb && opts.worktreeRoot) {
    const pr = await (opts.pruneStale ?? pruneStaleWorktrees)({ repoRoot: opts.cwd ?? process.cwd(), worktreeRoot: opts.worktreeRoot, activePaths: opts.activePaths ?? [], gitExec: opts.gitExec, env: opts.env, fs: f });
    prunedWorktrees = Array.isArray(pr?.pruned) ? pr.pruned : [];
    if (prunedWorktrees.length > 0) { obs = await readRes({ cwd: probeCwd }, { includeGuard: true }); diskBytes = diskBytesOf(obs); }
  }
  const ramBytes = ramBytesOf(obs), freeRamGb = ramBytes !== null ? round1(ramBytes / GIB) : null, freeDiskGb = diskBytes !== null ? round1(diskBytes / GIB) : null;
  const rawLoad = typeof own(obs, 'load') === 'number' && Number.isFinite(own(obs, 'load')) ? own(obs, 'load') : null;
  const cpuLoad = rawLoad !== null ? round1(rawLoad) : null;
  const cpuCount = posInt(own(obs, 'cpuCount')) ? own(obs, 'cpuCount') : null;
  const pressureLevel = own(own(obs, 'pressure'), 'level') ?? null;

  const reasons = [];
  let effectiveLimit = limits.maxParallel;
  const backoffRemainingMs = Number.isFinite(opts.quotaBackoffUntilMs) ? opts.quotaBackoffUntilMs - nowMs : 0;
  if (backoffRemainingMs > 0) { effectiveLimit = Math.min(effectiveLimit, 1); reasons.push(`capped by quota backoff (${Math.ceil(backoffRemainingMs / 1000)}s remaining)`); }
  if (ramBytes === null) { effectiveLimit = Math.min(effectiveLimit, 1); reasons.push('capped to 1: free RAM unavailable'); }
  else if (ramBytes / GIB < limits.minFreeRamGb) { effectiveLimit = Math.min(effectiveLimit, activeWorkers); reasons.push(`capped by free RAM: ${fmtGb(ramBytes / GIB)} < ${fmtGb(limits.minFreeRamGb)} min`); }
  if (diskBytes !== null && diskBytes / GIB < limits.minFreeDiskGb) { effectiveLimit = Math.min(effectiveLimit, activeWorkers); reasons.push(`capped by free disk: ${fmtGb(diskBytes / GIB)} < ${fmtGb(limits.minFreeDiskGb)} min`); }
  if (limits.maxCpuLoad !== null && rawLoad !== null && rawLoad > limits.maxCpuLoad) { effectiveLimit = Math.min(effectiveLimit, activeWorkers); reasons.push(`capped by CPU load: ${cpuLoad} > ${limits.maxCpuLoad} max`); }
  if (typeof pressureLevel === 'number' && pressureLevel >= 2) { effectiveLimit = Math.min(effectiveLimit, activeWorkers); reasons.push(`capped by OS memory pressure level ${pressureLevel}`); }

  const allowedNew = Math.max(0, effectiveLimit - activeWorkers), canSpawn = allowedNew > 0;
  const summary = `workers=${activeWorkers}/${limits.maxParallel}${reasons.length ? ` (${reasons.join('; ')})` : ''}`;
  return { canSpawn, effectiveLimit, allowedNew, reasons, live: { freeRamGb, freeDiskGb, cpuLoad, cpuCount, pressureLevel, activeWorkers }, prunedWorktrees, summary };
}

const HEALTHY_MOCK_RESOURCES = Object.freeze({ cpuCount: 8, load: 0.5, memory: Object.freeze({ available: 64 * GIB, total: 64 * GIB }), disk: Object.freeze({ available: 256 * GIB, total: 512 * GIB }), pressure: Object.freeze({ io: 0, memory: 0, level: 0 }), cgroup: Object.freeze({ cpus: null, memoryMax: null, memoryFree: null }) });

export function makeHeadroomEvaluator({ cwd = process.cwd(), stateRoot, repoKey, limits, env = process.env, deps = {} } = {}) {
  const f = own(deps, 'fs') ?? nativeFs, readResources = own(deps, 'readResources') ?? (own(deps, 'runStage') || own(deps, 'spawnFn') || own(deps, 'ghApi') || own(deps, 'ghGraphql') ? (async () => HEALTHY_MOCK_RESOURCES) : undefined), worktreeRoot = own(deps, 'worktreeRoot') ?? defaultWorktreeRoot(cwd, env, f);
  return (state = {}) => {
    const regPaths = repoKey ? readActiveWorkers({ stateRoot, repoKey, env, fs: f, isPidAlive: own(deps, 'isPidAlive') }).map(w => own(w, 'worktreePath')).filter(Boolean) : [];
    const activePaths = [...new Set([...(Array.isArray(own(state, 'activePaths')) ? own(state, 'activePaths') : []), ...regPaths])];
    return evaluateMachineHeadroom({ cwd, worktreeRoot, allowPrune: own(state, 'allowPrune') !== false, limits, activeWorkers: own(state, 'activeWorkers') ?? 0, activePaths, quotaBackoffUntilMs: own(state, 'quotaBackoffUntilMs') ?? 0, now: own(deps, 'now'), readResources, pruneStale: own(deps, 'pruneStale'), gitExec: own(deps, 'gitExec'), env, fs: f });
  };
}

export async function computeStatusCapacity({ cwd = process.cwd(), stateRoot, repoKey, baseRef, cfg, runner, env = process.env, deps = {} } = {}) {
  const f = own(deps, 'fs') ?? nativeFs, limits = resolveLimitsForRepo({ cwd, baseRef, cfg, runner, env, deps }), workers = readActiveWorkers({ stateRoot, repoKey, env, fs: f, isPidAlive: own(deps, 'isPidAlive') }), worktreeRoot = own(deps, 'worktreeRoot') ?? defaultWorktreeRoot(cwd, env, f);
  const hr = await evaluateMachineHeadroom({ cwd, worktreeRoot, allowPrune: false, limits, activeWorkers: workers.length, activePaths: workers.map(w => own(w, 'worktreePath')).filter(Boolean), now: own(deps, 'now'), readResources: own(deps, 'readResources'), gitExec: own(deps, 'gitExec'), env, fs: f });
  return { limits, activeWorkers: workers, ...hr };
}

function defaultIsPidAlive(pid) {
  if (!posInt(pid)) return false;
  try { process.kill(pid, 0); return true; } catch (e) { return own(e, 'code') === 'EPERM'; }
}

function workerRegistryPath({ stateRoot, repoKey, env }) {
  if (typeof repoKey !== 'string' || !repoKey.trim() || hasCtrl(repoKey)) fail('repoKey must be a non-empty control-free string', 'invalid_repo_key');
  if (stateRoot !== undefined && (typeof stateRoot !== 'string' || !stateRoot.trim() || hasCtrl(stateRoot))) fail('stateRoot must be a non-empty control-free path', 'invalid_state_root');
  const dir = join(stateRoot !== undefined ? resolve(stateRoot) : autopilotStateRoot({ env }), 'workers');
  return { dir, file: join(dir, `${shortHash(repoKey.trim().toLowerCase())}.json`) };
}

export function readActiveWorkers({ stateRoot, repoKey, env, fs = nativeFs, isPidAlive = defaultIsPidAlive } = {}) {
  const { dir, file } = workerRegistryPath({ stateRoot, repoKey, env });
  try { const ds = fs.lstatSync(dir); if (ds.isSymbolicLink() || !ds.isDirectory()) return []; } catch { return []; }
  if (!isPathAtOrInside(file, dir, fs)) return [];
  try { const st = fs.lstatSync(file); if (st.isSymbolicLink() || !st.isFile()) return []; } catch { return []; }
  let raw = '';
  try {
    if (typeof fs.openSync === 'function' && typeof fs.fstatSync === 'function' && typeof fs.closeSync === 'function') {
      const c = fs.constants ?? nativeFs.constants, fd = fs.openSync(file, c.O_RDONLY | (c.O_NOFOLLOW || 0));
      try { if (!fs.fstatSync(fd).isFile()) return []; raw = fs.readFileSync(fd, 'utf8'); } finally { fs.closeSync(fd); }
    } else raw = fs.readFileSync(file, 'utf8');
  } catch { return []; }
  let data = null;
  try { data = JSON.parse(raw); } catch { return []; }
  const list = isPlainObj(data) && Array.isArray(own(data, 'workers')) ? own(data, 'workers') : [], live = [];
  for (let i = 0; i < list.length; i += 1) { const w = own(list, i); if (isPlainObj(w) && posInt(own(w, 'issue')) && posInt(own(w, 'pid')) && isPidAlive(own(w, 'pid'))) live.push(w); }
  return live;
}

function saveActiveWorkers({ stateRoot, repoKey, workers, env, fs = nativeFs }) {
  const { dir, file } = workerRegistryPath({ stateRoot, repoKey, env });
  assertSafePrivateDir(fs, dir, { label: 'Autopilot workers' });
  if (!isPathAtOrInside(file, dir, fs)) fail('Workers registry path escaped state directory', 'unsafe_runtime_dir');
  try { const st = fs.lstatSync(file); if (st.isSymbolicLink() || !st.isFile()) fail('Refusing symlink worker registry', 'symlink_rejected'); } catch (e) { if (own(e, 'code') !== 'ENOENT') throw e; }
  writeAtomicPrivate(fs, file, `${JSON.stringify(JSON.parse(redactJsonLine({ v: 1, workers })), null, 2)}\n`);
  return workers;
}

export function registerActiveWorker({ stateRoot, repoKey, worker, env, fs = nativeFs, isPidAlive = defaultIsPidAlive } = {}) {
  const issue = own(worker, 'issue'), pid = own(worker, 'pid') ?? process.pid;
  if (!posInt(issue)) fail('worker.issue must be a positive safe integer', 'invalid_worker');
  if (!posInt(pid)) fail('worker.pid must be a positive safe integer', 'invalid_worker');
  const rawTouched = own(worker, 'touchedFiles'), touchedFiles = [];
  if (Array.isArray(rawTouched)) for (let i = 0; i < rawTouched.length; i += 1) { const f = own(rawTouched, i); if (typeof f === 'string' && f.trim() && !hasCtrl(f)) touchedFiles.push(f.trim()); }
  const live = readActiveWorkers({ stateRoot, repoKey, env, fs, isPidAlive }).filter(w => own(w, 'issue') !== issue);
  const entry = { issue, pid, startedAt: typeof own(worker, 'startedAt') === 'string' ? own(worker, 'startedAt') : new Date().toISOString(), worktreePath: typeof own(worker, 'worktreePath') === 'string' ? own(worker, 'worktreePath') : null, touchedFiles };
  return saveActiveWorkers({ stateRoot, repoKey, workers: [...live, entry], env, fs });
}

export function unregisterActiveWorker({ stateRoot, repoKey, issue, pid, env, fs = nativeFs, isPidAlive = defaultIsPidAlive } = {}) {
  const live = readActiveWorkers({ stateRoot, repoKey, env, fs, isPidAlive }).filter(w => own(w, 'issue') !== issue || (pid !== undefined && own(w, 'pid') !== pid));
  return saveActiveWorkers({ stateRoot, repoKey, workers: live, env, fs });
}

export function extractTouchedFiles(classification, beef = null) {
  const out = [];
  for (const src of [classification, beef]) { const raw = isPlainObj(src) ? own(src, 'touched_files') : null; if (Array.isArray(raw)) for (let i = 0; i < raw.length; i += 1) { const s = own(raw, i); if (typeof s === 'string' && s.trim() && !hasCtrl(s)) out.push(s.trim()); } }
  return [...new Set(out)];
}

function normalizePathAndStem(raw) {
  if (typeof raw !== 'string') return null;
  const norm = raw.trim().replaceAll('\\', '/').replace(/\/+/g, '/').replace(/^(?:\.\/|\/)+/, '').toLowerCase();
  if (!norm) return null;
  let stem = null;
  if (norm.startsWith('prompts/') && norm.endsWith('.prompt.md')) stem = norm.slice(8, -10);
  else if (/^(?:src|lib|app)\//.test(norm)) stem = norm.replace(/^(?:src|lib|app)\//, '').replace(/\.[^/.]+$/, '');
  return { norm, stem };
}

function densePaths(arr) {
  const out = [];
  if (Array.isArray(arr)) for (let i = 0; i < arr.length; i += 1) { const e = normalizePathAndStem(own(arr, i)); if (e) out.push(e); }
  return out;
}

export function hasFileConflict(candidateFiles, activeWorkers = []) {
  const active = [];
  if (Array.isArray(activeWorkers)) {
    for (let i = 0; i < activeWorkers.length; i += 1) {
      const w = own(activeWorkers, i);
      if (isPlainObj(w)) active.push(w);
    }
  }
  if (active.length === 0) return { conflict: false, reason: null, matched: [], conflictingIssue: null };
  const candEntries = densePaths(candidateFiles);
  if (candEntries.length === 0) return { conflict: true, reason: 'unknown-scope-while-active', matched: [], conflictingIssue: own(active[0], 'issue') ?? null };
  const candPaths = new Set(candEntries.map(e => e.norm)), candStems = new Set(candEntries.map(e => e.stem).filter(Boolean));
  for (const w of active) {
    const wFiles = densePaths(own(w, 'touchedFiles'));
    if (wFiles.length === 0) return { conflict: true, reason: 'active-worker-unknown-scope', matched: [], conflictingIssue: own(w, 'issue') ?? null };
    const matched = [];
    for (const wf of wFiles) {
      if (candPaths.has(wf.norm) || (wf.stem && candStems.has(wf.stem))) matched.push(wf.norm);
    }
    if (matched.length > 0) return { conflict: true, reason: 'overlapping-files', matched: [...new Set(matched)], conflictingIssue: own(w, 'issue') ?? null };
  }
  return { conflict: false, reason: null, matched: [], conflictingIssue: null };
}

export async function runParallelPool({ items = [], limits, evaluateHeadroom, deferConflicts = true, initialQuotaBackoffUntilMs = 0, initialQuotaBackoffs = 0, onConflictSkip, onThrottle, workerFn, now = Date.now } = {}) {
  const queue = [...items], active = new Map(), completedScopes = [], results = [], deferred = [], throttled = [], notified = new Set();
  let quotaBackoffUntilMs = Number.isFinite(initialQuotaBackoffUntilMs) ? initialQuotaBackoffUntilMs : 0;
  let quotaBackoffs = Number.isSafeInteger(initialQuotaBackoffs) && initialQuotaBackoffs >= 0 ? initialQuotaBackoffs : 0;
  let finalHeadroom = null;
  const resolveNow = () => (typeof now === 'function' ? now() : now);

  while (queue.length > 0 || active.size > 0) {
    while (queue.length > 0) {
      const activeList = [...active.values()].map(a => a.meta), scopeList = deferConflicts ? [...activeList, ...completedScopes] : activeList;
      const activePaths = activeList.map(m => m.worktreePath).filter(Boolean);
      const hr = await evaluateHeadroom({ activeWorkers: active.size, activePaths, quotaBackoffUntilMs, limits });
      finalHeadroom = hr;
      if (!hr.canSpawn) { if (active.size === 0) for (const rem of queue.splice(0)) { throttled.push({ item: rem, reasons: hr.reasons }); onThrottle?.(rem, hr); } break; }
      const nextIdx = queue.findIndex(it => !hasFileConflict(own(it, 'touchedFiles') ?? [], scopeList).conflict);
      if (nextIdx < 0) {
        if (deferConflicts) for (const rem of queue.splice(0)) { const c = hasFileConflict(own(rem, 'touchedFiles') ?? [], scopeList); deferred.push({ item: rem, conflict: c }); onConflictSkip?.(rem, c); }
        else if (active.size === 0) { const rem = queue.shift(), c = hasFileConflict(own(rem, 'touchedFiles') ?? [], scopeList); deferred.push({ item: rem, conflict: c }); onConflictSkip?.(rem, c); }
        else for (const rem of queue) { if (notified.has(rem)) continue; const c = hasFileConflict(own(rem, 'touchedFiles') ?? [], scopeList); if (c.conflict) { notified.add(rem); onConflictSkip?.(rem, c); } }
        break;
      }
      const [item] = queue.splice(nextIdx, 1), key = Symbol('job');
      const meta = { issue: own(item, 'issue') ?? null, touchedFiles: own(item, 'touchedFiles') ?? [], worktreePath: own(item, 'worktreePath') ?? null };
      const setWorktreePath = p => { if (typeof p === 'string' && p) meta.worktreePath = p; };
      let started;
      try { started = Promise.resolve(workerFn(item, { headroom: hr, setWorktreePath })); } catch (err) { started = Promise.reject(err); }
      const p = started.then(res => ({ key, item, meta, res, err: null }), err => ({ key, item, meta, res: null, err }));
      active.set(key, { promise: p, meta });
    }
    if (active.size === 0) break;
    const done = await Promise.race([...active.values()].map(a => a.promise));
    active.delete(done.key);
    if (deferConflicts) completedScopes.push(done.meta);
    if (done.res?.outage === true || done.res?.status === 'parked' || done.res?.json?.status === 'parked' || Boolean(done.res?.json?.outage)) {
      quotaBackoffs += 1;
      if (limits?.quotaBackoffMs > 0) quotaBackoffUntilMs = resolveNow() + limits.quotaBackoffMs;
    }
    results.push({ item: done.item, result: done.res, error: done.err });
  }
  return { results, deferred, throttled, quotaBackoffs, finalHeadroom };
}

export async function executeParallelTick({ eligible = [], classifyEntry, processCandidate, limits, evalHr, repoFullName, effectiveMode, log, now = Date.now, triaged: triagedOut = null } = {}) {
  const resolveNow = () => (typeof now === 'function' ? now() : now);
  if (!Array.isArray(eligible) || eligible.length === 0) {
    return { exitCode: 0, message: `Idle: no eligible unblocked issue for ${repoFullName}.`, json: { ok: true, subcommand: 'tick', status: 'idle', mode: effectiveMode } };
  }
  const readyItems = [], otherItems = [];
  let preflightOutage = false;
  for (const entry of eligible) {
    const clsRes = await classifyEntry(entry);
    entry.preClsRes = clsRes;
    entry.touchedFiles = extractTouchedFiles(clsRes?.json);
    const cls = isPlainObj(clsRes?.json) ? own(clsRes.json, 'class') : null;
    if (clsRes?.ok && (cls === 'ready' || cls === 'needs-beef')) readyItems.push(entry);
    else { otherItems.push(entry); if (!clsRes?.ok && clsRes?.failure?.bucket === 'outage') { preflightOutage = true; break; } }
  }
  const otherOutcomes = [];
  let lastOtherReply = null;
  for (const entry of otherItems) {
    const r = await processCandidate(entry);
    lastOtherReply = r;
    if (entry._triageItem) triagedOut?.push(entry._triageItem);
    if (r?.json) otherOutcomes.push(r.json);
    else if (r) otherOutcomes.push({ ok: r.exitCode === 0, issue: own(entry, 'issue') });
  }
  if (readyItems.length === 0) {
    if (otherItems.length === 1 && lastOtherReply) return { delegate: lastOtherReply };
    const allFailed = otherOutcomes.length > 0 && otherOutcomes.every(o => o.ok === false);
    const triaged = otherOutcomes.map(o => ({ issue: own(o, 'issue') ?? null, status: own(o, 'status') ?? (o.ok === false ? 'failed' : 'triaged'), ...(own(o, 'reason') ? { reason: own(o, 'reason') } : own(o, 'summary') ? { summary: own(o, 'summary') } : {}) }));
    log?.({ event: 'tick-parallel', mode: effectiveMode, limits, completed: otherOutcomes.length, deferred: 0, throttled: 0, quotaBackoffs: preflightOutage ? 1 : 0 });
    return {
      exitCode: allFailed ? 1 : 0, noReady: true,
      message: `Triaged ${otherOutcomes.length} issue(s); no ready issue found.`,
      json: { ok: !allFailed, subcommand: 'tick', parallel: true, status: 'triaged-batch', mode: effectiveMode, limits, results: otherOutcomes, triaged, deferred: [], throttled: [], quotaBackoffs: preflightOutage ? 1 : 0 },
    };
  }
  if (readyItems.length === 1 && !preflightOutage) return { delegate: await processCandidate(readyItems[0]) };
  const initialQuotaBackoffUntilMs = preflightOutage && limits?.quotaBackoffMs > 0 ? resolveNow() + limits.quotaBackoffMs : 0;
  const pool = await runParallelPool({
    items: readyItems, limits, evaluateHeadroom: evalHr, deferConflicts: true,
    initialQuotaBackoffUntilMs, initialQuotaBackoffs: preflightOutage ? 1 : 0,
    workerFn: (item, ctx) => processCandidate({ ...item, parallelMode: true }, ctx), now,
  });
  const outcomes = [...otherOutcomes, ...pool.results.map(r => r.result?.json ?? { ok: false, issue: own(r.item, 'issue'), error: r.error?.message || 'worker_failed' })];
  const deferred = pool.deferred.map(d => ({ issue: own(d.item, 'issue'), reason: d.conflict.reason, conflictingIssue: d.conflict.conflictingIssue, matched: d.conflict.matched }));
  const throttled = pool.throttled.map(t => ({ issue: own(t.item, 'issue'), reasons: t.reasons }));
  log?.({ event: 'tick-parallel', mode: effectiveMode, limits, completed: outcomes.length, deferred: deferred.length, throttled: throttled.length, quotaBackoffs: pool.quotaBackoffs });
  const allFailed = outcomes.length > 0 && outcomes.every(o => o.ok === false);
  return { exitCode: allFailed ? 1 : 0, message: `Parallel tick (${repoFullName}): processed ${outcomes.length} issue(s), deferred ${deferred.length}, throttled ${throttled.length}.`, json: { ok: !allFailed, subcommand: 'tick', parallel: true, mode: effectiveMode, limits, capacity: pool.finalHeadroom, results: outcomes, deferred, throttled, quotaBackoffs: pool.quotaBackoffs } };
}

const ownItems = a => { const out = []; for (let i = 0; i < a.length; i += 1) out.push(own(a, i)); return out; };
export function extractOpenPrIssues(pulls, gql, repoFull) {
  const s = new Set(), lo = String(repoFull ?? '').toLowerCase(), add = n => { if (posInt(n)) s.add(n); };
  const scanRefs = arr => { if (!Array.isArray(arr)) return; for (const x of ownItems(arr)) { if (isPlainObj(x)) { const rObj = own(x, 'repository'); if (rObj !== undefined && String(own(rObj, 'nameWithOwner') ?? '').toLowerCase() !== lo) continue; add(own(x, 'number')); } else add(x); } };
  for (const p of Array.isArray(pulls) ? ownItems(pulls) : []) {
    if (!isPlainObj(p) || String(own(p, 'state') ?? 'open').toLowerCase() !== 'open' || own(p, 'merged') === true || own(p, 'merged_at') != null) continue;
    const title = String(own(p, 'title') ?? ''), text = `${title}\n${String(own(p, 'body') ?? '')}`, ref = String(own(own(p, 'head'), 'ref') ?? '');
    for (const m of text.matchAll(/\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s*:?\s*(?:#([1-9]\d*)|([A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+)#([1-9]\d*)|https?:\/\/github\.com\/([A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+)\/issues\/([1-9]\d*))\b/gi)) {
      if (m[1]) add(Number(m[1])); else if (m[2] && m[3] && m[2].toLowerCase() === lo) add(Number(m[3])); else if (m[4] && m[5] && m[4].toLowerCase() === lo) add(Number(m[5]));
    }
    const tm = /^(?:Fix|Feat|Docs|Chore)\s+#([1-9]\d*)\b/i.exec(title.trim()); if (tm) add(Number(tm[1]));
    const bm = /(?:^|[/-])issue-([1-9]\d*)(?:$|[/-])/i.exec(ref); if (bm) add(Number(bm[1]));
    scanRefs(own(own(p, 'closingIssuesReferences'), 'nodes') ?? own(p, 'closing_issues'));
  }
  const gNodes = own(own(own(own(gql, 'data'), 'repository'), 'pullRequests'), 'nodes');
  if (Array.isArray(gNodes)) for (const n of ownItems(gNodes)) if (isPlainObj(n)) scanRefs(own(own(n, 'closingIssuesReferences'), 'nodes'));
  return s;
}
export function selectTickCandidates({ openIssues = [], openPulls = null, gqlPulls = null, repoFullName = '', cfg = {}, ledgerRows = [], hasLbl } = {}) {
  const latestCluster = [...ledgerRows].reverse().find(e => own(e, 'event') === 'cluster' && Array.isArray(own(e, 'bundles')));
  const plannerRank = new Map(), quietSkips = new Map(), cfgLbl = String(cfg.label ?? '').toLowerCase(), exclSet = new Set((cfg.exclude_labels ?? []).map(s => s.toLowerCase()));
  if (latestCluster) {
    for (const x of Array.isArray(own(latestCluster, 'independent')) ? ownItems(own(latestCluster, 'independent')) : []) { const n = isPlainObj(x) ? own(x, 'issue') : x; if (posInt(n) && !plannerRank.has(n)) plannerRank.set(n, plannerRank.size); }
    for (const b of Array.isArray(own(latestCluster, 'bundles')) ? ownItems(own(latestCluster, 'bundles')) : []) { const p = isPlainObj(b) ? own(b, 'parent') : null; if (posInt(p) && !plannerRank.has(p)) plannerRank.set(p, plannerRank.size); }
  }
  for (const e of ledgerRows) { const n = own(e, 'event') === 'tick' ? own(e, 'issue') : null; if (!posInt(n)) continue; if (own(e, 'status') === 'out-of-scope') quietSkips.set(n, { updatedAt: String(own(e, 'issueUpdatedAt') ?? ''), hadLabel: own(e, 'hadLabel') === true }); else quietSkips.delete(n); }
  const openPrSet = extractOpenPrIssues(openPulls, gqlPulls, repoFullName);
  const candidates = openIssues.filter(it => {
    const n = own(it, 'number'), sk = quietSkips.get(n), hasCfg = hasLbl(it, cfgLbl);
    if (hasLbl(it, 'pdd:working') || openPrSet.has(n) || (cfg.require_label && !hasCfg)) return false;
    if (exclSet.size && Array.isArray(own(it, 'labels')) && ownItems(own(it, 'labels')).some(l => exclSet.has(String(typeof l === 'string' ? l : own(l, 'name') ?? '').toLowerCase()))) return false;
    return !(sk && String(own(it, 'updated_at') ?? '') === sk.updatedAt && !(hasCfg && !sk.hadLabel));
  }).sort((a, b) => (Number(hasLbl(b, cfgLbl)) - Number(hasLbl(a, cfgLbl))) || ((plannerRank.get(own(a, 'number')) ?? plannerRank.size) - (plannerRank.get(own(b, 'number')) ?? plannerRank.size)));
  return { candidates, latestCluster };
}

export async function executeTickBatch({ candidates = [], reqIssue = null, dryRun = false, maxTriage = 10, limits, nextEligible, classifyEntry, processCandidate, shepherdOpenPr, evalHr, repoFullName, effectiveMode, log, makeReply, asJson, now = Date.now, triaged = [] } = {}) {
  if (reqIssue === null && !dryRun && limits.maxParallel > 1) {
    const wantMax = maxTriage, eligible = [];
    for (const cand of candidates) { const r = await nextEligible(cand); if (r.entry) eligible.push(r.entry); if (eligible.length >= wantMax) break; }
    if (eligible.length >= 2) {
      const pt = await executeParallelTick({ eligible, classifyEntry, processCandidate, limits, evalHr, repoFullName, effectiveMode, log, now, triaged });
      if (pt.noReady || (pt.delegate && eligible[0]?._triageItem)) { const prReply = await shepherdOpenPr(); if (prReply) return prReply; }
      return pt.delegate ?? makeReply(pt.exitCode, pt.message, pt.json, asJson);
    }
    if (eligible.length === 1) { const r = await processCandidate(eligible[0]); if (eligible[0]._triageItem) triaged.push(eligible[0]._triageItem); else if (!eligible[0]._claimSkipped) return r; }
  } else {
    let triagedCount = 0;
    for (const cand of candidates) {
      if (triagedCount >= maxTriage) break;
      const r = await nextEligible(cand); if (!r.entry) { if (r.skip) return r.skip; continue; }
      triagedCount += 1; const res = await processCandidate(r.entry);
      if (r.entry._claimSkipped) { if (reqIssue !== null) return res; continue; }
      if (r.entry._triageItem) { if (reqIssue !== null) return res; triaged.push(r.entry._triageItem); continue; }
      return res;
    }
  }
  const prReply = reqIssue === null ? await shepherdOpenPr() : null;
  if (prReply) return prReply;
  if (triaged.length > 0) return makeReply(0, `Triaged ${triaged.length} issue(s); no ready issue found.`, { ok: true, subcommand: 'tick', ...(dryRun ? { dryRun: true } : {}), mode: effectiveMode, status: 'triaged-batch', triaged }, asJson);
  if (!dryRun) log({ event: 'tick', status: 'idle', mode: effectiveMode });
  return makeReply(0, `Idle: no eligible unblocked issue for ${repoFullName}.`, { ok: true, subcommand: 'tick', status: 'idle', mode: effectiveMode }, asJson);
}
