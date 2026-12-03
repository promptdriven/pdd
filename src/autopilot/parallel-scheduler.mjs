// Prompt: prompts/autopilot/parallel-scheduler.prompt.md

import { execFileSync } from 'node:child_process';
import * as nativeFs from 'node:fs';
import { cpus } from 'node:os';
import { join, resolve, sep } from 'node:path';
import { readMachineResources } from '../machine-resources.mjs';
import { assertSafePrivateDir, isPathAtOrInside, writeAtomicPrivate } from '../shared/atomic-fs.mjs';
import { autopilotStateRoot, shortHash } from '../shared/state-dir.mjs';
import { loadMachineConfig } from './machine-config.mjs';
import { redactJsonLine } from './secret-redaction.mjs';

const GIB = 1024 ** 3;
const PROFILE_NAMES = new Set(['laptop', 'server', 'vm', 'custom']);

export const RESOURCE_PROFILES = Object.freeze({
  laptop: Object.freeze({ maxParallel: 2, minFreeRamGb: 6, minFreeDiskGb: 15, maxCpuLoadRatio: 0.6, minCpuLoadFloor: 2, quotaBackoffMs: 60_000, testMode: 'fast_local', osLowPriority: true }),
  server: Object.freeze({ maxParallel: 6, minFreeRamGb: 4, minFreeDiskGb: 25, maxCpuLoadRatio: 0.85, minCpuLoadFloor: 4, quotaBackoffMs: 60_000, testMode: 'full_local', osLowPriority: false }),
});

const own = (o, k) => (o !== null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const ownItems = a => { const out = []; for (let i = 0; i < a.length; i += 1) out.push(own(a, i)); return out; };
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const posInt = v => Number.isSafeInteger(v) && v > 0;
const fail = (msg, code = 'invalid_flag') => { throw Object.assign(new Error(msg), { code }); };
const round1 = n => Math.round(n * 10) / 10;
const fmtGb = n => `${round1(n).toFixed(1)} GB`;
const readFlag = (flags, ...keys) => { const f = ownOpts(flags); for (const k of keys) { if (own(f, k) !== undefined) return own(f, k); if (own(f, `--${k}`) !== undefined) return own(f, `--${k}`); } return undefined; };

function parseNumOpt(raw, { min, max, integer = false, allowNull = false, name }) {
  if (raw === undefined) return undefined;
  if (raw === null) return allowNull ? null : fail(`Invalid ${name}: null`);
  const n = typeof raw === 'number' ? raw : (typeof raw === 'string' && /^-?(?:0|[1-9]\d*)(?:\.\d+)?$/.test(raw.trim()) ? Number(raw.trim()) : Number.NaN);
  if (!Number.isFinite(n) || (integer && !Number.isSafeInteger(n)) || n < min || n > max) fail(`Invalid ${name}: ${String(raw)}`);
  return n === 0 ? 0 : n;
}

export function defaultWorktreeRoot(cwd = process.cwd(), env = process.env, fs = nativeFs, machineConfig = null) {
  const configured = typeof own(machineConfig, 'worktree_root') === 'string' ? own(machineConfig, 'worktree_root').trim() : '';
  let realRepo = resolve(cwd);
  try { realRepo = fs.realpathSync(cwd); } catch {}
  return join(configured || join(autopilotStateRoot({ env }), 'worktrees'), shortHash(realRepo));
}

export function extractExplicitCliResources(flags = {}) {
  const out = {}, p = readFlag(flags, 'profile'), c = readFlag(flags, 'concurrency', 'maxParallel', 'max-parallel'), r = readFlag(flags, 'minFreeRamGb', 'min-free-ram-gb'), d = readFlag(flags, 'minFreeDiskGb', 'min-free-disk-gb'), cpu = readFlag(flags, 'maxCpuLoad', 'max-cpu-load');
  if (p !== undefined) out.profile = p; if (c !== undefined) out.maxParallel = c; if (r !== undefined) out.minFreeRamGb = r; if (d !== undefined) out.minFreeDiskGb = d; if (cpu !== undefined) out.maxCpuLoad = cpu;
  return out;
}

export function resolveResourceLimits(rawOpts = {}) {
  const opts = ownOpts(rawOpts), cli = ownOpts(opts.cliFlags), mc = isPlainObj(opts.machineConfig) ? opts.machineConfig : null;
  const cfgRes = isPlainObj(opts.configResources) ? opts.configResources : {};
  const rawProf = opts.profile ?? readFlag(cli, 'profile') ?? own(mc, 'profile') ?? own(cfgRes, 'profile') ?? 'laptop';
  const lowProf = String(rawProf).trim().toLowerCase();
  if (!PROFILE_NAMES.has(lowProf)) fail(`Invalid profile "${String(rawProf)}": expected laptop, server, or custom`);
  const profile = lowProf === 'vm' ? 'server' : lowProf;
  const preset = profile === 'server' ? RESOURCE_PROFILES.server : RESOURCE_PROFILES.laptop;
  const hostCpus = posInt(opts.cpuCount) ? opts.cpuCount : Math.max(1, cpus().length || 1);

  // Machine config sets hard ceiling; repo config can only narrow, never relax machine limits.
  const machineParallel = own(mc, 'max_parallel_workers') ?? preset.maxParallel;
  const repoParallel = own(cfgRes, 'max_parallel') ?? opts.workflowMaxConcurrent;
  const cliParallel = readFlag(cli, 'concurrency', 'maxParallel', 'max-parallel');
  const baseParallel = cliParallel !== undefined ? cliParallel : (repoParallel !== undefined ? Math.min(machineParallel, repoParallel) : machineParallel);
  const maxParallel = parseNumOpt(baseParallel, { min: 1, max: 16, integer: true, name: 'maxParallel' });

  const machineRam = own(mc, 'min_free_ram_gb') ?? preset.minFreeRamGb;
  const repoRam = own(cfgRes, 'min_free_ram_gb');
  const cliRam = readFlag(cli, 'minFreeRamGb', 'min-free-ram-gb');
  const minFreeRamGb = parseNumOpt(cliRam ?? (repoRam !== undefined ? Math.max(machineRam, repoRam) : machineRam), { min: 0.25, max: 512, name: 'minFreeRamGb' });

  const machineDisk = own(mc, 'min_free_disk_gb') ?? preset.minFreeDiskGb;
  const repoDisk = own(cfgRes, 'min_free_disk_gb');
  const cliDisk = readFlag(cli, 'minFreeDiskGb', 'min-free-disk-gb');
  const minFreeDiskGb = parseNumOpt(cliDisk ?? (repoDisk !== undefined ? Math.max(machineDisk, repoDisk) : machineDisk), { min: 0.5, max: 4096, name: 'minFreeDiskGb' });

  const cpuRatio = typeof own(mc, 'max_cpu_pct') === 'number' ? own(mc, 'max_cpu_pct') / 100 : preset.maxCpuLoadRatio;
  const defaultCpuLoad = Math.min(256, round1(Math.max(preset.minCpuLoadFloor, hostCpus * cpuRatio)));
  const maxCpuLoad = parseNumOpt(readFlag(cli, 'maxCpuLoad', 'max-cpu-load') ?? own(cfgRes, 'max_cpu_load') ?? defaultCpuLoad, { min: 0.1, max: 256, allowNull: true, name: 'maxCpuLoad' });
  const quotaBackoffMs = parseNumOpt(own(cfgRes, 'quota_backoff_ms') ?? preset.quotaBackoffMs, { min: 0, max: 3_600_000, integer: true, name: 'quotaBackoffMs' });
  const budget = isPlainObj(own(mc, 'budget')) ? own(mc, 'budget') : { mode: 'subscription', daily_usd: profile === 'server' ? 150 : 25, per_issue_usd: profile === 'server' ? 15 : 8 };
  const testMode = own(mc, 'test_mode') ?? preset.testMode;
  const osLowPriority = own(mc, 'os_low_priority') ?? preset.osLowPriority;
  return Object.freeze({ profile, testMode, osLowPriority, maxParallel, minFreeRamGb, minFreeDiskGb, maxCpuLoad, quotaBackoffMs, dailyBudgetUsd: budget.mode === 'api' ? budget.daily_usd : null, budgetMode: budget.mode });
}

export function resolveLimitsForRepo({ cwd: _cwd = process.cwd(), cfg, flags, env = process.env, deps = {} } = {}) {
  const machineConfig = own(deps, 'machineConfig') ?? loadMachineConfig({ env, fs: own(deps, 'fs') }).config;
  return resolveResourceLimits({
    cliFlags: flags,
    machineConfig,
    configResources: own(cfg, 'resources'),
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
  for (const p of Array.isArray(activePaths) ? ownItems(activePaths) : []) { if (typeof p === 'string' && p) { activeSet.add(resolve(p)); try { activeSet.add(fs.realpathSync(p)); } catch {} } }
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
  const probeCwd = typeof opts.worktreeRoot === 'string' && opts.worktreeRoot && f.existsSync(opts.worktreeRoot) ? opts.worktreeRoot : (opts.cwd ?? process.cwd());
  let obs = await readRes({ cwd: probeCwd }, { includeGuard: true }), prunedWorktrees = [];
  const ramBytesOf = o => { const m = own(own(o, 'memory'), 'available'), cg = own(own(o, 'cgroup'), 'memoryFree'); return typeof m === 'number' && typeof cg === 'number' ? Math.min(m, cg) : (typeof m === 'number' ? m : (typeof cg === 'number' ? cg : null)); };
  const diskBytesOf = o => (typeof own(own(o, 'disk'), 'available') === 'number' ? own(own(o, 'disk'), 'available') : null);
  let diskBytes = diskBytesOf(obs);
  if (opts.allowPrune !== false && diskBytes !== null && diskBytes / GIB < limits.minFreeDiskGb && opts.worktreeRoot) {
    const pr = await (opts.pruneStale ?? pruneStaleWorktrees)({ repoRoot: opts.cwd ?? process.cwd(), worktreeRoot: opts.worktreeRoot, activePaths: opts.activePaths ?? [], gitExec: opts.gitExec, env: opts.env, fs: f });
    prunedWorktrees = Array.isArray(pr?.pruned) ? pr.pruned : [];
    if (prunedWorktrees.length > 0) { obs = await readRes({ cwd: probeCwd }, { includeGuard: true }); diskBytes = diskBytesOf(obs); }
  }
  const ramBytes = ramBytesOf(obs), freeRamGb = ramBytes !== null ? round1(ramBytes / GIB) : null, freeDiskGb = diskBytes !== null ? round1(diskBytes / GIB) : null;
  const rawLoad = typeof own(obs, 'load') === 'number' && Number.isFinite(own(obs, 'load')) ? own(obs, 'load') : null, cpuLoad = rawLoad !== null ? round1(rawLoad) : null;
  const pressureLevel = own(own(obs, 'pressure'), 'level') ?? null;

  const reasons = [];
  let effectiveLimit = limits.maxParallel;
  const backoffRemainingMs = Number.isFinite(opts.quotaBackoffUntilMs) ? opts.quotaBackoffUntilMs - nowMs : 0;
  if (backoffRemainingMs > 0) { effectiveLimit = Math.min(effectiveLimit, 1); reasons.push(`quota backoff (${Math.ceil(backoffRemainingMs / 1000)}s)`); }
  if (typeof limits.dailyBudgetUsd === 'number' && typeof opts.dailySpendUsd === 'number' && opts.dailySpendUsd >= limits.dailyBudgetUsd) {
    effectiveLimit = activeWorkers; reasons.push(`daily AI budget reached ($${opts.dailySpendUsd.toFixed(2)} >= $${limits.dailyBudgetUsd.toFixed(2)})`);
  }
  if (ramBytes === null) { effectiveLimit = Math.min(effectiveLimit, 1); reasons.push('free RAM unavailable'); }
  else if (ramBytes / GIB < limits.minFreeRamGb) { effectiveLimit = Math.min(effectiveLimit, activeWorkers); reasons.push(`free RAM ${fmtGb(ramBytes / GIB)} < ${fmtGb(limits.minFreeRamGb)}`); }
  if (diskBytes !== null && diskBytes / GIB < limits.minFreeDiskGb) { effectiveLimit = Math.min(effectiveLimit, activeWorkers); reasons.push(`free disk ${fmtGb(diskBytes / GIB)} < ${fmtGb(limits.minFreeDiskGb)}`); }
  if (limits.maxCpuLoad !== null && rawLoad !== null && rawLoad > limits.maxCpuLoad) { effectiveLimit = Math.min(effectiveLimit, activeWorkers); reasons.push(`CPU load ${cpuLoad} > ${limits.maxCpuLoad}`); }
  if (typeof pressureLevel === 'number' && pressureLevel >= 2) { effectiveLimit = Math.min(effectiveLimit, activeWorkers); reasons.push(`OS memory pressure level ${pressureLevel}`); }

  const allowedNew = Math.max(0, effectiveLimit - activeWorkers), canSpawn = allowedNew > 0;
  const summary = `workers=${activeWorkers}/${limits.maxParallel}${reasons.length ? ` (${reasons.join('; ')})` : ''}`;
  return { canSpawn, effectiveLimit, allowedNew, reasons, live: { freeRamGb, freeDiskGb, cpuLoad, cpuCount: own(obs, 'cpuCount') ?? null, pressureLevel, activeWorkers }, prunedWorktrees, summary };
}

const HEALTHY_MOCK_RESOURCES = Object.freeze({ cpuCount: 8, load: 0.5, memory: Object.freeze({ available: 64 * GIB, total: 64 * GIB }), disk: Object.freeze({ available: 256 * GIB, total: 512 * GIB }), pressure: Object.freeze({ io: 0, memory: 0, level: 0 }), cgroup: Object.freeze({ cpus: null, memoryMax: null, memoryFree: null }) });

export function makeHeadroomEvaluator({ cwd = process.cwd(), stateRoot, repoKey, limits, dailySpendUsd = 0, env = process.env, deps = {} } = {}) {
  const f = own(deps, 'fs') ?? nativeFs, readResources = own(deps, 'readResources') ?? (own(deps, 'runStage') || own(deps, 'spawnFn') || own(deps, 'ghApi') || own(deps, 'ghGraphql') ? (async () => HEALTHY_MOCK_RESOURCES) : undefined);
  const worktreeRoot = own(deps, 'worktreeRoot') ?? defaultWorktreeRoot(cwd, env, f, own(deps, 'machineConfig'));
  return (state = {}) => {
    const regPaths = repoKey ? readActiveWorkers({ stateRoot, repoKey, env, fs: f, isPidAlive: own(deps, 'isPidAlive') }).map(w => own(w, 'worktreePath')).filter(Boolean) : [];
    const activePaths = [...new Set([...(Array.isArray(own(state, 'activePaths')) ? own(state, 'activePaths') : []), ...regPaths])];
    return evaluateMachineHeadroom({ cwd, worktreeRoot, allowPrune: own(state, 'allowPrune') !== false, limits, dailySpendUsd: own(state, 'dailySpendUsd') ?? dailySpendUsd, activeWorkers: own(state, 'activeWorkers') ?? 0, activePaths, quotaBackoffUntilMs: own(state, 'quotaBackoffUntilMs') ?? 0, now: own(deps, 'now'), readResources, pruneStale: own(deps, 'pruneStale'), gitExec: own(deps, 'gitExec'), env, fs: f });
  };
}

export async function computeStatusCapacity({ cwd = process.cwd(), stateRoot, repoKey, cfg, dailySpendUsd = 0, env = process.env, deps = {} } = {}) {
  const f = own(deps, 'fs') ?? nativeFs, limits = resolveLimitsForRepo({ cwd, cfg, env, deps }), workers = readActiveWorkers({ stateRoot, repoKey, env, fs: f, isPidAlive: own(deps, 'isPidAlive') });
  const worktreeRoot = own(deps, 'worktreeRoot') ?? defaultWorktreeRoot(cwd, env, f, own(deps, 'machineConfig'));
  const hr = await evaluateMachineHeadroom({ cwd, worktreeRoot, allowPrune: false, limits, dailySpendUsd, activeWorkers: workers.length, activePaths: workers.map(w => own(w, 'worktreePath')).filter(Boolean), now: own(deps, 'now'), readResources: own(deps, 'readResources'), gitExec: own(deps, 'gitExec'), env, fs: f });
  return { limits, activeWorkers: workers, ...hr };
}

const defaultIsPidAlive = pid => { if (!posInt(pid)) return false; try { process.kill(pid, 0); return true; } catch (e) { return own(e, 'code') === 'EPERM'; } };
function workerRegistryPath({ stateRoot, repoKey, env }) {
  if (typeof repoKey !== 'string' || !repoKey.trim() || hasCtrl(repoKey)) fail('repoKey invalid', 'invalid_repo_key');
  const dir = join(stateRoot !== undefined ? resolve(stateRoot) : autopilotStateRoot({ env }), 'workers');
  return { dir, file: join(dir, `${shortHash(repoKey.trim().toLowerCase())}.json`) };
}

export function readActiveWorkers({ stateRoot, repoKey, env, fs = nativeFs, isPidAlive = defaultIsPidAlive } = {}) {
  const { dir, file } = workerRegistryPath({ stateRoot, repoKey, env });
  try {
    if (fs.lstatSync(dir).isSymbolicLink() || fs.lstatSync(file).isSymbolicLink() || !isPathAtOrInside(file, dir, fs)) return [];
    const data = JSON.parse(fs.readFileSync(file, 'utf8'));
    const list = isPlainObj(data) && Array.isArray(own(data, 'workers')) ? own(data, 'workers') : [];
    return list.filter(w => isPlainObj(w) && posInt(own(w, 'issue')) && posInt(own(w, 'pid')) && isPidAlive(own(w, 'pid')));
  } catch { return []; }
}

function saveActiveWorkers({ stateRoot, repoKey, workers, env, fs = nativeFs }) {
  const { dir, file } = workerRegistryPath({ stateRoot, repoKey, env });
  assertSafePrivateDir(fs, dir, { label: 'Autopilot workers' });
  if (!isPathAtOrInside(file, dir, fs)) fail('Workers path escaped state dir', 'unsafe_runtime_dir');
  writeAtomicPrivate(fs, file, `${JSON.stringify(JSON.parse(redactJsonLine({ v: 1, workers })), null, 2)}\n`);
  return workers;
}

export function registerActiveWorker({ stateRoot, repoKey, worker, env, fs = nativeFs, isPidAlive = defaultIsPidAlive } = {}) {
  const issue = own(worker, 'issue'), pid = own(worker, 'pid') ?? process.pid;
  if (!posInt(issue) || !posInt(pid)) fail('Invalid worker issue/pid', 'invalid_worker');
  const touchedFiles = (Array.isArray(own(worker, 'touchedFiles')) ? ownItems(own(worker, 'touchedFiles')) : []).filter(f => typeof f === 'string' && f.trim() && !hasCtrl(f)).map(f => f.trim());
  const live = readActiveWorkers({ stateRoot, repoKey, env, fs, isPidAlive }).filter(w => own(w, 'issue') !== issue);
  return saveActiveWorkers({ stateRoot, repoKey, workers: [...live, { issue, pid, startedAt: own(worker, 'startedAt') ?? new Date().toISOString(), worktreePath: own(worker, 'worktreePath') ?? null, touchedFiles }], env, fs });
}

export function unregisterActiveWorker({ stateRoot, repoKey, issue, pid, env, fs = nativeFs, isPidAlive = defaultIsPidAlive } = {}) {
  const live = readActiveWorkers({ stateRoot, repoKey, env, fs, isPidAlive }).filter(w => own(w, 'issue') !== issue || (pid !== undefined && own(w, 'pid') !== pid));
  return saveActiveWorkers({ stateRoot, repoKey, workers: live, env, fs });
}

export function extractTouchedFiles(classification, beef = null) {
  const out = [];
  for (const src of [classification, beef]) {
    for (const k of ['touched_files', 'file_fences']) {
      const raw = isPlainObj(src) ? own(src, k) : null;
      if (Array.isArray(raw)) for (const s of ownItems(raw)) if (typeof s === 'string' && s.trim() && !hasCtrl(s)) out.push(s.trim());
    }
  }
  return [...new Set(out)];
}

const normRel = raw => (typeof raw === 'string' ? raw.trim().replaceAll('\\', '/').replace(/\/+/g, '/').replace(/^(?:\.\/|\/)+/, '').toLowerCase() : '');

export function hasFileConflict(candidateFiles, activeWorkers = []) {
  const active = (Array.isArray(activeWorkers) ? ownItems(activeWorkers) : []).filter(isPlainObj);
  if (active.length === 0) return { conflict: false, reason: null, matched: [], conflictingIssue: null };
  const candPaths = new Set((Array.isArray(candidateFiles) ? ownItems(candidateFiles) : []).map(normRel).filter(Boolean));
  if (candPaths.size === 0) return { conflict: true, reason: 'unknown-scope-while-active', matched: [], conflictingIssue: own(active[0], 'issue') ?? null };
  for (const w of active) {
    const wPaths = (Array.isArray(own(w, 'touchedFiles')) ? ownItems(own(w, 'touchedFiles')) : []).map(normRel).filter(Boolean);
    if (wPaths.length === 0) return { conflict: true, reason: 'active-worker-unknown-scope', matched: [], conflictingIssue: own(w, 'issue') ?? null };
    const matched = wPaths.filter(p => candPaths.has(p));
    if (matched.length > 0) return { conflict: true, reason: 'overlapping-files', matched: [...new Set(matched)], conflictingIssue: own(w, 'issue') ?? null };
  }
  return { conflict: false, reason: null, matched: [], conflictingIssue: null };
}

export async function runParallelPool({ items = [], limits, evaluateHeadroom, deferConflicts = true, initialQuotaBackoffUntilMs = 0, initialQuotaBackoffs = 0, onConflictSkip, onThrottle, workerFn, now = Date.now } = {}) {
  const queue = [...items], active = new Map(), completedScopes = [], results = [], deferred = [], throttled = [];
  let quotaBackoffUntilMs = Number.isFinite(initialQuotaBackoffUntilMs) ? initialQuotaBackoffUntilMs : 0;
  let quotaBackoffs = Number.isSafeInteger(initialQuotaBackoffs) && initialQuotaBackoffs >= 0 ? initialQuotaBackoffs : 0, finalHeadroom = null;
  const resolveNow = () => (typeof now === 'function' ? now() : now);

  while (queue.length > 0 || active.size > 0) {
    while (queue.length > 0) {
      const activeList = [...active.values()].map(a => a.meta), scopeList = deferConflicts ? [...activeList, ...completedScopes] : activeList;
      const hr = await evaluateHeadroom({ activeWorkers: active.size, activePaths: activeList.map(m => m.worktreePath).filter(Boolean), quotaBackoffUntilMs, limits });
      finalHeadroom = hr;
      if (!hr.canSpawn) { if (active.size === 0) for (const rem of queue.splice(0)) { throttled.push({ item: rem, reasons: hr.reasons }); onThrottle?.(rem, hr); } break; }
      const nextIdx = queue.findIndex(it => !hasFileConflict(own(it, 'touchedFiles') ?? [], scopeList).conflict);
      if (nextIdx < 0) {
        if (deferConflicts || active.size === 0) for (const rem of queue.splice(0)) { const c = hasFileConflict(own(rem, 'touchedFiles') ?? [], scopeList); deferred.push({ item: rem, conflict: c }); onConflictSkip?.(rem, c); }
        break;
      }
      const [item] = queue.splice(nextIdx, 1), key = Symbol('job');
      const meta = { issue: own(item, 'issue') ?? null, touchedFiles: own(item, 'touchedFiles') ?? [], worktreePath: own(item, 'worktreePath') ?? null };
      const p = Promise.resolve().then(() => workerFn(item, { headroom: hr, setWorktreePath: pt => { if (pt) meta.worktreePath = pt; } })).then(res => ({ key, item, meta, res, err: null }), err => ({ key, item, meta, res: null, err }));
      active.set(key, { promise: p, meta });
    }
    if (active.size === 0) break;
    const done = await Promise.race([...active.values()].map(a => a.promise));
    active.delete(done.key);
    if (deferConflicts) completedScopes.push(done.meta);
    if (done.res?.outage === true || done.res?.status === 'parked' || done.res?.json?.status === 'parked') {
      quotaBackoffs += 1; if (limits?.quotaBackoffMs > 0) quotaBackoffUntilMs = resolveNow() + limits.quotaBackoffMs;
    }
    results.push({ item: done.item, result: done.res, error: done.err });
  }
  return { results, deferred, throttled, quotaBackoffs, finalHeadroom };
}

export function extractOpenPrIssues(pulls, gql, repoFull) {
  const s = new Set(), lo = String(repoFull ?? '').toLowerCase(), add = n => { if (posInt(n)) s.add(n); };
  const scanRefs = arr => { if (!Array.isArray(arr)) return; for (const x of ownItems(arr)) { if (isPlainObj(x)) { const rObj = own(x, 'repository'); if (rObj !== undefined && String(own(rObj, 'nameWithOwner') ?? '').toLowerCase() !== lo) continue; add(own(x, 'number')); } else add(x); } };
  for (const p of Array.isArray(pulls) ? ownItems(pulls) : []) {
    if (!isPlainObj(p) || String(own(p, 'state') ?? 'open').toLowerCase() !== 'open' || own(p, 'merged') === true || own(p, 'merged_at') != null) continue;
    scanRefs(own(own(p, 'closingIssuesReferences'), 'nodes') ?? own(p, 'closing_issues'));
    const bm = /(?:^|[/-])issue-([1-9]\d*)(?:$|[/-])/i.exec(String(own(own(p, 'head'), 'ref') ?? ''));
    if (bm) add(Number(bm[1]));
  }
  const gNodes = own(own(own(own(gql, 'data'), 'repository'), 'pullRequests'), 'nodes');
  if (Array.isArray(gNodes)) for (const n of ownItems(gNodes)) if (isPlainObj(n)) scanRefs(own(own(n, 'closingIssuesReferences'), 'nodes'));
  return s;
}

export function selectTickCandidates({ openIssues = [], openPulls = null, gqlPulls = null, repoFullName = '', cfg = {}, ledgerRows = [], hasLbl, now = Date.now } = {}) {
  const latestCluster = [...ledgerRows].reverse().find(e => own(e, 'event') === 'cluster');
  const plannerRank = new Map(), quietSkips = new Map(), cfgLbl = String(cfg.label ?? '').toLowerCase(), exclSet = new Set((cfg.exclude_labels ?? []).map(s => s.toLowerCase()));
  const nowMs = typeof now === 'function' ? now() : now, bufferMs = (cfg.buffer_minutes ?? 0) * 60_000;
  if (latestCluster) {
    for (const key of ['ready', 'independent', 'group_together', 'bundles']) {
      for (const x of Array.isArray(own(latestCluster, key)) ? ownItems(own(latestCluster, key)) : []) {
        const n = isPlainObj(x) ? (own(x, 'issue') ?? own(x, 'parent')) : x;
        if (posInt(n) && !plannerRank.has(n)) plannerRank.set(n, plannerRank.size);
      }
    }
  }
  for (const e of ledgerRows) {
    const n = own(e, 'event') === 'tick' ? own(e, 'issue') : null; if (!posInt(n)) continue;
    if (own(e, 'status') === 'out-of-scope' || own(e, 'status') === 'out_of_scope') quietSkips.set(n, { updatedAt: String(own(e, 'issueUpdatedAt') ?? ''), hadLabel: own(e, 'hadLabel') === true });
    else quietSkips.delete(n);
  }
  const openPrList = Array.isArray(openPulls) ? openPulls : [];
  if (posInt(cfg.max_open_prs) && openPrList.length >= cfg.max_open_prs) return { candidates: [], latestCluster, cappedByMaxOpenPrs: true };
  const openPrSet = extractOpenPrIssues(openPulls, gqlPulls, repoFullName);
  const candidates = openIssues.filter(it => {
    const n = own(it, 'number'), sk = quietSkips.get(n), hasCfg = hasLbl(it, cfgLbl);
    if (hasLbl(it, 'pdd:working') || openPrSet.has(n) || (cfg.require_label && !hasCfg)) return false;
    if (exclSet.size && Array.isArray(own(it, 'labels')) && ownItems(own(it, 'labels')).some(l => exclSet.has(String(typeof l === 'string' ? l : own(l, 'name') ?? '').toLowerCase()))) return false;
    if (bufferMs > 0) { const created = Date.parse(String(own(it, 'created_at') ?? '')); if (Number.isFinite(created) && nowMs - created < bufferMs) return false; }
    return !(sk && String(own(it, 'updated_at') ?? '') === sk.updatedAt && !(hasCfg && !sk.hadLabel));
  }).sort((a, b) => (Number(hasLbl(b, cfgLbl)) - Number(hasLbl(a, cfgLbl))) || ((plannerRank.get(own(a, 'number')) ?? plannerRank.size) - (plannerRank.get(own(b, 'number')) ?? plannerRank.size)));
  return { candidates, latestCluster, cappedByMaxOpenPrs: false };
}

export async function executeTickBatch({ candidates = [], reqIssue = null, noPr = false, maxTriage = 10, limits, nextEligible, classifyEntry, processCandidate, shepherdOpenPr, evalHr, repoFullName, effectiveMode, log, makeReply, asJson, now = Date.now, triaged = [] } = {}) {
  if (reqIssue === null && limits.maxParallel > 1 && candidates.length >= 2) {
    const eligible = [];
    for (const cand of candidates) { const r = await nextEligible(cand); if (r.entry) eligible.push(r.entry); if (eligible.length >= maxTriage) break; }
    if (eligible.length >= 2) {
      const readyItems = [], otherItems = [];
      for (const entry of eligible) {
        const clsRes = await classifyEntry(entry);
        entry.preClsRes = clsRes;
        entry.touchedFiles = extractTouchedFiles(clsRes?.json);
        const cls = isPlainObj(clsRes?.json) ? String(own(clsRes.json, 'bucket') ?? own(clsRes.json, 'class') ?? '') : '';
        if (clsRes?.ok && (cls === 'ready' || cls === 'needs_beef' || cls === 'needs-beef' || cls === 'group_together')) readyItems.push(entry);
        else otherItems.push(entry);
      }
      const otherOutcomes = [];
      for (const entry of otherItems) {
        const r = await processCandidate(entry);
        if (entry._triageItem) triaged.push(entry._triageItem);
        if (r?.json) otherOutcomes.push(r.json);
      }
      if (readyItems.length >= 2) {
        const pool = await runParallelPool({ items: readyItems, limits, evaluateHeadroom: evalHr, deferConflicts: true, workerFn: (item, ctx) => processCandidate({ ...item, parallelMode: true }, ctx), now });
        const outcomes = [...otherOutcomes, ...pool.results.map(r => r.result?.json ?? { ok: false, issue: own(r.item, 'issue'), error: r.error?.message || 'worker_failed' })];
        log?.({ event: 'tick-parallel', mode: effectiveMode, noPr, completed: outcomes.length, deferred: pool.deferred.length, throttled: pool.throttled.length });
        return makeReply(outcomes.every(o => o.ok === false) ? 1 : 0, `Parallel tick (${repoFullName}): processed ${outcomes.length} issue(s), deferred ${pool.deferred.length}, throttled ${pool.throttled.length}.`, { ok: !outcomes.every(o => o.ok === false), subcommand: 'tick', parallel: true, noPr, mode: effectiveMode, results: outcomes, deferred: pool.deferred.length, throttled: pool.throttled.length }, asJson);
      }
      if (readyItems.length === 1) return await processCandidate(readyItems[0]);
      // readyItems.length === 0: do NOT fall through and double-process otherItems!
      const prReply = await shepherdOpenPr();
      if (prReply) return prReply;
      const allFailed = otherOutcomes.length > 0 && otherOutcomes.every(o => o.ok === false);
      log?.({ event: 'tick-parallel', mode: effectiveMode, noPr, completed: otherOutcomes.length, deferred: 0, throttled: 0 });
      return makeReply(allFailed ? 1 : 0, `Triaged ${otherOutcomes.length} issue(s); no ready issue found.`, { ok: !allFailed, subcommand: 'tick', parallel: true, noPr, mode: effectiveMode, status: 'triaged-batch', results: otherOutcomes, triaged }, asJson);
    }
  }
  let count = 0;
  for (const cand of candidates) {
    if (count >= maxTriage) break;
    const r = await nextEligible(cand);
    if (!r.entry) { if (r.skip) return r.skip; continue; }
    count += 1;
    const res = await processCandidate(r.entry);
    if (r.entry._triageItem) { if (reqIssue !== null) return res; triaged.push(r.entry._triageItem); continue; }
    return res;
  }
  const prReply = reqIssue === null ? await shepherdOpenPr() : null;
  if (prReply) return prReply;
  if (triaged.length > 0) return makeReply(0, `Triaged ${triaged.length} issue(s); no ready issue found.`, { ok: true, subcommand: 'tick', noPr, mode: effectiveMode, status: 'triaged-batch', triaged }, asJson);
  log?.({ event: 'tick', status: 'idle', mode: effectiveMode, noPr });
  return makeReply(0, `Idle: no eligible unblocked issue for ${repoFullName}.`, { ok: true, subcommand: 'tick', status: 'idle', mode: effectiveMode, noPr }, asJson);
}
