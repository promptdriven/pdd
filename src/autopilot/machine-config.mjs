// Prompt: prompts/autopilot/machine-config.prompt.md

import { execFileSync } from 'node:child_process';
import * as nativeFs from 'node:fs';
import { homedir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { createInterface } from 'node:readline/promises';
import { readMachineResources } from '../machine-resources.mjs';
import { assertSafePrivateDir, readJsonObjectQuiet, writeAtomicPrivate } from '../shared/atomic-fs.mjs';
import { redactOutbound } from './secret-redaction.mjs';

export const MACHINE_PROFILES = Object.freeze({
  laptop: Object.freeze({
    profile: 'laptop',
    test_mode: 'fast_local',
    max_parallel_workers: 2,
    check_interval_minutes: 15,
    min_free_ram_gb: 6,
    min_free_disk_gb: 15,
    max_cpu_pct: 60,
    os_low_priority: true,
    daily_ai_budget_usd: 25,
    per_issue_budget_usd: 8,
  }),
  server: Object.freeze({
    profile: 'server',
    test_mode: 'full_local',
    max_parallel_workers: 6,
    check_interval_minutes: 5,
    min_free_ram_gb: 4,
    min_free_disk_gb: 25,
    max_cpu_pct: 85,
    os_low_priority: false,
    daily_ai_budget_usd: 150,
    per_issue_budget_usd: 15,
  }),
});

const KNOWN_CLIS = Object.freeze([
  { name: 'claude', family: 'anthropic', authFiles: ['.claude/.credentials.json'], jsonAuthFiles: [{ path: '.claude.json', keys: ['oauthAccount', 'primaryApiKey'] }], envKeys: ['ANTHROPIC_API_KEY'], defaultModel: '', efforts: ['low', 'medium', 'high'] },
  { name: 'codex', family: 'openai', authFiles: ['.codex/auth.json'], envKeys: ['OPENAI_API_KEY'], defaultModel: '', efforts: ['low', 'medium', 'high', 'xhigh'] },
  { name: 'agy', family: 'google', authFiles: ['.gemini/antigravity-cli/antigravity-oauth-token', '.gemini/antigravity-cli/auth.json', '.gemini/antigravity-cli/oauth_creds.json', '.config/antigravity/credentials.json', ...(process.platform === 'darwin' ? ['.gemini/antigravity-cli/jetski_state.pbtxt'] : [])], envKeys: ['GEMINI_API_KEY', 'GOOGLE_API_KEY'], defaultModel: '', efforts: ['low', 'medium', 'high', 'xhigh'] },
  { name: 'gemini', family: 'google', authFiles: ['.gemini/oauth_creds.json'], envKeys: ['GEMINI_API_KEY', 'GOOGLE_API_KEY'], defaultModel: '', efforts: ['low', 'medium', 'high'] },
]);

const ROLE_NAMES = Object.freeze(['intake', 'builder', 'reviewer', 'fast']);
const EFFORTS = new Set(['', 'low', 'medium', 'high', 'xhigh']);
const own = (o, k) => (o != null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const fail = msg => { throw Object.assign(new Error(msg), { code: 'invalid_machine_config' }); };
const deepFreeze = v => { if (v && typeof v === 'object') { Object.freeze(v); Object.values(v).forEach(deepFreeze); } return v; };

export function resolveMachineConfigPath({ env = process.env, home } = {}) {
  const override = own(env, 'PDD_MACHINE_CONFIG');
  if (typeof override === 'string' && override.trim() && !hasCtrl(override)) return resolve(override.trim());
  const xdg = own(env, 'XDG_CONFIG_HOME');
  const baseHome = home || own(env, 'HOME') || homedir();
  const cfgBase = typeof xdg === 'string' && xdg.trim() && !hasCtrl(xdg) ? resolve(xdg.trim()) : join(resolve(baseHome), '.config');
  return join(cfgBase, 'pdd', 'machine.json');
}

export function detectInstalledClis({ env = process.env, fs = nativeFs, home } = {}) {
  const pathDirs = String(own(env, 'PATH') ?? '').split(process.platform === 'win32' ? ';' : ':').filter(Boolean);
  const baseHome = home || own(env, 'HOME') || homedir();
  const xOk = (fs.constants ?? nativeFs.constants).X_OK;
  const findBin = name => {
    for (const dir of pathDirs) {
      const p = join(dir, name);
      try { fs.accessSync(p, xOk); if (fs.statSync(p).isFile()) return p; } catch {}
    }
    return null;
  };
  const detected = [], byName = {};
  for (const spec of KNOWN_CLIS) {
    const binPath = findBin(spec.name);
    if (!binPath) continue;
    const hasAuthFile = spec.authFiles.some(rel => {
      try { const st = fs.statSync(join(baseHome, rel)); return st.isFile() && st.size > 0; } catch { return false; }
    });
    const hasJsonAuth = (spec.jsonAuthFiles ?? []).some(({ path: rel, keys }) => {
      try {
        const obj = JSON.parse(fs.readFileSync(join(baseHome, rel), 'utf8'));
        return isPlainObj(obj) && keys.some(k => Boolean(own(obj, k)));
      } catch { return false; }
    });
    const hasEnvKey = (spec.envKeys ?? []).some(k => typeof own(env, k) === 'string' && own(env, k).trim().length > 0);
    const loggedInHint = hasAuthFile || hasJsonAuth || hasEnvKey;
    const entry = { name: spec.name, family: spec.family, binPath, loggedInHint };
    detected.push(entry);
    byName[spec.name] = entry;
  }
  return { detected, byName };
}

function defaultRolesFromClis(detectedClis = []) {
  const authed = detectedClis.filter(c => c.loggedInHint);
  const pool = authed.length > 0 ? authed : detectedClis;
  const primary = pool[0]?.name ?? 'claude';
  const primaryFam = pool[0]?.family ?? 'anthropic';
  const cross = pool.find(c => c.family !== primaryFam)?.name ?? primary;
  const fast = pool.find(c => c.name === 'gemini' || c.name === 'claude')?.name ?? primary;
  return {
    intake: { cli: primary, model: '', effort: 'high' },
    builder: { cli: primary, model: '', effort: 'medium' },
    reviewer: { cli: cross, model: '', effort: 'high' },
    fast: { cli: fast, model: '', effort: 'low' },
  };
}

export function defaultMachineConfig({ profile = 'laptop', detectedClis = [], env = process.env } = {}) {
  const norm = String(profile ?? 'laptop').trim().toLowerCase() === 'vm' ? 'server' : String(profile ?? 'laptop').trim().toLowerCase();
  const preset = norm === 'server' ? MACHINE_PROFILES.server : MACHINE_PROFILES.laptop;
  return validateMachineConfig({
    v: 1,
    profile: norm === 'custom' ? 'custom' : preset.profile,
    test_mode: preset.test_mode,
    max_parallel_workers: preset.max_parallel_workers,
    check_interval_minutes: preset.check_interval_minutes,
    min_free_ram_gb: preset.min_free_ram_gb,
    min_free_disk_gb: preset.min_free_disk_gb,
    max_cpu_pct: preset.max_cpu_pct,
    os_low_priority: preset.os_low_priority,
    worktree_root: own(env, 'PDD_WORKTREE_ROOT') || '',
    allow_reset_credits: false,
    budget: {
      mode: 'subscription',
      daily_usd: preset.daily_ai_budget_usd,
      per_issue_usd: preset.per_issue_budget_usd,
      cooldown_minutes: 15,
    },
    roles: defaultRolesFromClis(detectedClis),
    metrics: { timezone: '', day_start: '', window: '' },
  });
}

function reqRange(v, lo, hi, name, int = false) {
  if (typeof v !== 'number' || !Number.isFinite(v) || (int && !Number.isSafeInteger(v)) || v < lo || v > hi) fail(`${name} must be ${int ? 'integer' : 'number'} ${lo}..${hi}`);
  return v === 0 ? 0 : v;
}

export function validateMachineConfig(raw) {
  if (!isPlainObj(raw)) fail('machine.json must be a JSON object');
  if (own(raw, 'allow_reset_credits') === true) fail('allow_reset_credits is permanently locked to false');
  const rawProf = String(own(raw, 'profile') ?? 'laptop').trim().toLowerCase();
  const profile = rawProf === 'vm' ? 'server' : rawProf;
  if (!['laptop', 'server', 'custom'].includes(profile)) fail(`Invalid machine profile "${rawProf}" (expected laptop, server, or custom)`);
  const base = profile === 'server' ? MACHINE_PROFILES.server : MACHINE_PROFILES.laptop;
  const testMode = String(own(raw, 'test_mode') ?? base.test_mode).trim();
  if (testMode !== 'fast_local' && testMode !== 'full_local') fail('test_mode must be "fast_local" or "full_local"');
  const wtRoot = own(raw, 'worktree_root') ?? '';
  if (typeof wtRoot !== 'string' || hasCtrl(wtRoot)) fail('worktree_root must be a control-free string');
  const rawBudget = isPlainObj(own(raw, 'budget')) ? own(raw, 'budget') : {};
  const bMode = String(own(rawBudget, 'mode') ?? 'subscription').trim().toLowerCase();
  if (bMode !== 'subscription' && bMode !== 'api') fail('budget.mode must be "subscription" or "api"');
  const budget = {
    mode: bMode,
    daily_usd: reqRange(own(rawBudget, 'daily_usd') ?? own(raw, 'daily_ai_budget_usd') ?? base.daily_ai_budget_usd, 1, 5000, 'budget.daily_usd'),
    per_issue_usd: reqRange(own(rawBudget, 'per_issue_usd') ?? own(raw, 'per_issue_budget_usd') ?? base.per_issue_budget_usd, 0.5, 500, 'budget.per_issue_usd'),
    cooldown_minutes: reqRange(own(rawBudget, 'cooldown_minutes') ?? 15, 0, 1440, 'budget.cooldown_minutes', true),
  };
  const rawRoles = isPlainObj(own(raw, 'roles')) ? own(raw, 'roles') : {};
  const defRoles = defaultRolesFromClis();
  const roles = {};
  for (const rName of ROLE_NAMES) {
    const entry = isPlainObj(own(rawRoles, rName)) ? own(rawRoles, rName) : defRoles[rName];
    const cli = String(own(entry, 'cli') ?? defRoles[rName].cli).trim();
    const model = String(own(entry, 'model') ?? '').trim();
    const effort = String(own(entry, 'effort') ?? defRoles[rName].effort).trim().toLowerCase();
    if (!cli || hasCtrl(cli) || /\s/.test(cli)) fail(`roles.${rName}.cli is invalid`);
    if (hasCtrl(model) || /\s/.test(model) || model.startsWith('-')) fail(`roles.${rName}.model is invalid`);
    if (!EFFORTS.has(effort)) fail(`roles.${rName}.effort must be low, medium, high, xhigh, or empty`);
    roles[rName] = { cli, model, effort };
  }
  const rawMet = isPlainObj(own(raw, 'metrics')) ? own(raw, 'metrics') : {};
  const metrics = {
    timezone: String(own(rawMet, 'timezone') ?? '').trim(),
    day_start: String(own(rawMet, 'day_start') ?? '').trim(),
    window: String(own(rawMet, 'window') ?? '').trim(),
  };
  return deepFreeze({
    v: 1,
    profile,
    test_mode: testMode,
    max_parallel_workers: reqRange(own(raw, 'max_parallel_workers') ?? base.max_parallel_workers, 1, 16, 'max_parallel_workers', true),
    check_interval_minutes: reqRange(own(raw, 'check_interval_minutes') ?? base.check_interval_minutes, 1, 1440, 'check_interval_minutes', true),
    min_free_ram_gb: reqRange(own(raw, 'min_free_ram_gb') ?? base.min_free_ram_gb, 0.25, 512, 'min_free_ram_gb'),
    min_free_disk_gb: reqRange(own(raw, 'min_free_disk_gb') ?? base.min_free_disk_gb, 0.5, 4096, 'min_free_disk_gb'),
    max_cpu_pct: reqRange(own(raw, 'max_cpu_pct') ?? base.max_cpu_pct, 10, 100, 'max_cpu_pct'),
    os_low_priority: Boolean(own(raw, 'os_low_priority') ?? base.os_low_priority),
    worktree_root: wtRoot.trim(),
    allow_reset_credits: false,
    budget,
    roles,
    metrics,
  });
}

export function loadMachineConfig({ env = process.env, fs = nativeFs, home, path } = {}) {
  const cfgPath = path ? resolve(path) : resolveMachineConfigPath({ env, home });
  const raw = readJsonObjectQuiet(fs, cfgPath);
  if (!raw) {
    const { detected } = detectInstalledClis({ env, fs, home });
    return { config: defaultMachineConfig({ profile: 'laptop', detectedClis: detected, env }), path: cfgPath, exists: false, source: 'default' };
  }
  return { config: validateMachineConfig(raw), path: cfgPath, exists: true, source: 'file' };
}

export function saveMachineConfig(config, { env = process.env, fs = nativeFs, home, path } = {}) {
  const validated = validateMachineConfig(config);
  const cfgPath = path ? resolve(path) : resolveMachineConfigPath({ env, home });
  assertSafePrivateDir(fs, dirname(cfgPath), { label: 'PDD machine config' });
  writeAtomicPrivate(fs, cfgPath, `${JSON.stringify(validated, null, 2)}\n`);
  return { path: cfgPath, config: validated };
}

export async function runMachineSetup({ flags = {}, env = process.env, fs = nativeFs, home, stdin = process.stdin, stdout = process.stdout, askFn } = {}) {
  const { detected } = detectInstalledClis({ env, fs, home });
  const flag = (...ks) => { for (const k of ks) { if (own(flags, k) !== undefined) return own(flags, k); if (own(flags, `--${k}`) !== undefined) return own(flags, `--${k}`); } return undefined; };
  const nonInteractive = flag('yes') === true || flag('json') === true || flag('profile') !== undefined || (!askFn && !stdin?.isTTY);
  let rl = null;
  const ask = async (q, fallback) => {
    if (nonInteractive) return fallback;
    if (askFn) { const ans = await askFn(q, fallback); return String(ans ?? '').trim() || fallback; }
    if (!rl) rl = createInterface({ input: stdin, output: stdout });
    const ans = await rl.question(`${q} [${fallback}]: `);
    return ans.trim() || fallback;
  };
  try {
    const q1 = flag('profile') ?? await ask('1/3 Machine type: laptop (fast local checks, 2 workers) or server (full suite, 6 workers)?', 'laptop');
    const base = defaultMachineConfig({ profile: q1, detectedClis: detected, env });
    const cliNames = detected.map(c => c.name).join(', ') || 'claude (install later)';
    const q2 = flag('builder') ?? await ask(`2/3 Detected AI CLIs: ${cliNames}. Primary builder CLI?`, base.roles.builder.cli);
    const q3 = flag('budget-mode', 'budgetMode') ?? await ask('3/3 Daily safety limit mode: subscription (cooldowns) or api (dollar cap)?', base.budget.mode);
    const interval = flag('interval') !== undefined ? Number(flag('interval')) : base.check_interval_minutes;
    const workers = flag('workers') !== undefined ? Number(flag('workers')) : base.max_parallel_workers;
    const dailyUsd = flag('daily-usd', 'dailyUsd') !== undefined ? Number(flag('daily-usd', 'dailyUsd')) : base.budget.daily_usd;
    const wtRoot = flag('worktree-root', 'worktreeRoot') ?? base.worktree_root;
    const next = validateMachineConfig({
      ...base,
      max_parallel_workers: workers,
      check_interval_minutes: interval,
      worktree_root: wtRoot,
      allow_reset_credits: false,
      budget: { ...base.budget, mode: String(q3).trim().toLowerCase() === 'api' ? 'api' : 'subscription', daily_usd: dailyUsd },
      roles: {
        ...base.roles,
        intake: { ...base.roles.intake, cli: q2 || base.roles.intake.cli },
        builder: { ...base.roles.builder, cli: q2 || base.roles.builder.cli },
      },
    });
    const saved = saveMachineConfig(next, { env, fs, home });
    const modeLabel = next.profile === 'server' ? 'Dedicated Server (full local tests)' : 'Laptop (fast local checks)';
    const summary = `Saved ${saved.path} (${modeLabel}, ${next.max_parallel_workers} workers, every ${next.check_interval_minutes}m, budget=${next.budget.mode}${next.budget.mode === 'api' ? ` $${next.budget.daily_usd}/day` : ''}, reset credits locked OFF).`;
    return { ...saved, detectedClis: detected, summary };
  } finally {
    rl?.close();
  }
}

export async function runAutopilotDoctor({ cwd = process.cwd(), env = process.env, fs = nativeFs, home, readResources = readMachineResources, execFn } = {}) {
  const checks = [];
  let loaded;
  try {
    loaded = loadMachineConfig({ env, fs, home });
    checks.push({ name: 'machine-config', ok: true, detail: loaded.exists ? `${loaded.path} (${loaded.config.profile}, ${loaded.config.test_mode})` : `using ${loaded.config.profile} defaults (run \`pdd autopilot setup\` to save)` });
  } catch (err) {
    checks.push({ name: 'machine-config', ok: false, detail: redactOutbound(err?.message || 'invalid machine.json') });
    return { ok: false, checks, machineConfigPath: resolveMachineConfigPath({ env, home }), profile: null, detectedClis: [], summary: 'Autopilot doctor found invalid machine.json.' };
  }
  const { detected } = detectInstalledClis({ env, fs, home });
  const signedInCount = detected.filter(c => c.loggedInHint).length;
  checks.push({
    name: 'ai-clis',
    ok: detected.length > 0,
    detail: detected.length > 0
      ? detected.map(c => `${c.name}(${c.family}: ${c.loggedInHint ? 'signed-in' : 'needs-login'})`).join(', ')
      : 'none detected in PATH (install claude, codex, agy, or gemini)',
    signedInCount,
  });
  let ghOk = false, ghDetail = 'gh CLI not available in PATH';
  try {
    if (execFn) {
      const r = await execFn('gh', ['auth', 'status'], { cwd, env });
      ghOk = r?.exitCode === 0;
      ghDetail = ghOk ? 'gh authenticated' : 'gh not signed in (run `gh auth login`)';
    } else {
      execFileSync('gh', ['auth', 'status'], { cwd, env, stdio: ['ignore', 'pipe', 'pipe'], timeout: 5000 });
      ghOk = true;
      ghDetail = 'gh authenticated';
    }
  } catch (err) {
    ghDetail = err?.code === 'ENOENT' ? 'gh CLI not available in PATH' : 'gh installed but not signed in (run `gh auth login`)';
  }
  checks.push({ name: 'github-cli', ok: ghOk, detail: ghDetail });
  const res = await readResources({ cwd }, { includeGuard: true }).catch(() => null);
  const gib = 1024 ** 3, freeRam = res?.memory?.available != null ? Number((res.memory.available / gib).toFixed(1)) : null, freeDisk = res?.disk?.available != null ? Number((res.disk.available / gib).toFixed(1)) : null;
  const ramOk = freeRam === null || freeRam >= loaded.config.min_free_ram_gb, diskOk = freeDisk === null || freeDisk >= loaded.config.min_free_disk_gb;
  checks.push({ name: 'headroom', ok: ramOk && diskOk, detail: `RAM=${freeRam ?? '?'}GB (min ${loaded.config.min_free_ram_gb}GB), Disk=${freeDisk ?? '?'}GB (min ${loaded.config.min_free_disk_gb}GB)` });
  checks.push({ name: 'reset-credits-lock', ok: loaded.config.allow_reset_credits === false, detail: 'locked OFF (never spends Codex reset credits)' });
  const ok = checks.every(c => c.ok);
  return { ok, checks, machineConfigPath: loaded.path, profile: loaded.config.profile, detectedClis: detected, summary: `Autopilot doctor (${loaded.config.profile}): ${checks.filter(c => c.ok).length}/${checks.length} checks passed.` };
}
