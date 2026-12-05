// Prompt: prompts/autopilot/account-pool-adapter.prompt.md

import * as nativeFs from 'node:fs';
import { extractRateLimitReport, isCloudAccountsActive, isReauthRequiredAccount, leaseCloudAccount, prepareCloudStepExecution, releaseCloudLease, reportCloudAccountUsage } from '../login-pool.mjs';
import { CLOUD_PROVIDERS, CONFIG_VAR, FOLDER_KEY, KINDS, isCreditOrResetAccount, loginEnvironment } from '../accounts/pool-env.mjs';
import { loadLoginPool, markLoginExhausted, readPoolCooldowns, resolvePoolPath, selectPoolLogin } from '../accounts/local-pool.mjs';
import { redactOutbound, registerEnvSecrets } from './secret-redaction.mjs';

const MAX_CLOUD_ROUNDS = 12;
const own = (o, k) => (o != null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const resolveNowMs = now => { const v = typeof now === 'function' ? now() : (now ?? Date.now()); return typeof v === 'number' && Number.isFinite(v) ? v : Date.now(); };
const parseTs = v => (typeof v === 'number' && Number.isFinite(v) ? v : (typeof v === 'string' && v.trim() ? (Number.isFinite(Date.parse(v)) ? Date.parse(v) : null) : null));
const minReset = (a, b) => (b === null ? a : (a === null || b < a ? b : a));
const safeRelease = async (fn, id, ctx, ports) => { if (id) { try { await fn(id, ctx, ports); } catch {} } };

function coolingUntilMs(entry) {
  if (!entry || typeof entry !== 'object') return null;
  const c = own(entry, 'cooling');
  return parseTs((c && typeof c === 'object' ? (own(c, 'until') ?? own(c, 'wake_at')) : undefined) ?? own(entry, 'cooling_until') ?? own(entry, 'coolingUntil') ?? own(entry, 'wake_at'));
}
function hasInvalidCooling(entry) {
  const c = own(entry, 'cooling'), raw = c && typeof c === 'object' && !Array.isArray(c) ? (own(c, 'until') ?? own(c, 'wake_at')) : undefined;
  if (c !== undefined && c !== null && (typeof c !== 'object' || Array.isArray(c) || (raw !== undefined && raw !== null && parseTs(raw) === null))) return true;
  return ['cooling_until', 'coolingUntil', 'wake_at'].some(k => { const v = own(entry, k); return v !== undefined && v !== null && parseTs(v) === null; });
}

function makeLease(source, provider, accountId, leaseId, account, step, ctx) {
  const extraArgs = Array.isArray(step?.extraArgs) ? [...step.extraArgs] : [];
  const lease = {
    source, provider, accountId, leaseId, account, extraArgs,
    overlayDir: step?.overlayDir ?? null, cleanup: typeof step?.cleanup === 'function' ? step.cleanup : (() => {}),
    released: false, _ctx: ctx,
  };
  return { lease, extraArgs };
}

async function acquireCloudAccount({ poolKind, env, stateRoot, cwd, holderId, nowMs, nowFn, fs, ports }) {
  const releaseFn = ports.releaseCloudLease ?? releaseCloudLease, prepFn = ports.prepareCloudStepExecution ?? prepareCloudStepExecution;
  const ctx = { cwd, env, stateRoot, fs, ports };
  let skippedCreditCount = 0, earliestReset = null;
  if (typeof ports.selectCloudPoolLogin === 'function') {
    const sel = await ports.selectCloudPoolLogin({ cwd, env, allowedKinds: [poolKind], holderId, allowCredits: false }, { ...ports, fs, now: nowFn });
    skippedCreditCount += (Array.isArray(sel?.unavailable) ? sel.unavailable : []).filter(u => u?.reason === 'credit_or_reset_guarded').length;
    if (sel?.state !== 'ready') return { env: null, lease: null, skippedCreditCount, status: 'all_cooling', resetAt: parseTs(sel?.resetAt ?? sel?.wakeAt), extraArgs: [] };
    const acc = sel.account ?? sel.login, leaseId = sel.lease?.lease_id ?? null;
    if (isCreditOrResetAccount(acc) || isCreditOrResetAccount(sel.login)) {
      await safeRelease(releaseFn, leaseId, { cwd, env }, ports);
      return { env: null, lease: null, skippedCreditCount: skippedCreditCount + 1, status: 'all_cooling', resetAt: null, extraArgs: [] };
    }
    const badCool = hasInvalidCooling(acc) || hasInvalidCooling(sel.login), coolUntil = badCool ? null : (coolingUntilMs(acc) ?? coolingUntilMs(sel.login));
    if (badCool || (coolUntil !== null && coolUntil > nowMs)) {
      await safeRelease(releaseFn, leaseId, { cwd, env }, ports);
      return { env: null, lease: null, skippedCreditCount, status: 'all_cooling', resetAt: coolUntil, extraArgs: [] };
    }
    let step;
    try { step = typeof sel.prepareStep === 'function' ? sel.prepareStep(env) : prepFn({ account: acc, lease: sel.lease }, env, ports); }
    catch (err) { await safeRelease(releaseFn, leaseId, { cwd, env }, ports); throw err; }
    registerEnvSecrets(step.env);
    const { lease, extraArgs } = makeLease('cloud', poolKind, acc?.account_id ?? sel.login?.id ?? poolKind, leaseId, acc, step, ctx);
    return { env: step.env, lease, skippedCreditCount, status: 'ok', extraArgs };
  }
  const leaseFn = ports.leaseCloudAccount ?? leaseCloudAccount, skipIds = [], skipSet = new Set();
  for (let round = 0; round < MAX_CLOUD_ROUNDS; round += 1) {
    const reply = await leaseFn({ provider: poolKind, skipAccountIds: [...skipIds], holderId, updateState: false }, { cwd, env, now: nowFn }, { ...ports, fs, now: nowFn });
    if (reply?.state === 'all_cooling') { earliestReset = minReset(earliestReset, parseTs(reply.wake_at)); break; }
    if (reply?.state !== 'leased' || !reply.account || typeof reply.account !== 'object') break;
    const acc = reply.account, accId = typeof acc.account_id === 'string' && acc.account_id ? acc.account_id : null;
    const leaseId = typeof reply.lease?.lease_id === 'string' && reply.lease.lease_id ? reply.lease.lease_id : null;
    if (accId && skipSet.has(accId)) { await safeRelease(releaseFn, leaseId, { cwd, env }, ports); break; }
    const credit = isCreditOrResetAccount(acc), badCool = hasInvalidCooling(acc), coolUntil = badCool ? null : coolingUntilMs(acc);
    if (credit || badCool || isReauthRequiredAccount(acc) || (coolUntil !== null && coolUntil > nowMs)) {
      if (credit) skippedCreditCount += 1;
      if (coolUntil !== null && coolUntil > nowMs) earliestReset = minReset(earliestReset, coolUntil);
      await safeRelease(releaseFn, leaseId, { cwd, env }, ports);
      if (!accId) break;
      skipSet.add(accId); skipIds.push(accId); continue;
    }
    let step;
    try { step = prepFn(reply, env, ports); } catch (err) { await safeRelease(releaseFn, leaseId, { cwd, env }, ports); throw err; }
    registerEnvSecrets(step.env);
    const { lease, extraArgs } = makeLease('cloud', poolKind, accId ?? poolKind, leaseId, acc, step, ctx);
    return { env: step.env, lease, skippedCreditCount, status: 'ok', extraArgs };
  }
  return { env: null, lease: null, skippedCreditCount, status: 'all_cooling', resetAt: earliestReset, extraArgs: [] };
}

async function acquireLocalAccount({ poolKind, env, stateRoot, cwd, poolPath, pool, nowMs, nowFn, fs, ports }) {
  const copyEnv = () => (env && typeof env === 'object' ? { ...env } : {});
  const resolvedPath = pool ? null : (ports.resolvePoolPath ?? resolvePoolPath)({ cwd, env, poolPath }, { fs });
  if (!pool && !resolvedPath) return { env: copyEnv(), lease: null, skippedCreditCount: 0, status: 'none', extraArgs: [] };
  const loaded = pool ?? (ports.loadLoginPool ?? loadLoginPool)({ cwd, env, poolPath: resolvedPath }, { fs });
  const candidates = (Array.isArray(loaded?.logins) ? loaded.logins : []).filter(l => l && typeof l === 'object' && !l.paused && l.kind === poolKind);
  if (candidates.length === 0) return { env: copyEnv(), lease: null, skippedCreditCount: 0, status: 'none', extraArgs: [] };
  const skippedCreditCount = candidates.filter(isCreditOrResetAccount).length, nonCredit = candidates.filter(l => !isCreditOrResetAccount(l));
  if (nonCredit.length === 0) return { env: null, lease: null, skippedCreditCount, status: 'all_cooling', resetAt: null, extraArgs: [] };
  let earliestInline = null;
  const eligible = [];
  for (const entry of nonCredit) {
    if (hasInvalidCooling(entry)) continue;
    const coolUntil = coolingUntilMs(entry);
    if (coolUntil !== null && coolUntil > nowMs) { earliestInline = minReset(earliestInline, coolUntil); continue; }
    eligible.push({ ...entry, command: entry.command ?? entry.kind, configVar: entry.configVar ?? CONFIG_VAR[entry.kind], configDir: entry.configDir ?? entry[FOLDER_KEY[entry.kind]] ?? entry.configHome ?? null });
  }
  if (eligible.length === 0) return { env: null, lease: null, skippedCreditCount, status: 'all_cooling', resetAt: earliestInline, extraArgs: [] };
  const res = await (ports.selectPoolLogin ?? selectPoolLogin)(
    { cwd, env, pool: { ...loaded, logins: eligible }, stateRoot, allowLimited: false, allowCredits: false, allowedKinds: [poolKind] },
    { ...ports, fs, now: nowFn },
  );
  if (res?.state === 'ready' && isCreditOrResetAccount(res.login)) {
    return { env: null, lease: null, skippedCreditCount: skippedCreditCount + 1, status: 'all_cooling', resetAt: null, extraArgs: [] };
  }
  if (res?.state === 'ready') {
    registerEnvSecrets(res.env);
    const { lease, extraArgs } = makeLease('local', poolKind, res.login.id, null, res.login, null, { cwd, env, stateRoot, fs, ports });
    return { env: res.env, lease, skippedCreditCount, status: 'ok', extraArgs };
  }
  return { env: null, lease: null, skippedCreditCount, status: 'all_cooling', resetAt: res?.resetAt ?? earliestInline ?? null, extraArgs: [] };
}

async function acquireInlineAccounts({ poolKind, accounts, env, stateRoot, cwd, nowMs, nowFn, fs, ports }) {
  const candidates = [];
  for (let i = 0; i < accounts.length; i += 1) { const e = own(accounts, i); if (e && typeof e === 'object' && !Array.isArray(e) && own(e, 'paused') !== true && String(own(e, 'kind') ?? own(e, 'provider') ?? '').trim().toLowerCase() === poolKind) candidates.push(e); }
  if (candidates.length === 0) return { env: env && typeof env === 'object' ? { ...env } : {}, lease: null, skippedCreditCount: 0, status: 'none', extraArgs: [] };
  const nonCredit = []; let skippedCreditCount = 0, earliest = null;
  for (const e of candidates) { if (isCreditOrResetAccount(ownOpts(e))) skippedCreditCount += 1; else nonCredit.push(e); }
  if (nonCredit.length === 0) return { env: null, lease: null, skippedCreditCount, status: 'all_cooling', resetAt: null, extraArgs: [] };
  const cooldowns = (ports.readPoolCooldowns ?? readPoolCooldowns)({ stateRoot, now: nowMs }, { fs });
  for (const e of nonCredit) {
    if (hasInvalidCooling(e)) continue;
    const rawId = own(e, 'id') ?? own(e, 'account_id'), id = typeof rawId === 'string' && rawId.trim() ? rawId.trim() : poolKind, inU = coolingUntilMs(e), dkU = own(own(cooldowns, id), 'until');
    if (inU !== null && inU > nowMs) { earliest = minReset(earliest, inU); continue; }
    if (typeof dkU === 'number' && dkU > nowMs) { earliest = minReset(earliest, dkU); continue; }
    const login = { ...ownOpts(e), id, kind: poolKind, command: own(e, 'command') ?? poolKind, configVar: own(e, 'configVar') ?? CONFIG_VAR[poolKind], configDir: own(e, 'configDir') ?? own(e, FOLDER_KEY[poolKind]) ?? own(e, 'configHome') ?? null };
    if (typeof ports.probeLogin === 'function') { const pr = await ports.probeLogin(login, { cwd, env, now: nowFn }); if (pr !== true && own(pr, 'ok') !== true) continue; }
    const childEnv = loginEnvironment(env, login); registerEnvSecrets(childEnv);
    const { lease, extraArgs } = makeLease('local', poolKind, login.id, null, login, null, { cwd, env, stateRoot, fs, ports });
    return { env: childEnv, lease, skippedCreditCount, status: 'ok', extraArgs };
  }
  return { env: null, lease: null, skippedCreditCount, status: 'all_cooling', resetAt: earliest, extraArgs: [] };
}

export async function acquireProviderAccount(rawOpts = {}, extraPorts = {}) {
  const opts = ownOpts(rawOpts), env = opts.env ?? process.env, cwd = opts.cwd ?? process.cwd();
  const ports = { ...(opts.ports && typeof opts.ports === 'object' ? opts.ports : {}), ...(extraPorts && typeof extraPorts === 'object' ? extraPorts : {}) };
  const fs = ports.fs ?? nativeFs, nowMs = resolveNowMs(opts.now), nowFn = () => nowMs;
  const poolKind = String(own(opts.providerConfig, 'account_pool') ?? '').trim().toLowerCase();
  if (!poolKind || poolKind === 'none' || poolKind === 'off' || !KINDS.includes(poolKind)) {
    return { env: env && typeof env === 'object' ? { ...env } : {}, lease: null, skippedCreditCount: 0, status: 'none', extraArgs: [] };
  }
  if (Array.isArray(opts.accounts)) return acquireInlineAccounts({ poolKind, accounts: opts.accounts, env, stateRoot: opts.stateRoot, cwd, nowMs, nowFn, fs, ports });
  const cloudActive = poolKind !== 'agy' && CLOUD_PROVIDERS.includes(poolKind) && !opts.pool && !opts.poolPath
    && (ports.isCloudAccountsActive ?? isCloudAccountsActive)({ env, poolPath: opts.poolPath, provider: poolKind }, { ...ports, fs });
  return cloudActive
    ? acquireCloudAccount({ poolKind, env, stateRoot: opts.stateRoot, cwd, holderId: opts.holderId ?? 'autopilot', nowMs, nowFn, fs, ports })
    : acquireLocalAccount({ poolKind, env, stateRoot: opts.stateRoot, cwd, poolPath: opts.poolPath, pool: opts.pool, nowMs, nowFn, fs, ports });
}

export async function releaseProviderAccount(lease, rawOpts = {}, extraPorts = {}) {
  if (!lease || typeof lease !== 'object' || lease.released) return { released: false, cleanedOverlay: false, recordedCooldown: false };
  lease.released = true;
  const opts = ownOpts(rawOpts), ctx = lease._ctx ?? {};
  const ports = { ...(ctx.ports && typeof ctx.ports === 'object' ? ctx.ports : {}), ...(extraPorts && typeof extraPorts === 'object' ? extraPorts : {}) };
  const fs = ports.fs ?? nativeFs, nowMs = resolveNowMs(opts.now);
  const rateLimited = opts.rateLimited === true || opts.outcome === 'rate_limited';
  const reason = typeof opts.reason === 'string' && opts.reason.trim() ? opts.reason : 'quota';
  let released = !(lease.source === 'cloud' && lease.leaseId), cleanedOverlay = false, recordedCooldown = false, error = null;
  const addErr = err => { const m = redactOutbound(err?.message ?? String(err)); error = error ? `${error}; ${m}` : m; };
  try {
    if (lease.source === 'cloud') {
      if (rateLimited && lease.accountId) {
        try {
          const report = (ports.extractRateLimitReport ?? extractRateLimitReport)(reason, lease.account, nowMs);
          await (ports.reportCloudAccountUsage ?? reportCloudAccountUsage)(lease.accountId, report, { cwd: ctx.cwd, env: ctx.env }, ports);
          recordedCooldown = true;
        } catch (err) { addErr(err); }
      }
      if (lease.leaseId) {
        try {
          await (ports.releaseCloudLease ?? releaseCloudLease)(lease.leaseId, { cwd: ctx.cwd, env: ctx.env }, ports);
          released = true;
        } catch (err) { addErr(err); }
      }
    } else if (lease.source === 'local' && rateLimited && lease.accountId) {
      try {
        (ports.markLoginExhausted ?? markLoginExhausted)({ stateRoot: ctx.stateRoot, loginId: lease.accountId, resetAt: opts.resetAt ?? null, reason, now: nowMs }, { fs });
        recordedCooldown = true;
      } catch (err) { addErr(err); }
    }
  } finally {
    try { if (typeof lease.cleanup === 'function') { await lease.cleanup(); cleanedOverlay = true; } }
    catch (ce) { addErr(ce); }
  }
  return { released, cleanedOverlay, recordedCooldown, ...(error ? { error } : {}) };
}
