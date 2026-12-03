// Prompt: prompts/autopilot/providers.prompt.md

import { spawn as defaultSpawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { chmodSync, closeSync, constants as fsConst, existsSync, openSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join } from 'node:path';
import { redactJsonLine, redactOutbound, registerEnvSecrets } from './secret-redaction.mjs';
import { unwrapEnvArgv as unwrapEnvShared } from './workflow-loader.mjs';

const PLAN_NO_EFFECT_RE = /--mode\s+plan\s+has\s+no\s+effect/i;
const META_KEYS = new Set(['default', 'reviewer', 'allow_same_family_in_observe', 'require_cross_family_in_auto']);
const DEFAULT_TIMEOUT_MS = 120_000, DEFAULT_MAX_BYTES = 8 * 1024 * 1024;

const isObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const own = (o, k) => (o != null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const fail = (msg, code) => { throw Object.assign(new Error(msg), { code }); };
const num = v => (typeof v === 'number' && Number.isFinite(v) ? v : null);
const normExe = a => basename(String(a || '').replace(/\\/g, '/')).toLowerCase().replace(/\.(?:exe|cmd|bat)$/, '');
const isAgy = (name, exe) => String(name ?? '').trim().toLowerCase() === 'agy' || exe === 'agy';
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const tryParseObj = s => { if (typeof s !== 'string') return null; const t = s.trim(); if (!t.startsWith('{') || !t.endsWith('}')) return null; try { const p = JSON.parse(t); return isObj(p) ? p : null; } catch { return null; } };
const spliceFlags = (argv, flags, cmdStart = 0) => { const idx = argv.indexOf('--', cmdStart + 1), pos = idx >= 0 ? idx : (argv.length > cmdStart + 1 && argv[argv.length - 1] === '-' ? argv.length - 1 : argv.length); return [...argv.slice(0, pos), ...flags, ...argv.slice(pos)]; };

export function assertValidProviderCommand(providerName, argv) {
  if (!Array.isArray(argv) || argv.length === 0) fail('provider command must be a non-empty string array', 'invalid_provider_command');
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (typeof a !== 'string' || hasCtrl(a)) fail(`provider command arg[${i}] is invalid`, 'invalid_provider_command');
    if (i === 0 && (!a || /\s/.test(a) || a.includes('{prompt_file}'))) fail('provider executable argv[0] is invalid', 'invalid_provider_command');
  }
  const { exe, effectiveArgv } = unwrapEnvShared(argv);
  if (!exe || effectiveArgv[0]?.includes('{prompt_file}')) fail('provider executable is missing or invalid', 'invalid_provider_command');
  if (isAgy(providerName, exe)) {
    const lo = effectiveArgv.map(a => a.toLowerCase());
    if (lo.some((a, i) => a === '--mode=plan' || (a === '--mode' && lo[i + 1] === 'plan')) && lo.some(a => a === '--disable-slash-commands' || a.startsWith('--disable-slash-commands='))) {
      fail('agy must never combine "--mode plan" with "--disable-slash-commands"', 'forbidden_agy_flags');
    }
  }
  return [...argv];
}

export function resolveRoleProvider({ role = 'builder', machineConfig, workflowConfig, availableProviders } = {}) {
  const providers = isObj(own(workflowConfig, 'providers')) ? own(workflowConfig, 'providers') : (isObj(workflowConfig) ? workflowConfig : {});
  const roleCfg = isObj(own(own(machineConfig, 'roles'), role)) ? own(own(machineConfig, 'roles'), role) : null;
  const avail = Array.isArray(availableProviders) ? new Set(availableProviders) : null;
  const wantCli = roleCfg?.cli && isObj(own(providers, roleCfg.cli)) && (!avail || avail.has(roleCfg.cli)) ? roleCfg.cli : null;
  const fallback = own(providers, 'default');
  const providerName = wantCli || (typeof fallback === 'string' && isObj(own(providers, fallback)) ? fallback : Object.keys(providers).find(k => !META_KEYS.has(k) && isObj(own(providers, k))));
  if (!providerName) fail(`No provider configured for role "${role}"`, 'invalid_provider');
  return { providerName, provider: own(providers, providerName), modelOverride: roleCfg?.model || '', effort: roleCfg?.effort || '' };
}

export function selectReviewerProvider(rawOpts = {}) {
  const opts = ownOpts(rawOpts), rawCfg = opts.providersConfig;
  if (!isObj(rawCfg)) fail('providersConfig must be a plain object', 'invalid_providers_config');
  const isFull = isObj(own(rawCfg, 'providers')), providers = isFull ? own(rawCfg, 'providers') : rawCfg;
  const mode = opts.mode ?? (isFull ? own(rawCfg, 'mode') : undefined) ?? 'observe';
  if (mode !== 'observe' && mode !== 'auto') fail('mode must be "observe" or "auto"', 'invalid_mode');
  const allowSameObserve = opts.allowSameFamilyInObserve ?? opts.allow_same_family_in_observe ?? (isFull ? own(rawCfg, 'allow_same_family_in_observe') : undefined) ?? true;
  const reqCrossAuto = opts.requireCrossFamilyInAuto ?? opts.require_cross_family_in_auto ?? (isFull ? own(rawCfg, 'require_cross_family_in_auto') : undefined) ?? true;
  const defined = new Map();
  for (const k of Object.keys(providers)) if (!META_KEYS.has(k) && isObj(providers[k])) defined.set(k, providers[k]);
  const famOf = p => (typeof own(p, 'family') === 'string' ? own(p, 'family').trim().toLowerCase() : '');
  const builderName = opts.builderName ?? own(providers, 'default'), builder = typeof builderName === 'string' ? defined.get(builderName) : null, builderFam = famOf(builder);
  if (!builder || !builderFam) fail('builder provider is missing or lacks family', 'invalid_builder');
  const availList = opts.availableProviders !== undefined
    ? [...new Set([...opts.availableProviders].filter(n => typeof n === 'string' && defined.has(n)))]
    : Array.from(defined.keys());
  const availSet = new Set(availList);
  const configured = typeof (opts.preferredReviewer ?? own(providers, 'reviewer')) === 'string' ? String(opts.preferredReviewer ?? own(providers, 'reviewer')).trim() : '';
  if (configured && availSet.has(configured)) {
    const rev = defined.get(configured), revFam = famOf(rev);
    if (revFam && revFam !== builderFam) return { reviewerName: configured, provider: rev, crossFamily: true, reason: 'configured-cross-family' };
    if (mode === 'auto' && reqCrossAuto) fail('cross-family reviewer is required in auto mode', 'cross_family_reviewer_required');
    if (mode === 'observe' && !allowSameObserve) fail('cross-family reviewer is required', 'cross_family_reviewer_required');
    return { reviewerName: configured, provider: rev, crossFamily: false, reason: 'same-family-fresh-context' };
  }
  for (const name of availList) { const prov = defined.get(name), fam = famOf(prov); if (fam && fam !== builderFam) return { reviewerName: name, provider: prov, crossFamily: true, reason: 'auto-cross-family' }; }
  if (mode === 'auto' && reqCrossAuto) fail('cross-family reviewer is required in auto mode', 'cross_family_reviewer_required');
  if (mode === 'observe' && !allowSameObserve && availList.length !== 1) fail('cross-family reviewer is required', 'cross_family_reviewer_required');
  const pick = availSet.has(builderName) ? builderName : availList[0];
  if (!pick) fail('no available reviewer provider', 'reviewer_unavailable');
  return { reviewerName: pick, provider: defined.get(pick), crossFamily: false, reason: mode === 'observe' ? 'observe-single-cli-fresh' : 'auto-single-cli-override' };
}

export function buildProviderInvocation(rawOpts = {}) {
  const opts = ownOpts(rawOpts), name = typeof opts.providerName === 'string' ? opts.providerName : '', cfg = opts.providerConfig;
  if (!isObj(cfg)) fail('providerConfig must be a plain object', 'invalid_provider_command');
  let argv = assertValidProviderCommand(name, opts.readOnly === true ? own(cfg, 'read_only_cmd') : own(cfg, 'cmd'));
  const { exe, cmdStart } = unwrapEnvShared(argv), prompt = opts.prompt, promptVia = own(cfg, 'prompt_via') ?? 'stdin';
  if (typeof prompt !== 'string' || !prompt.trim()) fail('prompt must be a non-empty string', 'empty_prompt');
  if (promptVia !== 'stdin' && promptVia !== 'file') fail('prompt_via must be "stdin" or "file"', 'invalid_provider_command');
  const rest = argv.slice(cmdStart + 1);
  if (opts.ephemeral === true || opts.readOnly === true) {
    if (exe === 'claude' && !rest.includes('--no-session-persistence')) argv = spliceFlags(argv, ['--no-session-persistence'], cmdStart);
    if (exe === 'codex' && !rest.includes('--ephemeral')) argv = spliceFlags(argv, ['--ephemeral'], cmdStart);
  }
  const model = (typeof opts.modelOverride === 'string' && opts.modelOverride) ? opts.modelOverride : (typeof own(cfg, 'model') === 'string' ? own(cfg, 'model') : '');
  if (model) {
    if (hasCtrl(model) || !model.trim() || model.startsWith('-')) fail('invalid provider model', 'invalid_provider_command');
    if (!argv.slice(cmdStart + 1).some(a => a === '--model' || a === '-m' || a.startsWith('--model='))) argv = spliceFlags(argv, ['--model', model], cmdStart);
  }
  const effort = typeof opts.effort === 'string' ? opts.effort.trim().toLowerCase() : '';
  if (effort && ['low', 'medium', 'high', 'xhigh'].includes(effort)) {
    const curRest = argv.slice(cmdStart + 1);
    if (exe === 'codex' && !curRest.some(a => a.includes('model_reasoning_effort'))) argv = spliceFlags(argv, ['-c', `model_reasoning_effort=${effort}`], cmdStart);
    else if (exe === 'claude' && !curRest.some(a => a === '--effort' || a.startsWith('--effort='))) argv = spliceFlags(argv, ['--effort', effort === 'xhigh' ? 'high' : effort], cmdStart);
    else if (isAgy(name, exe) && !curRest.some(a => a === '--effort' || a.startsWith('--effort='))) argv = spliceFlags(argv, ['--effort', effort], cmdStart);
  }
  if (typeof opts.runDir === 'string' && opts.runDir && !hasCtrl(opts.runDir) && !opts.runDir.startsWith('-')) {
    const curRest = argv.slice(cmdStart + 1);
    if ((isAgy(name, exe) || (!opts.readOnly && exe === 'codex')) && !curRest.some(a => a === '--add-dir' || a.startsWith('--add-dir='))) {
      argv = spliceFlags(argv, ['--add-dir', opts.runDir], cmdStart);
    }
  }
  if (typeof opts.logFilePath === 'string' && opts.logFilePath) {
    if (hasCtrl(opts.logFilePath) || opts.logFilePath.startsWith('-')) fail('invalid logFilePath', 'invalid_provider_command');
    if (isAgy(name, exe) && !argv.slice(cmdStart + 1).some(a => a === '--log-file' || a.startsWith('--log-file='))) argv = spliceFlags(argv, ['--log-file', opts.logFilePath], cmdStart);
  }
  if (Array.isArray(opts.extraArgs) && opts.extraArgs.length) {
    if (opts.extraArgs.some(a => typeof a !== 'string' || hasCtrl(a))) fail('extraArgs invalid', 'invalid_provider_command');
    argv = spliceFlags(argv, opts.extraArgs, cmdStart);
  }
  if (promptVia === 'stdin') { const fin = assertValidProviderCommand(name, argv); return { bin: fin[0], args: fin.slice(1), stdinText: prompt, promptFileToCleanup: null }; }
  const explicit = opts.promptFilePath != null, target = explicit ? opts.promptFilePath : join(opts.tempDir || tmpdir(), `pdd-prompt-${randomBytes(12).toString('hex')}.txt`);
  const fd = openSync(target, fsConst.O_WRONLY | fsConst.O_CREAT | (explicit ? fsConst.O_TRUNC : fsConst.O_EXCL) | (fsConst.O_NOFOLLOW ?? 0), 0o600);
  try { writeFileSync(fd, prompt, 'utf8'); } finally { closeSync(fd); }
  chmodSync(target, 0o600);
  const fin = assertValidProviderCommand(name, [argv[0], ...argv.slice(1).map(a => a.replaceAll('{prompt_file}', target))]);
  return { bin: fin[0], args: fin.slice(1), stdinText: '', promptFileToCleanup: target };
}

function readOutJsonFile(outJsonPath) {
  if (typeof outJsonPath !== 'string' || !outJsonPath || !existsSync(outJsonPath)) return null;
  try { return tryParseObj(readFileSync(outJsonPath, 'utf8')); } catch { return null; }
}

function findLastBalancedJsonObject(text) {
  if (typeof text !== 'string' || !text.includes('{')) return null;
  const spans = [], stack = [];
  let inStr = false, esc = false;
  for (let i = 0; i < text.length; i += 1) {
    const ch = text[i];
    if (inStr) { if (esc) esc = false; else if (ch === '\\') esc = true; else if (ch === '"') inStr = false; }
    else if (ch === '"') inStr = true;
    else if (ch === '{') stack.push(i);
    else if (ch === '}' && stack.length > 0) { const start = stack.pop(); if (stack.length === 0) spans.push([start, i + 1]); }
  }
  for (let k = spans.length - 1; k >= 0; k -= 1) {
    const obj = tryParseObj(text.slice(spans[k][0], spans[k][1]));
    if (obj) return obj;
  }
  return null;
}

function extractJsonFromText(text) {
  if (typeof text !== 'string' || !text.trim()) return null;
  const direct = tryParseObj(text);
  if (direct) return direct;
  const fencedMatches = [...text.matchAll(/```(?:json)?\s*([\s\S]*?)```/gi)];
  for (let i = fencedMatches.length - 1; i >= 0; i -= 1) {
    const obj = tryParseObj(fencedMatches[i][1]);
    if (obj) return obj;
  }
  return findLastBalancedJsonObject(text);
}

function extractStdoutJson(stdout) {
  const trimmed = String(stdout ?? '').trim();
  if (!trimmed) return { json: null, text: '', usage: null, numTurns: null, deniedActions: [], frameError: null };
  const direct = tryParseObj(trimmed);
  const lines = direct ? [direct] : trimmed.split(/\r?\n/).map(tryParseObj).filter(Boolean);
  let text = trimmed, deltaText = '', json = null, usage = null, numTurns = null, frameError = null;
  const deniedActions = [];
  for (const obj of lines) {
    // agy stream-json step_update delta accumulation
    if (obj.event === 'step_update') {
      const su = isObj(obj.step_update) ? obj.step_update : obj;
      if (su.step_type === 'agent_response' && typeof su.text_delta === 'string') deltaText += su.text_delta;
      if (isObj(su.usage)) usage = { ...su.usage, cost_usd: num(su.usage.cost_usd ?? su.usage.total_cost_usd) };
      continue;
    }
    // agy stream-json result frame (nested in obj.result or flat)
    if (obj.event === 'result') {
      const r = isObj(obj.result) ? obj.result : obj;
      if (isObj(r.usage)) usage = { ...r.usage, cost_usd: num(r.usage.cost_usd ?? r.usage.total_cost_usd) };
      if (num(r.num_turns) !== null) numTurns = r.num_turns;
      if (Array.isArray(r.denied_actions)) deniedActions.push(...r.denied_actions);
      if (r.error) frameError = typeof r.error === 'string' ? r.error : (r.error.message || JSON.stringify(r.error));
      if (typeof r.status === 'string' && !/^(?:success|ok|completed)$/i.test(r.status)) frameError = frameError || `provider status: ${r.status}`;
      if (typeof r.response === 'string') { text = r.response; json = extractJsonFromText(r.response) ?? json; }
      continue;
    }
    if (obj.event === 'init') continue;
    if (isObj(obj.usage) || num(obj.total_cost_usd ?? obj.cost_usd) !== null) {
      usage = { ...(isObj(obj.usage) ? obj.usage : {}), cost_usd: num(obj.total_cost_usd ?? obj.cost_usd ?? obj.usage?.cost_usd) };
    }
    if (num(obj.num_turns) !== null) numTurns = obj.num_turns;
    if (Array.isArray(obj.denied_actions)) deniedActions.push(...obj.denied_actions);
    if (obj.is_error || obj.type === 'error' || obj.type === 'turn.failed') frameError = obj.error?.message || (typeof obj.error === 'string' ? obj.error : null) || obj.message || 'provider error';
    if (isObj(obj.structured_output)) json = obj.structured_output;
    else if (typeof obj.result === 'string') { text = obj.result; json = extractJsonFromText(obj.result) ?? json; }
    else if (typeof obj.response === 'string') { text = obj.response; json = extractJsonFromText(obj.response) ?? json; }
    else if (obj.type === 'item.completed' && typeof obj.item?.text === 'string') { text = obj.item.text; json = extractJsonFromText(obj.item.text) ?? json; }
    else if (obj.type === 'assistant') {
      const c = obj.message?.content ?? obj.content;
      const t = typeof c === 'string' ? c : (Array.isArray(c) ? c.map(p => (typeof p?.text === 'string' ? p.text : '')).join('') : '');
      if (t) { text = t; json = extractJsonFromText(t) ?? json; }
    }
    else if (!obj.type && !obj.event) json = obj;
  }
  if (!json && deltaText) { text = deltaText; json = extractJsonFromText(deltaText); }
  if (!json) json = extractJsonFromText(text);
  return { json, text, usage, numTurns, deniedActions, frameError };
}

export function parseProviderOutput(rawOpts = {}) {
  const opts = ownOpts(rawOpts), prov = String(opts.providerName ?? '').trim().toLowerCase();
  const stdout = typeof opts.stdout === 'string' ? opts.stdout : '', stderr = typeof opts.stderr === 'string' ? opts.stderr : '';
  const exitCode = opts.exitCode === undefined ? 0 : (Number.isInteger(opts.exitCode) ? opts.exitCode : null);
  const provExe = typeof opts.providerExe === 'string' ? normExe(opts.providerExe) : (Array.isArray(opts.providerArgv) ? unwrapEnvShared(opts.providerArgv).exe : '');
  const planWarn = PLAN_NO_EFFECT_RE.test(stderr), agyProv = isAgy(prov, provExe), planIgnored = planWarn && agyProv;
  const warnings = planWarn ? [redactOutbound('--mode plan has no effect')] : [];
  const fileJson = readOutJsonFile(opts.outJsonPath);
  const parsed = extractStdoutJson(stdout);
  const json = fileJson ?? parsed.json;
  let status = exitCode === 0 ? 'ok' : 'error';
  let frameError = planIgnored ? 'agy --mode plan had no effect' : parsed.frameError;
  const hasStructuredJson = isObj(json) && Object.keys(json).length > 0;
  const recoveredDenied = parsed.deniedActions.length > 0 && exitCode === 0 && !planIgnored && !parsed.frameError && hasStructuredJson;
  if (parsed.deniedActions.length > 0) {
    if (recoveredDenied) warnings.push(redactOutbound(`provider soft-denied ${parsed.deniedActions.length} action(s) and recovered with valid JSON`));
    else { status = 'denied'; frameError = frameError || `provider denied ${parsed.deniedActions.length} action(s)`; }
  }
  if (planIgnored) status = 'plan_mode_ignored';
  const ok = exitCode === 0 && (parsed.deniedActions.length === 0 || recoveredDenied) && !planIgnored && !frameError;
  const rawErr = ok ? null : (frameError || stderr.trim() || `provider exited with code ${exitCode}`);
  return {
    ok, text: parsed.text, json, status, conversationId: null, numTurns: parsed.numTurns,
    usage: parsed.usage, deniedActions: parsed.deniedActions.map(a => JSON.parse(redactJsonLine(a))),
    warnings, error: rawErr ? redactOutbound(rawErr) : null,
  };
}

export async function runProvider(rawOpts = {}) {
  const opts = ownOpts(rawOpts), name = typeof opts.providerName === 'string' ? opts.providerName : '', cfg = opts.providerConfig;
  const inv = buildProviderInvocation({ providerName: name, providerConfig: cfg, readOnly: opts.readOnly === true, ephemeral: opts.ephemeral === true, prompt: opts.prompt, promptFilePath: opts.promptFilePath, modelOverride: opts.modelOverride, logFilePath: opts.logFilePath, extraArgs: opts.extraArgs });
  const start = Date.now(), timeoutMs = num(opts.timeoutMs) > 0 ? opts.timeoutMs : DEFAULT_TIMEOUT_MS, maxBytes = num(opts.maxBytes) > 0 ? opts.maxBytes : DEFAULT_MAX_BYTES;
  const spawnImpl = opts.spawnFn ?? defaultSpawn, killFn = opts.killFn, nativePosix = !opts.spawnFn && process.platform !== 'win32';
  registerEnvSecrets(opts.env);
  try {
    const proc = await new Promise(resolve => {
      let stdout = '', stderr = '', outB = 0, errB = 0, done = false, timedOut = false, aborted = false, outputLimitExceeded = false, spawnErr = null, exitCode = null, exitSignal = null, killTimer = null;
      const child = spawnImpl(inv.bin, inv.args, { cwd: opts.cwd ?? process.cwd(), env: opts.env ?? process.env, shell: false, stdio: ['pipe', 'pipe', 'pipe'], detached: process.platform !== 'win32' });
      const sendSig = sig => { try { if (killFn) killFn(child.pid, sig); else if (nativePosix && child.pid > 0) process.kill(-child.pid, sig); else child.kill?.(sig); } catch {} };
      const finish = (code, sig) => { clearTimeout(timer); clearTimeout(killTimer); opts.signal?.removeEventListener('abort', onAbort); if (!done) { done = true; resolve({ exitCode: code, exitSignal: sig ?? null, stdout, stderr, timedOut, aborted, outputLimitExceeded, spawnErr }); } };
      const stop = () => { if (done || killTimer) return; sendSig('SIGTERM'); killTimer = setTimeout(() => { sendSig('SIGKILL'); finish(exitCode, exitSignal || 'SIGKILL'); }, 500); };
      const timer = setTimeout(() => { timedOut = true; stop(); }, timeoutMs);
      const onAbort = () => { aborted = true; stop(); };
      opts.signal?.addEventListener('abort', onAbort, { once: true });
      child.stdout?.on('data', c => { const s = String(c); if ((outB += Buffer.byteLength(s)) <= maxBytes) stdout += s; else { outputLimitExceeded = true; stop(); } });
      child.stderr?.on('data', c => { const s = String(c); if ((errB += Buffer.byteLength(s)) <= maxBytes) stderr += s; });
      child.on('error', err => { spawnErr = err; finish(null, null); });
      child.on('close', (code, sig) => finish(code, sig));
      child.stdin?.on('error', () => {});
      if (inv.stdinText) child.stdin?.end(inv.stdinText, 'utf8'); else child.stdin?.end();
    });
    const parsed = parseProviderOutput({ providerName: name, providerExe: unwrapEnvShared([inv.bin, ...inv.args]).exe, stdout: proc.stdout, stderr: proc.stderr, exitCode: proc.exitCode, outJsonPath: opts.outJsonPath });
    const ok = parsed.ok && proc.exitCode === 0 && !proc.exitSignal && !proc.timedOut && !proc.aborted && !proc.outputLimitExceeded && !proc.spawnErr;
    return { ...parsed, ok, status: ok ? parsed.status : (proc.timedOut ? 'timeout' : proc.aborted ? 'aborted' : 'error'), error: ok ? null : redactOutbound(proc.spawnErr?.message || parsed.error || 'provider failed'), provider: name, family: own(cfg, 'family') ?? null, exitCode: proc.exitCode, exitSignal: proc.exitSignal, timedOut: proc.timedOut, aborted: proc.aborted, outputLimitExceeded: proc.outputLimitExceeded, durationMs: Date.now() - start, stdout: proc.stdout, stderr: redactOutbound(proc.stderr) };
  } finally {
    if (inv.promptFileToCleanup) { try { rmSync(inv.promptFileToCleanup, { force: true }); } catch {} }
  }
}
