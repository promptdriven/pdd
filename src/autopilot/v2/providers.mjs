// Prompt: prompts/autopilot-v2/providers.prompt.md

import { spawn as defaultSpawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { chmodSync, closeSync, constants as fsConst, openSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join } from 'node:path';
import { redactJsonLine, redactOutbound, registerEnvSecrets } from './secret-redaction.mjs';
import { unwrapEnvArgv as unwrapEnvShared } from './workflow-loader.mjs';

const PLAN_NO_EFFECT_RE = /--mode\s+plan\s+has\s+no\s+effect/i;
const META_KEYS = new Set(['default', 'reviewer', 'allow_same_family_in_observe', 'allowSameFamilyInObserve']);
const DEFAULT_TIMEOUT_MS = 120_000, DEFAULT_MAX_BYTES = 8 * 1024 * 1024;

const isObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const own = (o, k) => (o != null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined), ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const fail = (msg, code) => { throw Object.assign(new Error(msg), { code }); }, num = v => (typeof v === 'number' && Number.isFinite(v) ? v : null);
const normExe = a => basename(a.replace(/\\/g, '/')).toLowerCase().replace(/\.(?:exe|cmd|bat)$/, ''), isAgy = (name, exe) => String(name ?? '').trim().toLowerCase() === 'agy' || exe === 'agy';
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const tryParseObj = s => { if (!s || !s.startsWith('{') || !s.endsWith('}')) return null; try { const p = JSON.parse(s); return isObj(p) ? p : null; } catch { return null; } };
const isGroupAlive = pid => { if (!Number.isInteger(pid) || pid <= 0) return false; try { process.kill(-pid, 0); return true; } catch (e) { return e?.code === 'EPERM'; } };
const spliceFlags = (argv, flags, cmdStart = 0) => { const idx = argv.indexOf('--', cmdStart + 1), pos = idx >= 0 ? idx : (argv.length > cmdStart + 1 && argv[argv.length - 1] === '-' ? argv.length - 1 : argv.length); return [...argv.slice(0, pos), ...flags, ...argv.slice(pos)]; };
const unwrapEnvArgv = argv => { try { return unwrapEnvShared(argv); } catch (e) { fail(e?.message || 'provider command exceeds env split-string limit', 'invalid_provider_command'); } };

export function assertValidProviderCommand(providerName, argv) {
  if (!Array.isArray(argv) || argv.length === 0) fail('provider command must be a non-empty string array', 'invalid_provider_command');
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (typeof a !== 'string' || hasCtrl(a)) fail(`provider command arg[${i}] is invalid`, 'invalid_provider_command');
    if (i === 0 && (!a || /\s/.test(a) || a.includes('{prompt_file}'))) fail('provider executable argv[0] is invalid', 'invalid_provider_command');
  }
  const { exe, effectiveArgv } = unwrapEnvArgv(argv);
  if (!exe || effectiveArgv[0]?.includes('{prompt_file}')) fail('provider executable is missing or invalid', 'invalid_provider_command');
  if (isAgy(providerName, exe)) {
    const lo = effectiveArgv.map(a => a.toLowerCase());
    const hasPlan = lo.some((a, i) => a === '--mode=plan' || (a === '--mode' && lo[i + 1] === 'plan'));
    const hasDisable = lo.some(a => a === '--disable-slash-commands' || a.startsWith('--disable-slash-commands='));
    if (hasPlan && hasDisable) fail('agy must never combine "--mode plan" with "--disable-slash-commands"', 'forbidden_agy_flags');
  }
  return [...argv];
}

export function selectReviewerProvider(rawOpts = {}) {
  const opts = ownOpts(rawOpts), rawCfg = opts.providersConfig;
  if (!isObj(rawCfg)) fail('providersConfig must be a plain object', 'invalid_providers_config');
  const isFull = isObj(own(rawCfg, 'providers')), providers = isFull ? own(rawCfg, 'providers') : rawCfg;
  const mode = opts.mode ?? (isFull ? own(rawCfg, 'mode') : undefined) ?? 'observe';
  if (mode !== 'observe' && mode !== 'auto') fail('mode must be "observe" or "auto"', 'invalid_mode');
  const allowSame = Boolean(opts.allowSameFamilyInObserve ?? opts.allow_same_family_in_observe ?? (isFull ? own(rawCfg, 'allow_same_family_in_observe') : undefined) ?? own(providers, 'allow_same_family_in_observe') ?? own(providers, 'allowSameFamilyInObserve') ?? false);
  const defined = new Map();
  for (const k of Object.keys(providers)) if (!META_KEYS.has(k) && isObj(providers[k])) defined.set(k, providers[k]);
  const famOf = p => (typeof own(p, 'family') === 'string' ? own(p, 'family').trim().toLowerCase() : '');
  const builderName = opts.builderName ?? own(providers, 'default'), builder = typeof builderName === 'string' ? defined.get(builderName) : null, builderFam = famOf(builder);
  if (!builder || !builderFam) fail('builder provider is missing or lacks family', 'invalid_builder');
  let availList;
  if (opts.availableProviders !== undefined) {
    if (!Array.isArray(opts.availableProviders) && !(opts.availableProviders instanceof Set)) fail('availableProviders must be an Array or Set', 'invalid_available_providers');
    const seen = new Set(); availList = [];
    for (const item of opts.availableProviders) if (typeof item === 'string' && defined.has(item) && !seen.has(item)) { seen.add(item); availList.push(item); }
  } else availList = Array.from(defined.keys());
  const availSet = new Set(availList), configured = typeof own(providers, 'reviewer') === 'string' ? own(providers, 'reviewer').trim() : '';
  if (configured) {
    const rev = defined.get(configured), revFam = famOf(rev);
    if (!rev || !revFam || !availSet.has(configured)) fail(`configured reviewer "${configured}" is unavailable`, 'reviewer_unavailable');
    if (revFam !== builderFam) return { reviewerName: configured, provider: rev, crossFamily: true, reason: 'configured-cross-family' };
    if (mode === 'auto' || !allowSame) fail('cross-family reviewer is required', 'cross_family_reviewer_required');
    return { reviewerName: configured, provider: rev, crossFamily: false, reason: 'observe-same-family-allowed' };
  }
  for (const name of availList) { const prov = defined.get(name), fam = famOf(prov); if (fam && fam !== builderFam) return { reviewerName: name, provider: prov, crossFamily: true, reason: 'auto-cross-family' }; }
  if (mode === 'auto') fail('cross-family reviewer is required in auto mode', 'cross_family_reviewer_required');
  if (allowSame) {
    const pick = availSet.has(builderName) ? builderName : availList[0];
    if (!pick) fail('no available reviewer provider', 'reviewer_unavailable');
    return { reviewerName: pick, provider: defined.get(pick), crossFamily: false, reason: 'observe-same-family-allowed' };
  }
  if (availList.length === 1 && availList[0] === builderName) return { reviewerName: builderName, provider: builder, crossFamily: false, reason: 'observe-single-provider' };
  fail('cross-family reviewer is required', 'cross_family_reviewer_required');
}

export function buildProviderInvocation(rawOpts = {}) {
  const opts = ownOpts(rawOpts), name = typeof opts.providerName === 'string' ? opts.providerName : '', cfg = opts.providerConfig;
  if (!isObj(cfg)) fail('providerConfig must be a plain object', 'invalid_provider_command');
  let argv = assertValidProviderCommand(name, opts.readOnly === true ? own(cfg, 'read_only_cmd') : own(cfg, 'cmd'));
  const { exe, cmdStart } = unwrapEnvArgv(argv);
  const prompt = opts.prompt, promptVia = own(cfg, 'prompt_via') ?? 'stdin';
  if (typeof prompt !== 'string' || !prompt.trim()) fail('prompt must be a non-empty string', 'empty_prompt');
  if (promptVia !== 'stdin' && promptVia !== 'file') fail('prompt_via must be "stdin" or "file"', 'invalid_provider_command');
  const model = (typeof opts.modelOverride === 'string' && opts.modelOverride) ? opts.modelOverride : (typeof own(cfg, 'model') === 'string' ? own(cfg, 'model') : '');
  if (model) {
    if (hasCtrl(model) || !model.trim() || model.startsWith('-')) fail('invalid provider model', 'invalid_provider_command');
    if (!argv.slice(cmdStart + 1).some(a => a === '--model' || a === '-m' || a.startsWith('--model='))) argv = spliceFlags(argv, ['--model', model], cmdStart);
  }
  if (typeof opts.logFilePath === 'string' && opts.logFilePath) {
    if (hasCtrl(opts.logFilePath) || opts.logFilePath.startsWith('-')) fail('invalid logFilePath', 'invalid_provider_command');
    if (isAgy(name, exe) && !argv.slice(cmdStart + 1).some(a => a === '--log-file' || a.startsWith('--log-file='))) argv = spliceFlags(argv, ['--log-file', opts.logFilePath], cmdStart);
  }
  if (opts.extraArgs !== undefined) {
    if (!Array.isArray(opts.extraArgs) || opts.extraArgs.some(a => typeof a !== 'string' || hasCtrl(a))) fail('extraArgs must be a control-free string array', 'invalid_provider_command');
    if (opts.extraArgs.length) argv = spliceFlags(argv, opts.extraArgs, cmdStart);
  }
  if (promptVia === 'stdin') { const fin = assertValidProviderCommand(name, argv); return { bin: fin[0], args: fin.slice(1), stdinText: prompt, promptFileToCleanup: null }; }
  if (!argv.slice(1).some(a => a.includes('{prompt_file}'))) fail('prompt_via "file" requires "{prompt_file}" in argv[1..]', 'invalid_provider_command');
  const explicit = opts.promptFilePath !== undefined && opts.promptFilePath !== null, target = explicit ? opts.promptFilePath : join(opts.tempDir || tmpdir(), `pdd-prompt-${randomBytes(12).toString('hex')}.txt`);
  if (typeof target !== 'string' || !target || hasCtrl(target)) fail('invalid promptFilePath', 'invalid_provider_command');
  const fd = openSync(target, fsConst.O_WRONLY | fsConst.O_CREAT | (explicit ? fsConst.O_TRUNC : fsConst.O_EXCL) | (fsConst.O_NOFOLLOW ?? 0), 0o600);
  try { writeFileSync(fd, prompt, 'utf8'); } finally { closeSync(fd); }
  chmodSync(target, 0o600);
  try { const fin = assertValidProviderCommand(name, [argv[0], ...argv.slice(1).map(a => a.replaceAll('{prompt_file}', target))]); return { bin: fin[0], args: fin.slice(1), stdinText: '', promptFileToCleanup: target }; }
  catch (err) { try { rmSync(target, { force: true }); } catch {} throw err; }
}

const JSON_START_RE = /^\{\s*["}]/, JSON_KEY_RE = /^\{\s*"(?:\\.|[^"\\\n\r])*"\s*:/, JSON_VAL_PRE_RE = /(?:"\s*:|\[|,)\s*$/, TAIL_TRUNC_RE = /(?:^|[\r\n])\s*\{\s*"(?:\\.|[^"\\\n\r])*"\s*:/;
const isEnclosingJson = (t, p, a) => p >= 0 && JSON_KEY_RE.test(t.slice(p, Math.min(a, p + 512))) && JSON_VAL_PRE_RE.test(t.slice(Math.max(p, a - 256), a));
function scanBalancedJson(text, from, limit, collect = false) {
  const spans = [], st = [], firstLine = [], tail = []; let inStr = false, esc = false, sawSkip = false;
  for (let i = from; i < limit; i += 1) {
    const ch = text[i];
    if (inStr) {
      if (ch === '\n' || ch === '\r') { inStr = false; esc = false; sawSkip = false; }
      else if (esc) esc = false; else if (ch === '\\') esc = true; else if (ch === '"') inStr = false;
      else if (collect && ch === '{' && JSON_START_RE.test(text.slice(i, i + 64))) { if (!sawSkip && JSON_KEY_RE.test(text.slice(i, i + 128))) { sawSkip = true; firstLine.push(i); } tail.push(i); }
    } else if (ch === '\n' || ch === '\r') sawSkip = false;
    else if (ch === '"') inStr = true; else if (ch === '{') st.push(i);
    else if (ch === '}' && st.length) { const a = st.pop(); spans.push([a, i, st.length ? st[st.length - 1] : -1]); }
  }
  for (let k = spans.length - 1, tried = 0; k >= 0 && tried < 64; k -= 1) {
    const [a, b, p] = spans[k]; if (!JSON_START_RE.test(text.slice(a, Math.min(b + 1, a + 64)))) continue;
    tried += 1; const o = tryParseObj(text.slice(a, b + 1));
    if (o) return isEnclosingJson(text, p, a) ? { o: null, start: -1, end: -1, truncated: true, firstLine, tail } : { o, start: a, end: b, truncated: false, firstLine, tail };
  }
  return { o: null, start: -1, end: -1, truncated: false, firstLine, tail };
}
function extractLastJsonObject(text) {
  if (typeof text !== 'string' || !text.trim()) return null;
  const direct = tryParseObj(text.trim()), lastClose = direct ? -1 : text.lastIndexOf('}'); if (direct) return direct; if (lastClose < 0 || TAIL_TRUNC_RE.test(text.slice(lastClose + 1))) return null;
  const first = scanBalancedJson(text, 0, lastClose + 1, true);
  if (first.truncated) return null;
  const hiddenOuter = Boolean(first.o) && [...first.firstLine, ...first.tail.slice(-6)].some(p => p < first.start && isEnclosingJson(text, p, first.start));
  if (first.o && first.end === lastClose && !hiddenOuter) return first.o;
  const cands = [...new Set([...first.firstLine.slice(-6), ...first.tail.slice(-6)])].sort((a, b) => a - b);
  let best = hiddenOuter ? { o: null, end: -1 } : first, truncAt = -1;
  for (const idx of cands) {
    if (truncAt >= 0 && isEnclosingJson(text, truncAt, idx)) continue;
    const r = scanBalancedJson(text, idx, lastClose + 1, false);
    if (r.truncated) { truncAt = idx; if (idx > best.end) best = { o: null, end: -1 }; continue; }
    if (r.o && r.end > best.end) { best = r; if (best.end === lastClose) return best.o; }
  }
  return best.o;
}

function normalizeUsage(u, costOverride = null) {
  if (!isObj(u) && num(costOverride) === null) return null;
  const r = isObj(u) ? u : {};
  const out = { input_tokens: num(r.input_tokens ?? r.prompt_tokens ?? r.input ?? r.prompt), output_tokens: num(r.output_tokens ?? r.completion_tokens ?? r.output ?? r.candidates), thinking_tokens: num(r.thinking_tokens ?? r.reasoning_output_tokens ?? r.thoughts), cache_read_tokens: num(r.cache_read_tokens ?? r.cache_read_input_tokens ?? r.cached_input_tokens ?? r.cached), total_tokens: num(r.total_tokens ?? r.total), cost_usd: num(costOverride ?? r.cost_usd ?? r.total_cost_usd) };
  return Object.values(out).some(v => v !== null) ? out : null;
}

function addUsage(acc, u) {
  const n = normalizeUsage(u); if (!n) return acc; if (!acc) return n;
  const sum = (a, b) => (a === null && b === null ? null : (a ?? 0) + (b ?? 0));
  return { input_tokens: sum(acc.input_tokens, n.input_tokens), output_tokens: sum(acc.output_tokens, n.output_tokens), thinking_tokens: sum(acc.thinking_tokens, n.thinking_tokens), cache_read_tokens: sum(acc.cache_read_tokens, n.cache_read_tokens), total_tokens: sum(acc.total_tokens, n.total_tokens), cost_usd: sum(acc.cost_usd, n.cost_usd) };
}

export function parseProviderOutput(rawOpts = {}) {
  const opts = ownOpts(rawOpts), prov = String(opts.providerName ?? '').trim().toLowerCase(), stdout = typeof opts.stdout === 'string' ? opts.stdout : '', stderr = typeof opts.stderr === 'string' ? opts.stderr : '', exitCode = opts.exitCode === undefined ? 0 : (Number.isInteger(opts.exitCode) ? opts.exitCode : null);
  const provExe = typeof opts.providerExe === 'string' && opts.providerExe.trim() ? normExe(opts.providerExe.trim()) : (Array.isArray(opts.providerArgv) && opts.providerArgv.every(a => typeof a === 'string') ? (() => { try { return unwrapEnvArgv(opts.providerArgv).exe; } catch { return ''; } })() : '');
  const warnings = [], deniedActions = [], msgParts = [], planWarn = PLAN_NO_EFFECT_RE.test(stderr);
  let agyProv = isAgy(prov, provExe), planIgnored = false, conversationId = null, status = exitCode === 0 ? 'ok' : 'error', resultText = null, deltaText = '', numTurns = null, usage = null, fallbackUsage = null, structuredJson = null, frameError = null, recognized = false, malformedLines = 0, sawResult = false;
  if (planWarn) warnings.push(redactOutbound((stderr.split(/\r?\n/).find(l => PLAN_NO_EFFECT_RE.test(l)) || '--mode plan has no effect').trim()));
  const trimmedOut = stdout.trim(), single = tryParseObj(trimmedOut), frames = single ? [single] : [];
  if (!single) for (const line of stdout.split(/\r?\n/)) { const t = line.trim(); if (!t) continue; const o = tryParseObj(t); if (o) frames.push(o); else if (t.startsWith('{') || t.startsWith('[')) malformedLines += 1; }
  for (const f of frames) {
    if (f.event === 'init') { recognized = true; agyProv = true; conversationId = f.conversation_id ?? f.init?.conversation_id ?? conversationId; continue; }
    if (f.event === 'step_update') {
      recognized = true; agyProv = true; const su = isObj(f.step_update) ? f.step_update : f; conversationId = su.conversation_id ?? conversationId;
      if (su.step_type === 'agent_response' && typeof su.text_delta === 'string') deltaText += su.text_delta;
      if (isObj(su.usage)) fallbackUsage = normalizeUsage(su.usage) ?? fallbackUsage; continue;
    }
    if (f.event === 'result' || (agyProv && (Object.hasOwn(f, 'denied_actions') || Object.hasOwn(f, 'num_turns') || (Object.hasOwn(f, 'status') && Object.hasOwn(f, 'response'))))) {
      recognized = true; sawResult = true; const r = f.event === 'result' && isObj(f.result) ? f.result : f;
      conversationId = r.conversation_id ?? f.conversation_id ?? conversationId;
      if (typeof r.status === 'string') status = r.status;
      if (typeof r.response === 'string') resultText = r.response;
      if (num(r.num_turns) !== null) numTurns = r.num_turns;
      if (isObj(r.usage)) usage = normalizeUsage(r.usage) ?? usage;
      if (Array.isArray(r.denied_actions)) deniedActions.push(...r.denied_actions);
      if (r.error) frameError = typeof r.error === 'string' ? r.error : (r.error.message || JSON.stringify(r.error));
      if (typeof r.status === 'string' && !/^(?:success|ok|completed)$/i.test(r.status)) frameError = frameError || `provider status: ${r.status}`; continue;
    }
    if (f.type === 'thread.started') { recognized = true; conversationId = f.thread_id ?? conversationId; continue; }
    if (f.type === 'item.completed' && f.item?.type === 'agent_message') { recognized = true; const t = typeof f.item.text === 'string' ? f.item.text : (Array.isArray(f.item.content) ? f.item.content.map(c => c?.text ?? '').join('') : ''); if (t) msgParts.push(t); continue; }
    if (f.type === 'turn.completed') { recognized = true; numTurns = (numTurns ?? 0) + 1; usage = addUsage(usage, f.usage); continue; }
    if (f.type === 'turn.failed' || f.type === 'error') { recognized = true; status = 'error'; frameError = f.error?.message ?? f.message ?? 'provider turn failed'; continue; }
    if (f.type === 'system' && f.subtype === 'init') { recognized = true; conversationId = f.session_id ?? conversationId; continue; }
    if (f.type === 'assistant') { recognized = true; const c = f.message?.content ?? f.content, t = typeof c === 'string' ? c : (Array.isArray(c) ? c.map(p => (typeof p?.text === 'string' ? p.text : '')).join('') : ''); if (t) msgParts.push(t); continue; }
    if (f.type === 'init' && f.session_id) { recognized = true; conversationId = f.session_id; continue; }
    if (f.role === 'assistant' && typeof f.content === 'string') { recognized = true; if (f.delta === true) deltaText += f.content; else msgParts.push(f.content); continue; }
    if (f.type === 'result' || (prov === 'gemini' && (Object.hasOwn(f, 'response') || Object.hasOwn(f, 'stats')))) {
      recognized = true; sawResult = true; conversationId = f.session_id ?? conversationId;
      if (typeof f.subtype === 'string') status = f.subtype; else if (typeof f.status === 'string') status = f.status;
      if (num(f.num_turns) !== null) numTurns = f.num_turns;
      if (isObj(f.structured_output)) structuredJson = f.structured_output;
      if (typeof f.result === 'string') resultText = f.result; else if (typeof f.response === 'string') resultText = f.response;
      if (f.is_error || (typeof f.subtype === 'string' && f.subtype.startsWith('error')) || f.error) { status = 'error'; frameError = typeof f.error === 'string' ? f.error : (f.error?.message || (typeof f.result === 'string' && f.result) || 'provider error'); }
      if (isObj(f.usage) || num(f.total_cost_usd ?? f.cost_usd) !== null) usage = normalizeUsage(f.usage, f.total_cost_usd ?? f.cost_usd) ?? usage;
      if (isObj(f.stats)) { if (isObj(f.stats.models)) { for (const m of Object.values(f.stats.models)) if (isObj(m?.tokens)) usage = addUsage(usage, m.tokens); } else usage = addUsage(usage, f.stats); }
    }
  }
  if (planWarn && agyProv) { planIgnored = true; frameError = frameError || 'agy --mode plan had no effect'; }
  if (!recognized && single) { structuredJson = single; resultText = typeof single.response === 'string' ? single.response : trimmedOut; }
  const truncatedStream = (recognized && (malformedLines > 0 || (agyProv && !sawResult))) || (!recognized && malformedLines > 0 && (agyProv || (trimmedOut.startsWith('{') && !trimmedOut.includes('\n'))));
  if (truncatedStream) { frameError = frameError || 'malformed or truncated NDJSON stream'; if (/^(?:success|ok|completed)$/i.test(status)) status = 'error'; }
  const streamed = msgParts.length ? (deltaText ? `${msgParts.join('\n')}\n${deltaText}` : msgParts.join('\n')) : deltaText;
  const text = resultText ?? (recognized ? streamed : (streamed || trimmedOut)), json = truncatedStream ? null : (structuredJson ?? extractLastJsonObject(text));
  if (deniedActions.length > 0) { status = 'denied'; frameError = frameError || `provider denied ${deniedActions.length} action(s)`; }
  if (planIgnored) status = 'plan_mode_ignored';
  if (exitCode !== 0 && !deniedActions.length && !planIgnored && (exitCode === null || /^(?:success|ok|completed)$/i.test(status))) status = 'error';
  const ok = exitCode === 0 && deniedActions.length === 0 && !planIgnored && !frameError;
  const rawErr = ok ? null : (frameError || stderr.trim() || (exitCode === null ? 'provider terminated without exit code' : `provider exited with code ${exitCode}`));
  return { ok, text, json, status, conversationId, numTurns, usage: usage ?? fallbackUsage, deniedActions: deniedActions.map(a => JSON.parse(redactJsonLine(a))), warnings, error: rawErr ? redactOutbound(rawErr) : null };
}

export async function runProvider(rawOpts = {}) {
  const opts = ownOpts(rawOpts), name = typeof opts.providerName === 'string' ? opts.providerName : '', cfg = opts.providerConfig;
  const inv = buildProviderInvocation({ providerName: name, providerConfig: cfg, readOnly: opts.readOnly === true, prompt: opts.prompt, promptFilePath: opts.promptFilePath, modelOverride: opts.modelOverride, logFilePath: opts.logFilePath, extraArgs: opts.extraArgs });
  const start = Date.now(), timeoutMs = num(opts.timeoutMs) > 0 ? opts.timeoutMs : DEFAULT_TIMEOUT_MS, maxBytes = num(opts.maxBytes) > 0 ? opts.maxBytes : DEFAULT_MAX_BYTES;
  const graceMs = num(opts.graceMs) > 0 ? Math.min(10_000, Math.max(10, opts.graceMs)) : 500;
  const customSpawn = Boolean(opts.spawnFn), spawnImpl = opts.spawnFn ?? defaultSpawn, killFn = opts.killFn, nativePosix = !customSpawn && process.platform !== 'win32';
  registerEnvSecrets(opts.env);
  try {
    const proc = await new Promise(resolve => {
      let stdout = '', stderr = '', outB = 0, errB = 0, childExited = false, stopped = false, done = false;
      let timedOut = false, aborted = false, outputLimitExceeded = false, spawnErr = null, exitCode = null, exitSignal = null;
      let killTimer = null, reapTimer = null, postExitTimer = null;
      const child = spawnImpl(inv.bin, inv.args, { cwd: opts.cwd ?? process.cwd(), env: opts.env ?? process.env, shell: false, stdio: ['pipe', 'pipe', 'pipe'], detached: process.platform !== 'win32' });
      const pgAlive = () => nativePosix && isGroupAlive(child.pid);
      const sendSig = sig => {
        if (killFn) { if (!childExited) { try { killFn(child.pid, sig); } catch {} } return; }
        if (nativePosix && child.pid > 0) { if (!childExited || isGroupAlive(child.pid)) { try { process.kill(-child.pid, sig); } catch {} } return; }
        if (!childExited) { try { child.kill?.(sig); } catch {} }
      };
      const finish = (code, sig) => {
        clearTimeout(timer); clearTimeout(killTimer); clearTimeout(reapTimer); clearTimeout(postExitTimer);
        killTimer = reapTimer = postExitTimer = null;
        opts.signal?.removeEventListener('abort', onAbort);
        if (!done) { done = true; resolve({ exitCode: code, exitSignal: sig ?? null, stdout, stderr, timedOut, aborted, outputLimitExceeded, spawnErr }); }
      };
      const reapAndFinish = () => {
        child.stdout?.destroy?.(); child.stderr?.destroy?.(); child.stdin?.destroy?.();
        if (!pgAlive()) { finish(exitCode, exitSignal); return; }
        const deadline = Date.now() + 250;
        const poll = () => { if (!pgAlive() || Date.now() >= deadline) finish(exitCode, exitSignal); else reapTimer = setTimeout(poll, 10); };
        reapTimer = setTimeout(poll, 10);
      };
      const stop = () => {
        if (done || killTimer || reapTimer) return;
        stopped = true;
        if (!childExited || pgAlive()) {
          sendSig('SIGTERM');
          killTimer = setTimeout(() => { killTimer = null; if (!childExited || pgAlive()) { sendSig('SIGKILL'); if (exitCode === null && !exitSignal) exitSignal = 'SIGKILL'; } reapAndFinish(); }, graceMs);
        } else reapAndFinish();
      };
      const timer = setTimeout(() => { timedOut = true; stop(); }, timeoutMs);
      const onAbort = () => { aborted = true; stop(); };
      if (opts.signal) { if (opts.signal.aborted) onAbort(); else opts.signal.addEventListener('abort', onAbort, { once: true }); }
      child.stdout?.on('data', c => { const s = String(c); if ((outB += Buffer.byteLength(s)) <= maxBytes) stdout += s; else { outputLimitExceeded = true; stop(); } });
      child.stderr?.on('data', c => { const s = String(c); if ((errB += Buffer.byteLength(s)) <= maxBytes) stderr += s; });
      child.on('error', err => { spawnErr = err; finish(null, null); });
      child.on('exit', (code, sig) => {
        exitCode = code; exitSignal = sig ?? exitSignal; childExited = true;
        if (!pgAlive()) { clearTimeout(killTimer); killTimer = null; if (stopped && !reapTimer && !postExitTimer) postExitTimer = setTimeout(reapAndFinish, graceMs); }
      });
      child.on('close', (code, sig) => {
        if (code !== undefined) exitCode = code;
        if (sig !== undefined && sig !== null) exitSignal = sig;
        if (stopped && pgAlive()) { if (!killTimer && !reapTimer) stop(); return; }
        finish(exitCode, exitSignal);
      });
      child.stdin?.on('error', () => {});
      if (inv.stdinText) child.stdin?.end(inv.stdinText, 'utf8'); else child.stdin?.end();
    });
    const parsed = parseProviderOutput({ providerName: name, providerExe: unwrapEnvArgv([inv.bin, ...inv.args]).exe, stdout: proc.stdout, stderr: proc.stderr, exitCode: proc.exitCode });
    const ok = parsed.ok && proc.exitCode === 0 && !proc.exitSignal && !proc.timedOut && !proc.aborted && !proc.outputLimitExceeded && !proc.spawnErr;
    const status = ok ? parsed.status : (parsed.deniedActions.length || parsed.status === 'plan_mode_ignored' ? parsed.status : (proc.timedOut ? 'timeout' : (proc.aborted ? 'aborted' : (proc.outputLimitExceeded ? 'output_limit_exceeded' : 'error'))));
    const errText = ok ? null : redactOutbound(proc.spawnErr?.message || (proc.timedOut ? `provider timed out after ${timeoutMs}ms` : proc.aborted ? 'provider aborted' : proc.outputLimitExceeded ? `provider output exceeded ${maxBytes} bytes` : proc.exitSignal ? `provider terminated by signal ${proc.exitSignal}` : parsed.error || 'provider failed'));
    return { ...parsed, ok, status, error: errText, provider: name, family: typeof own(cfg, 'family') === 'string' ? own(cfg, 'family') : null, exitCode: proc.exitCode, exitSignal: proc.exitSignal, timedOut: proc.timedOut, aborted: proc.aborted, outputLimitExceeded: proc.outputLimitExceeded, durationMs: Date.now() - start, stdout: proc.stdout, stderr: redactOutbound(proc.stderr) };
  } finally {
    if (inv.promptFileToCleanup) { try { rmSync(inv.promptFileToCleanup, { force: true }); } catch {} }
  }
}
