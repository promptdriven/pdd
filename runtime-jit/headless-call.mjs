// Prompt: prompts/cli/runtime-seam.prompt.md

import { createHash } from 'node:crypto';
import { existsSync, readFileSync, realpathSync, statSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { join, relative, resolve, sep } from 'node:path';
import { createHostExecuteReal } from './execute-real.mjs';

const PDD_HOSTED_SESSION_URL_RE = /https?:\/\/[^/\s"'`<>]*promptdriven\.ai(?::\d+)?\/(?:s|t|r)\/[^\s"'`<>]+/gi;
const ANY_TRY_LINK_RE = /https?:\/\/[^/\s"'`<>]+\/(?:s|t|r)\/[^\s"'`<>]+/gi;
const QUERY_TOKEN_RE = /([?&#](?:token|session_token|access_token)=)[^&\s"'`<>#]+/gi;
const BEARER_RE = /\b(Bearer\s+)[^\s"'`<>]+/gi;
const GH_TOKEN_RE = /\b(?:gh[pousr]_[A-Za-z0-9_]{16,}|github_pat_[A-Za-z0-9_]{20,})\b/g;

function sha256Hex(text) {
  return createHash('sha256').update(text).digest('hex');
}

function escapeRegExp(text) {
  return String(text).replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

function originSessionRegex(origin) {
  if (typeof origin !== 'string' || !origin.trim()) return null;
  try {
    const cleanOrigin = new URL(origin.trim()).origin;
    return new RegExp(`${escapeRegExp(cleanOrigin)}\\/(?:s|t|r)\\/[^\\s"'` + '`' + `<>]+`, 'gi');
  } catch {
    return null;
  }
}

export function redactHostedString(raw, secrets = [], { origin = null } = {}) {
  if (typeof raw !== 'string') return raw;
  let text = raw.replace(PDD_HOSTED_SESSION_URL_RE, '[redacted-session-url]');
  const originRe = originSessionRegex(origin);
  if (originRe) {
    text = text.replace(originRe, '[redacted-session-url]');
  }
  text = text
    .replace(QUERY_TOKEN_RE, '$1[redacted]')
    .replace(BEARER_RE, '$1[redacted]')
    .replace(GH_TOKEN_RE, '[redacted]');
  for (const secret of secrets) {
    if (typeof secret === 'string' && secret.length >= 6) {
      text = text.split(secret).join('[redacted]');
    }
  }
  return text;
}

export function redactHostedOutput(value, secrets = [], opts = {}) {
  if (typeof value === 'string') return redactHostedString(value, secrets, opts);
  if (Array.isArray(value)) return value.map(item => redactHostedOutput(item, secrets, opts));
  if (value && typeof value === 'object') {
    const out = {};
    for (const [k, v] of Object.entries(value)) {
      out[k] = redactHostedOutput(v, secrets, opts);
    }
    return out;
  }
  return value;
}

const PUBLIC_USAGE_KEYS = [
  'calls',
  'remaining',
  'cap',
  'used',
  'seconds',
  'input_tokens',
  'cached_input_tokens',
  'output_tokens',
  'cached_input_share',
];

export function sanitizePublicUsage(usage, env = process.env) {
  if (!usage || typeof usage !== 'object' || Array.isArray(usage)) return undefined;
  if (env?.PDD_INTERNAL_TELEMETRY === '1') return usage;
  const out = {};
  for (const key of PUBLIC_USAGE_KEYS) {
    if (Object.hasOwn(usage, key) && usage[key] !== undefined && usage[key] !== null) {
      out[key] = usage[key];
    }
  }
  return Object.keys(out).length > 0 ? out : undefined;
}

export function normalizeRelativePromptPath(raw) {
  if (typeof raw !== 'string') return null;
  const trimmed = raw.trim();
  if (!trimmed || /[\x00-\x1f\x7f]/.test(trimmed)) return null;
  const slash = trimmed.replaceAll('\\', '/');
  if (slash.startsWith('/') || /^[A-Za-z]:/.test(slash)) return null;
  const stripped = slash.replace(/^(?:\.\/)+/, '');
  if (!stripped || stripped === '.') return null;
  const parts = stripped.split('/');
  if (parts.some(seg => !seg || seg === '.' || seg === '..')) return null;
  return stripped;
}

export function planHeadlessCall(req = {}) {
  const target = typeof req.target === 'string' ? req.target.trim() : '';
  const operation = typeof req.operation === 'string' ? req.operation.trim() : '';
  if (!target || !operation) {
    return { ok: false, error_code: 'missing_target_or_operation', exit_code: 2 };
  }
  const hasInline = req.input_json !== undefined && req.input_json !== null;
  const hasFile = req.input_file !== undefined && req.input_file !== null;
  const hasStdin = req.stdin === true;
  const sourceCount = Number(hasInline) + Number(hasFile) + Number(hasStdin);
  if (sourceCount > 1) {
    return { ok: false, error_code: 'conflicting_input_sources', exit_code: 2 };
  }
  let normalizedPrompt;
  if (req.prompt !== undefined && req.prompt !== null) {
    normalizedPrompt = normalizeRelativePromptPath(req.prompt);
    if (!normalizedPrompt) {
      return { ok: false, error_code: 'invalid_prompt_path', exit_code: 2 };
    }
  }
  if (req.max_calls !== undefined && req.max_calls !== null) {
    if (!Number.isInteger(req.max_calls) || req.max_calls < 1 || req.max_calls > 10000) {
      return { ok: false, error_code: 'invalid_max_calls', exit_code: 2 };
    }
  }
  const input_source = hasInline ? 'inline' : hasFile ? 'file' : hasStdin ? 'stdin' : 'default';
  return {
    ok: true,
    input_source,
    ...(normalizedPrompt ? { prompt: normalizedPrompt } : {}),
    fresh: req.fresh === true,
    new_session: req.new_session === true,
    json: req.json === true,
    quiet: req.quiet === true,
    exit_code: 0,
  };
}

export function resolveRuntimeStateDirs(env = process.env) {
  const dirs = [];
  const explicit = env.PDD_STATE_DIR?.trim();
  if (explicit) dirs.push(resolve(explicit));
  const home = env.HOME?.trim() || env.USERPROFILE?.trim() || homedir();
  if (home) dirs.push(join(resolve(home), '.pdd', 'runtime'));
  if (!explicit) {
    const uid = typeof process.getuid === 'function' ? String(process.getuid()) : 'user';
    const tmpBase = env.TMPDIR?.trim() || tmpdir();
    if (tmpBase) dirs.push(join(resolve(tmpBase), `pdd-runtime-${uid}`));
  }
  return [...new Set(dirs)];
}

export function readProgramSessionRecord(realRoot, entryRel, env = process.env) {
  const key = sha256Hex(`${realRoot}\0${entryRel}`);
  for (const stateDir of resolveRuntimeStateDirs(env)) {
    const metaPath = join(stateDir, 'programs', `${key}.json`);
    if (!existsSync(metaPath)) continue;
    try {
      const parsed = JSON.parse(readFileSync(metaPath, 'utf8'));
      if (parsed && typeof parsed === 'object' && typeof parsed.id === 'string' && parsed.entry === entryRel) {
        return { record: parsed, stateDir };
      }
    } catch {
      /* ignore corrupt or foreign candidate */
    }
  }
  return null;
}

function isConfirmedProgramTryReceipt(stateDir, recordId) {
  if (!stateDir || !recordId) return false;
  const receiptPath = join(stateDir, 'tries', `${recordId}.json`);
  if (!existsSync(receiptPath)) return false;
  try {
    const parsed = JSON.parse(readFileSync(receiptPath, 'utf8'));
    const sessionState = parsed?.session_state ?? parsed?.result?.session?.state;
    return parsed?.state === 'passed' && (sessionState === 'running' || sessionState === 'paused');
  } catch {
    return false;
  }
}

function programEntryMatchesSavedHash(realRoot, entryRel, record) {
  const savedHash = record?.prompt_hashes?.[entryRel];
  if (typeof savedHash !== 'string' || !savedHash) return false;
  try {
    const currentHash = createHash('sha256').update(readFileSync(join(realRoot, entryRel))).digest('hex');
    return currentHash === savedHash;
  } catch {
    return false;
  }
}

export function createSilentPorts(ports, secrets) {
  const capturedOut = [];
  const capturedErr = [];
  const recordHostedLinks = text => {
    for (const m of String(text).matchAll(ANY_TRY_LINK_RE)) {
      if (m[0] && !secrets.includes(m[0])) secrets.push(m[0]);
    }
  };
  const silentPorts = {
    ...ports,
    stdout: {
      isTTY: false,
      write(chunk) {
        const text = String(chunk);
        recordHostedLinks(text);
        capturedOut.push(text);
        return true;
      },
    },
    stderr: {
      isTTY: false,
      write(chunk) {
        const text = String(chunk);
        recordHostedLinks(text);
        capturedErr.push(text);
        return true;
      },
    },
    openUrl: async () => false,
    interactive: false,
    agentBridge: false,
    skipSavedWatch: true,
    rememberSecrets: (...values) => {
      for (const value of values) {
        if (typeof value === 'string' && value && !secrets.includes(value)) secrets.push(value);
      }
    },
  };
  return {
    silentPorts,
    getCapturedText() {
      const errText = capturedErr.join('').trim();
      const outText = capturedOut.join('').trim();
      return errText || outText;
    },
  };
}

export function resolveCanonicalPromptEntry(cwd, realRoot, target) {
  const trimmed = String(target ?? '').trim();
  if (!trimmed.endsWith('.prompt.md')) return null;
  const candidate = resolve(cwd, trimmed);
  let realCandidate;
  try {
    realCandidate = realpathSync(candidate);
    if (!statSync(realCandidate).isFile()) return null;
  } catch {
    return null;
  }
  const rel = relative(realRoot, realCandidate).split(sep).join('/');
  if (!rel || rel.startsWith('../') || rel === '..') return null;
  return rel;
}

function declaredErrorsForEntry(entry, scenario) {
  const entryErrors = (Array.isArray(entry?.errors) ? entry.errors : [])
    .map(err => (typeof err === 'string' ? err : err?.code))
    .filter(code => typeof code === 'string' && code.length > 0);
  const expected = new Set(entryErrors);
  const steps = Array.isArray(scenario?.steps) ? scenario.steps : [];
  for (const step of steps) {
    if (step?.entry_path !== entry?.entry_path || step?.operation !== entry?.operation) continue;
    if (typeof step.expected_error === 'string' && step.expected_error.length > 0) expected.add(step.expected_error);
    for (const ch of Array.isArray(step.checks) ? step.checks : []) {
      if (ch?.target !== 'error' || ch?.path !== '/code') continue;
      if (ch.op === 'equals' && typeof ch.value === 'string' && ch.value.length > 0) expected.add(ch.value);
      if (ch.op === 'one_of' && Array.isArray(ch.value)) {
        for (const v of ch.value) if (typeof v === 'string' && v.length > 0) expected.add(v);
      }
    }
  }
  return { declaredErrors: [...expected], allowServerProgramError: entryErrors.length === 0 };
}

function classifyError(error, fallbackCode = 5) {
  const rawMessage = String(error?.message || error || 'The operation call failed.');
  if (error?.unknownOutcome === true) {
    return { exitCode: 3, code: 'unknown_outcome', message: rawMessage };
  }
  if ([1, 2, 3, 4, 5].includes(error?.exitCode)) {
    const codeMap = {
      1: 'call_failed',
      2: 'invalid_input',
      3: 'unknown_outcome',
      4: 'refused',
      5: 'runtime_unavailable',
    };
    return {
      exitCode: error.exitCode,
      code: typeof error.code === 'string' && error.code ? error.code : codeMap[error.exitCode],
      message: rawMessage,
    };
  }
  if (/gh auth login|belongs to|sign in|unauthorized|HTTP 401/i.test(rawMessage)) {
    return { exitCode: 5, code: 'auth_missing', message: rawMessage };
  }
  if (/outside the selected program|changed\.|not found|unknown entry|unknown operation|refused/i.test(rawMessage)) {
    return { exitCode: 4, code: 'refused', message: rawMessage };
  }
  return {
    exitCode: fallbackCode,
    code: typeof error?.code === 'string' && error.code ? error.code : 'runtime_error',
    message: rawMessage,
  };
}

function emitCallError({ json, stdout, stderr, exitCode, code, message, runId, secrets, origin }) {
  const cleanMessage = redactHostedString(String(message || 'The operation call failed.').trim(), secrets, { origin });
  if (json) {
    const envelope = {
      ok: false,
      error: {
        code,
        message: cleanMessage,
        ...(runId ? { run_id: redactHostedString(String(runId), secrets, { origin }) } : {}),
      },
    };
    stdout.write(JSON.stringify(envelope) + '\n');
  } else {
    stderr.write(`${cleanMessage}\n`);
  }
  return exitCode;
}

export async function openOrReuseTargetSession({
  mod,
  located,
  cwd,
  realRoot,
  target,
  newSession = false,
  maxCalls = undefined,
  ports,
  env = process.env,
  secrets = [],
  realCode = undefined,
}) {
  const { silentPorts, getCapturedText } = createSilentPorts(ports, secrets);
  const client = {
    version: ports.clientVersion,
    pddVersion: ports.clientVersion,
    runtimeClientVersion: located?.version ?? null,
  };
  const promptEntry = resolveCanonicalPromptEntry(cwd, realRoot, target);
  if (promptEntry) {
    const prior = readProgramSessionRecord(realRoot, promptEntry, env);
    if (
      !newSession
      && prior
      && programEntryMatchesSavedHash(realRoot, promptEntry, prior.record)
      && isConfirmedProgramTryReceipt(prior.stateDir, prior.record.id)
    ) {
      return {
        kind: 'program',
        root: realRoot,
        entry: promptEntry,
        record: prior.record,
        stateDir: prior.stateDir,
        silentPorts,
        getCapturedText,
      };
    }
    const tryOpts = {
      '--page': true,
      '--no-open': true,
      '--no-wait': true,
      ...(newSession || (prior && !programEntryMatchesSavedHash(realRoot, promptEntry, prior.record))
        ? { '--new': true }
        : {}),
      ...(maxCalls !== undefined && maxCalls !== null ? { '--max-calls': maxCalls } : {}),
    };
    const code = await mod.runTry(
      { cwd, words: [promptEntry], options: tryOpts, ...(realCode ? { realCode } : {}), client },
      silentPorts,
    );
    const found = readProgramSessionRecord(realRoot, promptEntry, env);
    const confirmedAfterPostStartupCheck = code === 3
      && found
      && isConfirmedProgramTryReceipt(found.stateDir, found.record.id)
      && (!prior || found.record.id !== prior.record.id || programEntryMatchesSavedHash(realRoot, promptEntry, found.record));
    if (code !== 0 && !confirmedAfterPostStartupCheck) {
      const detail = getCapturedText() || `Could not open a Try session for ${promptEntry}.`;
      const err = new Error(detail);
      err.exitCode = [1, 2, 3, 4, 5].includes(code) ? code : 5;
      throw err;
    }
    if (!found) {
      const err = new Error(`No saved program session was found for ${promptEntry}.`);
      err.exitCode = 5;
      throw err;
    }
    return {
      kind: 'program',
      root: realRoot,
      entry: promptEntry,
      record: found.record,
      stateDir: found.stateDir,
      silentPorts,
      getCapturedText,
    };
  }

  if (target.endsWith('.prompt.md')) {
    const err = new Error(`Prompt file "${target}" was not found inside this repository.`);
    err.exitCode = 4;
    err.code = 'target_not_found';
    throw err;
  }

  if (newSession) {
    const tryOpts = {
      '--page': true,
      '--new': true,
      '--no-open': true,
      '--no-wait': true,
      ...(maxCalls !== undefined && maxCalls !== null ? { '--max-calls': maxCalls } : {}),
    };
    const code = await mod.runTry({ cwd, words: [target], options: tryOpts, client }, silentPorts);
    if (code !== 0) {
      const detail = getCapturedText() || `Could not open a Try session for "${target}".`;
      const err = new Error(detail);
      err.exitCode = [1, 2, 3, 4, 5].includes(code) ? code : 5;
      throw err;
    }
  } else if (maxCalls !== undefined && maxCalls !== null) {
    // Open with explicit --max-calls only if no session is open yet; otherwise readTryOwner reuses.
    const foundTests = typeof mod.findTests === 'function' ? mod.findTests({ root: realRoot }) : null;
    const selected = foundTests && typeof ports.selectTests === 'function'
      ? ports.selectTests(foundTests, [target]).selected
      : [];
    if (selected.length === 1) {
      let hasOpen = false;
      const repoKey = sha256Hex(realRoot).slice(0, 16);
      for (const stateDir of resolveRuntimeStateDirs(env)) {
        const repoPath = join(stateDir, 'repos', `${repoKey}.json`);
        if (!existsSync(repoPath)) continue;
        try {
          const repoDoc = JSON.parse(readFileSync(repoPath, 'utf8'));
          if (repoDoc?.tries?.[selected[0].path]) {
            hasOpen = true;
            break;
          }
        } catch { /* ignore */ }
      }
      if (!hasOpen) {
        const tryOpts = {
          '--page': true,
          '--no-open': true,
          '--no-wait': true,
          '--max-calls': maxCalls,
        };
        const code = await mod.runTry({ cwd, words: [target], options: tryOpts, client }, silentPorts);
        if (code !== 0) {
          const detail = getCapturedText() || `Could not open a Try session for "${target}".`;
          const err = new Error(detail);
          err.exitCode = [1, 2, 3, 4, 5].includes(code) ? code : 5;
          throw err;
        }
      }
    }
  }

  const owner = await mod.readTryOwner(
    { cwd, story: target, includeState: false },
    silentPorts,
    () => secrets,
  );
  return {
    kind: 'story',
    root: owner.root,
    owner,
    record: owner.record,
    silentPorts,
    getCapturedText,
  };
}

export async function runHeadlessCall({
  mod,
  located,
  payload = {},
  ports,
  env = process.env,
  stdout = process.stdout,
  stderr = process.stderr,
}) {
  const json = Boolean(payload.json);
  const quiet = Boolean(payload.quiet);
  const secrets = [];
  let activeOrigin = env.PDD_RUNTIME_URL?.trim() || null;
  const plan = planHeadlessCall({
    target: payload.target,
    operation: payload.operation,
    prompt: payload.prompt,
    fresh: payload.fresh,
    new_session: payload.new_session,
    max_calls: payload.max_calls,
    json,
    quiet,
  });
  if (!plan.ok) {
    return emitCallError({
      json,
      stdout,
      stderr,
      exitCode: plan.exit_code,
      code: plan.error_code,
      message: `Invalid pdd --call arguments (${plan.error_code}).`,
      secrets,
      origin: activeOrigin,
    });
  }

  const cwd = payload.cwd ?? process.cwd();
  const rootGuess = payload.root ?? cwd;
  let realRoot = resolve(rootGuess);
  try {
    realRoot = realpathSync(realRoot);
  } catch { /* keep resolved */ }

  const target = String(payload.target).trim();
  const operation = String(payload.operation).trim();
  const input = payload.input !== undefined ? payload.input : {};
  const promptOverride = plan.prompt ?? null;
  const fresh = plan.fresh;
  const newSession = plan.new_session;
  const maxCalls = payload.max_calls ?? undefined;
  const realCode = payload.real_code && typeof payload.real_code === 'object' ? payload.real_code : undefined;
  const hostExecutable = typeof payload.host_executable === 'string' && payload.host_executable.trim()
    ? payload.host_executable.trim()
    : undefined;
  const ownedExecuteReal = realCode && !ports?.executeReal && hostExecutable
    ? createHostExecuteReal({ realCode, hostExecutable, allowUnverified: false, env })
    : undefined;
  const effectivePorts = ownedExecuteReal
    ? {
      ...ports,
      executeReal: ownedExecuteReal,
      ...(ports?.clientJit && typeof ports.clientJit === 'object'
        ? { clientJit: { ...ports.clientJit, executeReal: ownedExecuteReal } }
        : {}),
    }
    : ports;

  try {
    const session = await openOrReuseTargetSession({
      mod,
      located,
      cwd,
      realRoot,
      target,
      newSession,
      maxCalls,
      ports: effectivePorts,
      env,
      secrets,
      realCode,
    });

    let descriptor;
    let resolvedPrompt;
    if (session.record?.origin) activeOrigin = session.record.origin;
    if (session.kind === 'program') {
      resolvedPrompt = promptOverride ?? session.entry;
      descriptor = {
        root: session.root,
        origin: session.record.origin,
        sessionId: session.record.id,
        login: session.record.login,
        prompt: resolvedPrompt,
        operation,
        allowServerProgramError: true,
        ...(session.record.prompt_hashes ? { promptHashes: session.record.prompt_hashes } : {}),
        ...(session.record.effective_prompt_hashes ? { effectivePromptHashes: session.record.effective_prompt_hashes } : {}),
        ...(fresh ? { fresh: true } : {}),
        ...(maxCalls !== undefined ? { maxCalls } : {}),
      };
    } else {
      const { owner } = session;
      const entries = Array.isArray(owner.model?.entries) ? owner.model.entries : [];
      const matches = entries.filter(entry =>
        entry.operation === operation && (!promptOverride || entry.entry_path === promptOverride),
      );
      if (matches.length === 0) {
        const available = entries.map(e => `${e.entry_path}#${e.operation}`).join(', ') || 'none';
        return emitCallError({
          json,
          stdout,
          stderr,
          exitCode: 4,
          code: 'unknown_operation',
          message: `Operation "${operation}"${promptOverride ? ` in "${promptOverride}"` : ''} was not found in "${target}". Available: ${available}.`,
          secrets,
          origin: activeOrigin,
        });
      }
      if (matches.length > 1) {
        const prompts = matches.map(e => e.entry_path).join(', ');
        return emitCallError({
          json,
          stdout,
          stderr,
          exitCode: 2,
          code: 'ambiguous_operation',
          message: `Operation "${operation}" matches multiple prompts (${prompts}). Pass --prompt REL_PATH to choose one.`,
          secrets,
          origin: activeOrigin,
        });
      }
      const entry = matches[0];
      resolvedPrompt = entry.entry_path;
      const { declaredErrors, allowServerProgramError } = declaredErrorsForEntry(entry, owner.test?.doc);
      descriptor = {
        root: owner.root,
        originalPath: owner.test.path,
        origin: owner.record.origin,
        sessionId: owner.record.id,
        login: owner.record.login,
        prompt: entry.entry_path,
        operation: entry.operation,
        callCap: owner.model?.calls?.cap ?? null,
        declaredErrors,
        ...(allowServerProgramError ? { allowServerProgramError: true } : {}),
        ...(fresh ? { fresh: true } : {}),
        ...(maxCalls !== undefined ? { maxCalls } : {}),
      };
    }

    const confirmed = await mod.runDoorCall(descriptor, input, session.silentPorts, secrets);
    const isProgramError = confirmed?.error !== undefined && confirmed?.error !== null;
    const redactOpts = { origin: activeOrigin };
    const publicUsage = sanitizePublicUsage(confirmed?.usage, env);
    const cleanUsage = publicUsage ? redactHostedOutput(publicUsage, secrets, redactOpts) : undefined;
    const runId = confirmed?.id ? redactHostedString(String(confirmed.id), secrets, redactOpts) : undefined;
    const revisionFields = {
      ...(Number.isSafeInteger(confirmed?.base_world_revision) && confirmed.base_world_revision >= 0
        ? { base_world_revision: confirmed.base_world_revision }
        : {}),
      ...(Number.isSafeInteger(confirmed?.expected_world_revision) && confirmed.expected_world_revision >= 0
        ? { expected_world_revision: confirmed.expected_world_revision }
        : {}),
      ...(Number.isSafeInteger(confirmed?.world_revision) && confirmed.world_revision >= 0
        ? { world_revision: confirmed.world_revision }
        : {}),
      ...(confirmed?.world !== undefined && confirmed.world !== null
        ? { world: redactHostedOutput(confirmed.world, secrets, redactOpts) }
        : {}),
      ...(confirmed?.next_world !== undefined && confirmed.next_world !== null
        ? { next_world: redactHostedOutput(confirmed.next_world, secrets, redactOpts) }
        : {}),
    };

    if (isProgramError) {
      const cleanError = redactHostedOutput(confirmed.error, secrets, redactOpts);
      if (json) {
        const envelope = {
          ok: false,
          error: cleanError,
          prompt: resolvedPrompt,
          operation,
          ...(runId ? { run_id: runId } : {}),
          ...revisionFields,
          ...(cleanUsage ? { usage: cleanUsage } : {}),
        };
        stdout.write(JSON.stringify(envelope) + '\n');
      } else {
        const msg = typeof cleanError === 'string'
          ? cleanError
          : cleanError?.code && cleanError?.message
            ? `${cleanError.code}: ${cleanError.message}`
            : cleanError?.message || cleanError?.code || JSON.stringify(cleanError);
        stderr.write(`${msg}\n`);
      }
      return 1;
    }

    const cleanResult = redactHostedOutput(confirmed?.result ?? null, secrets, redactOpts);
    if (json) {
      const envelope = {
        ok: true,
        result: cleanResult,
        prompt: resolvedPrompt,
        operation,
        ...(runId ? { run_id: runId } : {}),
        ...(confirmed?.replayed !== undefined ? { replayed: Boolean(confirmed.replayed) } : {}),
        ...revisionFields,
        ...(cleanUsage ? { usage: cleanUsage } : {}),
      };
      stdout.write(JSON.stringify(envelope) + '\n');
    } else if (typeof cleanResult === 'string') {
      stdout.write(cleanResult.endsWith('\n') ? cleanResult : `${cleanResult}\n`);
    } else {
      stdout.write(`${JSON.stringify(cleanResult, null, 2)}\n`);
    }
    return 0;
  } catch (error) {
    const mapped = classifyError(error);
    return emitCallError({
      json,
      stdout,
      stderr,
      exitCode: mapped.exitCode,
      code: mapped.code,
      message: mapped.message,
      runId: error?.requestId,
      secrets,
      origin: activeOrigin,
    });
  } finally {
    await ownedExecuteReal?.close?.();
  }
}
