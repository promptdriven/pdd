// Prompt: prompts/cli/runtime-seam.prompt.md

import { createHash, randomBytes, randomUUID } from 'node:crypto';
import { spawn, spawnSync } from 'node:child_process';
import fs, {
  closeSync, existsSync, lstatSync, mkdirSync, mkdtempSync, openSync, readFileSync, realpathSync,
  renameSync, rmSync, statSync, unlinkSync, writeFileSync,
} from 'node:fs';
import { createRequire, syncBuiltinESMExports } from 'node:module';
import { homedir, tmpdir } from 'node:os';
import { basename, dirname, isAbsolute, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));
const TRY_DOORS_URL = pathToFileURL(join(HERE, 'try-doors.mjs')).href;
const RUNNER_PATH = fileURLToPath(import.meta.url);
const LOCK_STALE_MS = 10 * 60 * 1000;

// ---------------------------------------------------------------------------
// SemVer parsing and comparison (handles X.Y.Z and prerelease identifiers)
// ---------------------------------------------------------------------------

export function parseSemver(raw) {
  if (typeof raw !== 'string') return null;
  const trimmed = raw.trim().replace(/^v/i, '');
  const match = /^(\d+)\.(\d+)\.(\d+)(?:-([0-9A-Za-z.-]+))?(?:\+[0-9A-Za-z.-]+)?$/.exec(trimmed);
  if (!match) return null;
  return {
    major: Number(match[1]),
    minor: Number(match[2]),
    patch: Number(match[3]),
    prerelease: match[4] ? match[4].split('.') : [],
    raw: trimmed,
  };
}

export function compareSemver(aRaw, bRaw) {
  const a = typeof aRaw === 'object' && aRaw !== null ? aRaw : parseSemver(aRaw);
  const b = typeof bRaw === 'object' && bRaw !== null ? bRaw : parseSemver(bRaw);
  if (!a && !b) return 0;
  if (!a) return -1;
  if (!b) return 1;
  for (const k of ['major', 'minor', 'patch']) {
    if (a[k] !== b[k]) return a[k] > b[k] ? 1 : -1;
  }
  const ap = a.prerelease;
  const bp = b.prerelease;
  if (ap.length === 0 && bp.length === 0) return 0;
  if (ap.length === 0) return 1;
  if (bp.length === 0) return -1;
  const len = Math.max(ap.length, bp.length);
  for (let i = 0; i < len; i += 1) {
    if (i >= ap.length) return -1;
    if (i >= bp.length) return 1;
    const ai = ap[i];
    const bi = bp[i];
    if (ai === bi) continue;
    const aNum = /^\d+$/.test(ai);
    const bNum = /^\d+$/.test(bi);
    if (aNum && bNum) return Number(ai) > Number(bi) ? 1 : -1;
    if (aNum) return -1;
    if (bNum) return 1;
    return ai > bi ? 1 : -1;
  }
  return 0;
}

export function isHigherSemver(candidate, active) {
  const c = parseSemver(candidate);
  const a = parseSemver(active);
  if (!c) return false;
  if (!a) return true;
  return compareSemver(c, a) > 0;
}

// ---------------------------------------------------------------------------
// Managed ~/.pdd/runtime-client/ resolution & atomic refresh
// ---------------------------------------------------------------------------

export function managedRuntimeClientBase(env = process.env) {
  const override = env.PDD_RUNTIME_CLIENT_HOME?.trim();
  if (override) return resolve(override);
  const home = env.HOME?.trim() || env.USERPROFILE?.trim() || homedir();
  return join(resolve(home), '.pdd', 'runtime-client');
}

export function validateRuntimeClientDir(dir) {
  if (!dir) return null;
  const root = resolve(dir);
  const pkgPath = join(root, 'package.json');
  const indexPath = join(root, 'src', 'index.mjs');
  const runtimeIndexPath = join(root, 'src', 'runtime', 'index.mjs');
  if (!existsSync(pkgPath) || !existsSync(indexPath) || !existsSync(runtimeIndexPath)) return null;
  try {
    const pkg = JSON.parse(readFileSync(pkgPath, 'utf8'));
    if (pkg?.name !== '@promptdriven/runtime-client') return null;
    const parsed = parseSemver(pkg?.version);
    if (!parsed) return null;
    return { dir: root, version: parsed.raw };
  } catch {
    return null;
  }
}

export function findManagedRuntimeClient(env = process.env) {
  const base = managedRuntimeClientBase(env);
  for (const rel of [
    join(base, 'current', 'node_modules', '@promptdriven', 'runtime-client'),
    join(base, 'current'),
  ]) {
    const valid = validateRuntimeClientDir(rel);
    if (valid) return { ...valid, source: 'managed' };
  }
  return null;
}

function resolvePackageDir(pkgRoot) {
  try {
    const entry = pkgRoot
      ? createRequire(join(resolve(pkgRoot), 'package.json')).resolve('@promptdriven/runtime-client')
      : fileURLToPath(import.meta.resolve('@promptdriven/runtime-client'));
    return resolve(dirname(entry), '..');
  } catch {
    return null;
  }
}

export function findBundledRuntimeClient(env = process.env) {
  const candidates = [];
  const seen = new Set();
  const add = (source, dir) => {
    if (!dir) return;
    const abs = resolve(dir);
    if (seen.has(abs)) return;
    seen.add(abs);
    candidates.push([source, abs]);
  };
  add('vendor', join(HERE, 'vendor', 'runtime-client'));
  if (env.PDD_PACKAGE_ROOT) {
    add('package', resolvePackageDir(env.PDD_PACKAGE_ROOT));
    add('package', join(env.PDD_PACKAGE_ROOT, 'node_modules', '@promptdriven', 'runtime-client'));
  }
  add('package', resolvePackageDir());
  add('package', join(HERE, '..', 'node_modules', '@promptdriven', 'runtime-client'));
  for (const [source, dir] of candidates) {
    const valid = validateRuntimeClientDir(dir);
    if (valid) return { ...valid, source };
  }
  return null;
}

/**
 * Resolution priority:
 * 1. Explicit PDD_RUNTIME_CLIENT_PATH env override (fail-closed if set and invalid)
 * 2. Pre-resolved PDD_RESOLVED_RUNTIME_CLIENT_DIR from Rust manager
 * 3. Higher SemVer between managed ~/.pdd/runtime-client/current and bundled @promptdriven/runtime-client
 */
export function resolveRuntimeClientLocation(env = process.env) {
  const explicit = env.PDD_RUNTIME_CLIENT_PATH?.trim();
  if (explicit) {
    const valid = validateRuntimeClientDir(explicit);
    return valid ? { ...valid, source: 'env' } : null;
  }
  const preResolved = env.PDD_RESOLVED_RUNTIME_CLIENT_DIR?.trim();
  if (preResolved) {
    const valid = validateRuntimeClientDir(preResolved);
    if (valid) return { ...valid, source: env.PDD_RESOLVED_RUNTIME_CLIENT_SOURCE || 'resolved' };
  }
  const managed = findManagedRuntimeClient(env);
  const bundled = findBundledRuntimeClient(env);
  if (managed && bundled) {
    return compareSemver(managed.version, bundled.version) > 0 ? managed : bundled;
  }
  return managed ?? bundled ?? null;
}

function isPidAlive(pid) {
  if (!Number.isInteger(pid) || pid <= 0) return false;
  try {
    process.kill(pid, 0);
    return true;
  } catch (err) {
    return err?.code === 'EPERM';
  }
}

function acquireRefreshLock(baseDir) {
  mkdirSync(baseDir, { recursive: true, mode: 0o700 });
  const lockPath = join(baseDir, 'refresh.lock');
  for (let attempt = 0; attempt < 2; attempt += 1) {
    try {
      const fd = openSync(lockPath, 'wx', 0o600);
      writeFileSync(fd, JSON.stringify({ pid: process.pid, at: Date.now() }) + '\n');
      closeSync(fd);
      return () => { try { unlinkSync(lockPath); } catch { /* already gone */ } };
    } catch (err) {
      if (err?.code !== 'EEXIST') return null;
      let stale = false;
      try {
        const stat = statSync(lockPath);
        const ageMs = Date.now() - stat.mtimeMs;
        const parsed = JSON.parse(readFileSync(lockPath, 'utf8'));
        stale = !isPidAlive(parsed?.pid) || ageMs > LOCK_STALE_MS;
      } catch {
        stale = true;
      }
      if (!stale) return null;
      try { unlinkSync(lockPath); } catch { return null; }
    }
  }
  return null;
}

export function refreshManagedRuntimeClient({ env = process.env, spec = '@promptdriven/runtime-client@latest' } = {}) {
  const baseDir = managedRuntimeClientBase(env);
  const release = acquireRefreshLock(baseDir);
  if (!release) {
    return { ok: false, skipped: true, reason: 'lock-busy', active: resolveRuntimeClientLocation(env) };
  }
  const nonce = randomBytes(6).toString('hex');
  const staging = join(baseDir, `.staging-${process.pid}-${nonce}`);
  const current = join(baseDir, 'current');
  const previous = join(baseDir, `.prev-${process.pid}-${nonce}`);
  try {
    mkdirSync(staging, { recursive: true, mode: 0o700 });
    const npmBin = env.PDD_NPM_BIN?.trim() || (process.platform === 'win32' ? 'npm.cmd' : 'npm');
    const res = spawnSync(
      npmBin,
      ['install', '--no-audit', '--no-fund', '--ignore-scripts', '--prefix', staging, spec],
      { encoding: 'utf8', env, timeout: 120_000, stdio: ['ignore', 'pipe', 'pipe'] },
    );
    if (res.error || res.status !== 0) {
      return {
        ok: false,
        reason: res.error?.message || res.stderr?.trim() || `npm exited ${res.status}`,
        active: resolveRuntimeClientLocation(env),
      };
    }
    const installedDir = join(staging, 'node_modules', '@promptdriven', 'runtime-client');
    const valid = validateRuntimeClientDir(installedDir);
    if (!valid) {
      return { ok: false, reason: 'installed package failed verification (missing package.json or src/index.mjs)', active: resolveRuntimeClientLocation(env) };
    }
    let swappedOld = false;
    if (existsSync(current)) {
      renameSync(current, previous);
      swappedOld = true;
    }
    try {
      renameSync(staging, current);
    } catch (swapErr) {
      if (swappedOld && existsSync(previous) && !existsSync(current)) {
        try { renameSync(previous, current); } catch { /* best-effort rollback */ }
      }
      throw swapErr;
    }
    if (swappedOld) rmSync(previous, { recursive: true, force: true });
    return { ok: true, version: valid.version, dir: join(current, 'node_modules', '@promptdriven', 'runtime-client') };
  } catch (err) {
    return { ok: false, reason: String(err?.message || err), active: resolveRuntimeClientLocation(env) };
  } finally {
    rmSync(staging, { recursive: true, force: true });
    release();
  }
}

export function extractServerHintFromHeaders(headers) {
  if (!headers) return null;
  const val = typeof headers.get === 'function'
    ? headers.get('x-pdd-latest-runtime-client')
    : headers['x-pdd-latest-runtime-client'];
  return parseSemver(val)?.raw ?? null;
}

export function extractServerHintFromJson(payload) {
  if (!payload || typeof payload !== 'object') return null;
  const candidate = payload.latest_runtime_client ?? payload.client?.latest_runtime_client;
  return parseSemver(candidate)?.raw ?? null;
}

export const INTERPRETER_ACCOUNT_ENV = 'PDD_INTERPRETER_ACCOUNT';
export const INTERPRETER_ACCOUNT_HEADER = 'X-PDD-Interpreter-Account';
const INVALID_INTERPRETER_ACCOUNT_MESSAGE =
  'Provide a nonblank account label with --account or PDD_INTERPRETER_ACCOUNT.';
const VALID_HEADER_VALUE_RE = /^[\t\x20-\x7e]+$/;
const ISO_UTC_TIMESTAMP_RE = /^\d{4}-\d{2}-\d{2}[T ]\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|[+-]\d{2}:\d{2})$/i;

export function validateInterpreterAccount(raw) {
  const label = typeof raw === 'string' ? raw.trim() : '';
  if (!label || !VALID_HEADER_VALUE_RE.test(label)) {
    throw Object.assign(new Error(INVALID_INTERPRETER_ACCOUNT_MESSAGE), {
      exitCode: 2,
      code: 'invalid-interpreter-account',
    });
  }
  return label;
}

export function isInterpreterPostPath(pathname) {
  if (pathname === '/v1/check' || pathname === '/v1/lint' || pathname === '/v1/try') return true;
  if (typeof pathname !== 'string' || !pathname.startsWith('/v1/try/')) return false;
  const tail = pathname.slice('/v1/try/'.length);
  const slash = tail.indexOf('/');
  if (slash <= 0) return false;
  const action = tail.slice(slash + 1);
  return action === 'call' || action === 'reopen' || action.startsWith('screen/');
}

function formatShellSafeLabelArg(label) {
  if (/^[A-Za-z0-9\-_+.@]+$/.test(label) && !label.startsWith('-')) return label;
  return `'${label.replace(/'/g, "'\\''")}'`;
}

export function classifyInterpreterAccountError(label, status, body) {
  if (typeof status !== 'number' || status < 400 || !body || typeof body !== 'object') return null;
  const detail = body.detail && typeof body.detail === 'object' ? body.detail : body;
  const errObj = detail.error;
  const code = typeof errObj === 'string'
    ? errObj
    : (typeof errObj?.code === 'string'
      ? errObj.code
      : (typeof detail.code === 'string' ? detail.code : null));
  if (!code) return null;
  const quotedLabel = JSON.stringify(label);
  let message;
  switch (code) {
    case 'reauth_required':
      message = `Codex account ${quotedLabel} needs fresh sign-in. The owner can run pdd accounts add --provider codex --label ${formatShellSafeLabelArg(label)} --replace.`;
      break;
    case 'usage_limit_reached': {
      const candidate = [errObj?.cooling_until, detail?.cooling_until, body?.cooling_until]
        .find(val => typeof val === 'string' && ISO_UTC_TIMESTAMP_RE.test(val) && Number.isFinite(Date.parse(val)));
      const suffix = candidate ? ` Try again after ${candidate}.` : '';
      message = `Codex account ${quotedLabel} reached its usage limit.${suffix}`;
      break;
    }
    case 'account_paused':
      message = `Codex account ${quotedLabel} is paused. Ask the owner to unpause it.`;
      break;
    case 'interpreter_disabled':
      message = `Private Prompt Interpreter use is disabled for Codex account ${quotedLabel}. Ask the owner to enable it.`;
      break;
    case 'not_found':
    case 'access_denied':
      message = `Codex account ${quotedLabel} is inaccessible. Check the label and make sure you own the account or have an active share. Pending or revoked shares do not grant access.`;
      break;
    case 'ambiguous_account_label':
      message = `Multiple accessible Codex accounts match ${quotedLabel}. Select a unique account label.`;
      break;
    default:
      return null;
  }
  return { exitCode: 5, code, message };
}

function requestPathname(input) {
  try {
    if (input instanceof URL) return input.pathname;
    if (typeof input === 'string') return new URL(input, 'http://localhost').pathname;
    if (input && typeof input.url === 'string') return new URL(input.url, 'http://localhost').pathname;
  } catch {
    /* ignore malformed URL */
  }
  return '';
}

function injectInterpreterAccountIntoJsonText(text, account) {
  try {
    const parsed = JSON.parse(text);
    if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) {
      return JSON.stringify({ ...parsed, interpreter_account: account });
    }
  } catch {
    /* leave non-JSON bodies intact */
  }
  return text;
}

export function createHintAwareFetch({
  activeVersion,
  env = process.env,
  baseFetch = globalThis.fetch,
  interpreterAccount,
} = {}) {
  let triggered = false;
  const selectedAccount = interpreterAccount === null
    ? null
    : (interpreterAccount !== undefined
      ? validateInterpreterAccount(interpreterAccount)
      : (env?.[INTERPRETER_ACCOUNT_ENV] !== undefined
        ? validateInterpreterAccount(env[INTERPRETER_ACCOUNT_ENV])
        : null));
  const maybeTrigger = hint => {
    if (triggered || !hint || env.PDD_RUNTIME_CLIENT_NO_BG_REFRESH === '1') return;
    if (!isHigherSemver(hint, activeVersion)) return;
    triggered = true;
    try {
      const child = spawn(process.execPath, [RUNNER_PATH, 'refresh-managed'], {
        env: { ...env, PDD_RUNTIME_CLIENT_HINT_VERSION: hint },
        detached: true,
        stdio: 'ignore',
      });
      child.unref();
    } catch {
      /* offline/spawn failure is strictly fail-open */
    }
  };
  return async (input, init) => {
    const method = String(init?.method || (typeof input === 'object' && input?.method) || 'GET').toUpperCase();
    const pathname = requestPathname(input);
    const isInterpPost = Boolean(selectedAccount && method === 'POST' && isInterpreterPostPath(pathname));
    let reqInit = init;
    if (typeof FormData !== 'undefined' && init?.body instanceof FormData) {
      let formToSend = init.body;
      if (isInterpPost) {
        const rebuilt = new FormData();
        for (const [key, value] of init.body.entries()) {
          if (key === 'request') {
            const rawText = typeof value === 'string' ? value : await value.text();
            const updatedText = injectInterpreterAccountIntoJsonText(rawText, selectedAccount);
            const filename = typeof value === 'object' && value && typeof value.name === 'string'
              ? value.name
              : 'request.json';
            rebuilt.append('request', new Blob([updatedText], { type: 'application/json' }), filename);
          } else if (typeof value === 'object' && value !== null && typeof value.name === 'string') {
            rebuilt.append(key, value, value.name);
          } else {
            rebuilt.append(key, value);
          }
        }
        formToSend = rebuilt;
      }
      const serialized = new Response(formToSend);
      const ct = serialized.headers.get('content-type');
      const buf = Buffer.from(await serialized.arrayBuffer());
      const headers = new Headers(init.headers);
      if (ct && !headers.has('content-type')) headers.set('content-type', ct);
      if (selectedAccount) headers.set(INTERPRETER_ACCOUNT_HEADER, selectedAccount);
      reqInit = { ...init, headers, body: buf };
    } else if (selectedAccount) {
      const headers = new Headers(init?.headers);
      headers.set(INTERPRETER_ACCOUNT_HEADER, selectedAccount);
      let body = init?.body;
      if (isInterpPost) {
        if (typeof body === 'string') {
          body = injectInterpreterAccountIntoJsonText(body, selectedAccount);
          headers.delete('content-length');
        } else if (body instanceof Uint8Array || Buffer.isBuffer(body)) {
          body = injectInterpreterAccountIntoJsonText(Buffer.from(body).toString('utf8'), selectedAccount);
          headers.delete('content-length');
        } else if (body == null && (headers.get('content-type') || '').toLowerCase().includes('application/json')) {
          body = JSON.stringify({ interpreter_account: selectedAccount });
          headers.delete('content-length');
        }
      }
      reqInit = { ...(init ?? {}), headers, ...(body !== undefined ? { body } : {}) };
    }
    let response;
    try {
      response = await baseFetch(input, reqInit);
    } catch (err) {
      if (!err?.cause?.code && /bad port/i.test(String(err?.cause?.message || err?.message || ''))) {
        throw new TypeError(err.message, { cause: Object.assign(new Error('bad port'), { code: 'ECONNREFUSED' }) });
      }
      throw err;
    }
    const headerHint = extractServerHintFromHeaders(response?.headers);
    if (headerHint) {
      maybeTrigger(headerHint);
    } else if (!triggered && response?.headers) {
      const ct = (response.headers.get?.('content-type') || '').toLowerCase();
      if (ct.includes('application/json') && typeof response.clone === 'function') {
        try {
          const data = await response.clone().json();
          const jsonHint = extractServerHintFromJson(data);
          if (jsonHint) maybeTrigger(jsonHint);
        } catch {
          /* never fail the caller on hint inspection */
        }
      }
    }
    if (isInterpPost && response && response.status >= 400 && typeof response.clone === 'function') {
      try {
        const data = await response.clone().json();
        const classified = classifyInterpreterAccountError(selectedAccount, response.status, data);
        if (classified) {
          return new Response(
            JSON.stringify({
              error: {
                code: 'no-cloud-access',
                message: classified.message,
                interpreter_account_code: classified.code,
              },
            }),
            {
              status: 403,
              headers: { 'content-type': 'application/json' },
            },
          );
        }
      } catch {
        /* non-JSON error responses pass through unchanged */
      }
    }
    return response;
  };
}

// ---------------------------------------------------------------------------
// Host ports required by @promptdriven/runtime-client
// ---------------------------------------------------------------------------

const AC_HEADING = /(?<![^\n])(#{2,3})[ \t]+Acceptance(?:[ \t]+Criteria)?[ \t]*:?[ \t]*(?![^\n])/i;
const NON_SCENARIO_DIRS = new Set([
  'fixtures', '__fixtures__', 'mocks', '__mocks__', 'snapshots', '__snapshots__',
  'data', 'testdata', 'golden', 'cassettes',
]);
const NON_SCENARIO_NAME_RE =
  /^(?:\..+|cases|.*[-.]cases|app-map|.*\.app-map|pdd|tsconfig(?:\.[^/]+)?|jsconfig|package(?:-lock)?|npm-shrinkwrap|composer|biome|deno|jsr|eslint|prettier|vitest|jest|babel|firebase|firestore\.indexes|vercel|netlify|wrangler)\.json$/i;
const NO_TESTS =
  'No tests found. The test of Story user_stories/S.md is S.json in a test or tests folder. Run `pdd help prompting` for the Story and scenario guide.';
const EXIT_CODES = Object.freeze({
  passed: 0, failed: 1, unknown: 3, waiting: 3, sent: 3, partial: 3, queued: 3, running: 3, refused: 4, not_run: 5, 'not run': 5,
});

function parseProductDocsSimple(input) {
  const mapText = typeof input === 'object' && input !== null
    ? (input.mapText ?? (input instanceof Map ? input.get('product/map.md') : input['product/map.md']) ?? '')
    : '';
  const planText = typeof input === 'object' && input !== null
    ? (input.planText ?? (input instanceof Map ? input.get('product/plan.md') : input['product/plan.md']) ?? '')
    : '';
  const parts = [];
  let title = 'Product';
  if (typeof mapText === 'string') {
    for (const line of mapText.split(/\r?\n/)) {
      const h = /^#\s+(.+?)\s*$/.exec(line.trim());
      if (h && title === 'Product') { title = h[1]; continue; }
      const m = /^[-*]\s+`?([A-Za-z0-9_.-]+)`?\s*(?::|—|-)\s*(.*)$/.exec(line.trim());
      if (m) parts.push({ part: m[1], name: m[1], summary: m[2].trim(), folder: '.' });
    }
  }
  const product = { name: title, parts, boundaries: [], journeys: [], runs: [], hasMap: Boolean(mapText), hasPlan: Boolean(planText) };
  return { product, ...product };
}

function createLiveLocalHost(env) {
  const isTty = Boolean(process.stdin?.isTTY && process.stdout?.isTTY);
  const journalMem = new Map();
  return {
    readManifest: input => {
      const manifestPath = typeof input === 'string' ? input : input?.path;
      const root = typeof input === 'object' && input?.root ? input.root : process.cwd();
      const resolved = isAbsolute(manifestPath) ? manifestPath : resolve(root, manifestPath);
      return JSON.parse(readFileSync(resolved, 'utf8'));
    },
    manifestInSource: input => {
      const manifestPath = typeof input === 'string' ? input : input?.path;
      const root = typeof input === 'object' && input?.root ? input.root : process.cwd();
      const resolved = isAbsolute(manifestPath) ? manifestPath : resolve(root, manifestPath);
      try {
        const realRoot = realpathSync(root);
        const realMan = realpathSync(resolved);
        return realMan === realRoot || realMan.startsWith(realRoot + (process.platform === 'win32' ? '\\' : '/'));
      } catch {
        return false;
      }
    },
    execute: async ({ command, args = [], cwd, env: childEnv, timeoutMs = 30_000, stdin }) => {
      const res = spawnSync(command, args, {
        cwd,
        env: childEnv ?? env,
        input: stdin,
        encoding: 'utf8',
        timeout: timeoutMs,
      });
      return {
        exitCode: res.status ?? (res.error ? 127 : 1),
        stdout: res.stdout ?? '',
        stderr: res.stderr ?? (res.error ? String(res.error.message) : ''),
        timedOut: res.error?.code === 'ETIMEDOUT',
      };
    },
    confirm: async () => false,
    randomUUID: () => randomUUID(),
    sleep: ms => new Promise(r => setTimeout(r, ms)),
    redact: text => String(text ?? ''),
    resolveExecutable: name => {
      if (!name) return null;
      if (isAbsolute(name) && existsSync(name)) return name;
      const pathVar = env.PATH ?? process.env.PATH ?? '';
      const sep = process.platform === 'win32' ? ';' : ':';
      for (const dir of pathVar.split(sep)) {
        if (!dir) continue;
        const cand = join(dir, name);
        if (existsSync(cand)) return cand;
      }
      return null;
    },
    environment: () => ({ ...env }),
    journal: {
      read: key => journalMem.get(key) ?? null,
      write: (key, val) => { journalMem.set(key, val); },
    },
    terminal: isTty,
  };
}

function resolveGhExecutable(env) {
  const pathVar = env.PATH ?? process.env.PATH ?? '';
  const sep = process.platform === 'win32' ? ';' : ':';
  for (const dir of pathVar.split(sep)) {
    if (!dir) continue;
    const cand = join(dir, process.platform === 'win32' ? 'gh.exe' : 'gh');
    try {
      const st = lstatSync(cand);
      if (!st.isFile() && !st.isSymbolicLink()) continue;
      if (readFileSync(cand).subarray(0, 64).toString().includes('PDD Try launcher v1')) continue;
      return realpathSync(cand);
    } catch { /* next */ }
  }
  return null;
}

function createGhPort(env) {
  return args => {
    const exe = resolveGhExecutable(env);
    if (!exe) return { status: null, error: { code: 'ENOENT' } };
    const res = spawnSync(exe, args, { encoding: 'utf8', env, stdio: ['ignore', 'pipe', 'pipe'], timeout: 60_000 });
    if (res.status === 0 && args[0] === 'api' && args[1] === 'user') {
      const raw = String(res.stdout ?? '').trim();
      if (raw.startsWith('{')) {
        try {
          const parsed = JSON.parse(raw);
          if (parsed?.login && parsed?.id !== undefined) {
            return { ...res, stdout: `${parsed.login} ${parsed.id}\n` };
          }
        } catch { /* leave as-is */ }
      } else if (/^[A-Za-z0-9_.-]+$/.test(raw)) {
        return { ...res, stdout: `${raw} 1\n` };
      }
    }
    return res;
  };
}

function isReadOnlyOpenFlags(flags) {
  if (flags === undefined || flags === null) return true;
  if (typeof flags === 'string') return flags === 'r' || flags === 'rs' || flags === 'sr';
  if (typeof flags === 'number') {
    const writeMask = (fs.constants?.O_WRONLY ?? 1)
      | (fs.constants?.O_RDWR ?? 2)
      | (fs.constants?.O_CREAT ?? 0)
      | (fs.constants?.O_TRUNC ?? 0)
      | (fs.constants?.O_APPEND ?? 0);
    return (flags & writeMask) === 0;
  }
  return false;
}

export function installCompiledScenarioOverlay(compiledMap) {
  if (!compiledMap || typeof compiledMap !== 'object') return () => {};
  const entries = Object.entries(compiledMap);
  if (!entries.length) return () => {};
  const overlayDir = mkdtempSync(join(tmpdir(), 'pdd-short-json-'));
  const pathToTmp = new Map();
  let idx = 0;
  for (const [origPath, content] of entries) {
    if (typeof content !== 'string') continue;
    const tmpPath = join(overlayDir, `s-${idx++}.json`);
    writeFileSync(tmpPath, content, 'utf8');
    pathToTmp.set(origPath, tmpPath);
    pathToTmp.set(resolve(origPath), tmpPath);
    try { pathToTmp.set(realpathSync(origPath), tmpPath); } catch { /* ok */ }
  }
  if (!pathToTmp.size) {
    rmSync(overlayDir, { recursive: true, force: true });
    return () => {};
  }
  const mapPath = p => (typeof p === 'string' ? (pathToTmp.get(p) ?? pathToTmp.get(resolve(p)) ?? p) : p);
  const origLstat = fs.lstatSync;
  const origStat = fs.statSync;
  const origOpen = fs.openSync;
  const origReadFile = fs.readFileSync;
  fs.lstatSync = function (p, opts) { return origLstat.call(this, mapPath(p), opts); };
  fs.statSync = function (p, opts) { return origStat.call(this, mapPath(p), opts); };
  fs.openSync = function (p, flags, mode) {
    return origOpen.call(this, isReadOnlyOpenFlags(flags) ? mapPath(p) : p, flags, mode);
  };
  fs.readFileSync = function (p, opts) { return origReadFile.call(this, mapPath(p), opts); };
  syncBuiltinESMExports();
  let restored = false;
  const cleanup = () => {
    if (restored) return;
    restored = true;
    process.removeListener('exit', cleanup);
    fs.lstatSync = origLstat;
    fs.statSync = origStat;
    fs.openSync = origOpen;
    fs.readFileSync = origReadFile;
    syncBuiltinESMExports();
    try { rmSync(overlayDir, { recursive: true, force: true }); } catch { /* ignore */ }
  };
  process.once('exit', cleanup);
  return cleanup;
}

export function buildHostPorts({
  env = process.env,
  activeVersion = null,
  clientVersion = null,
  liveLocal = false,
  interpreterAccount,
} = {}) {
  const byText = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
  const folders = value => value.split('/').slice(0, -1);
  const storyName = value => basename(value).replace(/\.md$/, '');
  const listed = items => (items.length < 3 ? items.join(' and ') : `${items.slice(0, -1).join(', ')} and ${items.at(-1)}`);
  const isStoryPath = path =>
    path.endsWith('.md') && folders(path).includes('user_stories') && !/^(?:plan|readme)\.md$/i.test(basename(path));
  const hasAcceptance = text =>
    typeof text === 'string' && AC_HEADING.test(text.replace(/^\uFEFF/, '').replace(/\r\n?/g, '\n'));
  const expectedTestPath = storyPath => {
    const parts = folders(storyPath);
    return [...parts.slice(0, parts.lastIndexOf('user_stories')), 'tests', `${storyName(storyPath)}.json`].join('/');
  };
  const isCandidateScenarioJson = path => {
    if (typeof path !== 'string' || !path.toLowerCase().endsWith('.json')) return false;
    const parts = path.replaceAll('\\', '/').split('/');
    const base = parts.at(-1) ?? '';
    const dirs = parts.slice(0, -1);
    let lastTestDir = -1;
    for (let i = dirs.length - 1; i >= 0; i -= 1) {
      const seg = dirs[i].toLowerCase();
      if (seg === 'test' || seg === 'tests') { lastTestDir = i; break; }
    }
    if (lastTestDir < 0) return false;
    if (dirs.slice(lastTestDir + 1).some(part => NON_SCENARIO_DIRS.has(part.toLowerCase()))) return false;
    return !NON_SCENARIO_NAME_RE.test(base);
  };
  const ownerNames = (name, names) => {
    const fits = names.has(name) ? [name] : [];
    for (let at = name.lastIndexOf('.'); at > 0; at = name.lastIndexOf('.', at - 1)) {
      if (names.has(name.slice(0, at))) fits.push(name.slice(0, at));
    }
    return fits;
  };
  const matchTests = (storyPaths, files) => {
    const groups = new Map(), names = new Set();
    for (const path of [...new Set(storyPaths)].sort(byText)) {
      const name = storyName(path);
      names.add(name);
      if (!groups.has(name)) groups.set(name, { stories: [], files: new Map() });
      groups.get(name).stories.push(path);
    }
    const tests = [], untested = [], orphans = [], claimed = new Set();
    for (const path of [...new Set(files)].sort(byText)) {
      if (!isCandidateScenarioJson(path)) continue;
      const base = basename(path, '.json'), owners = ownerNames(base, names);
      if (!owners.length) {
        orphans.push({ path, line: `${path} matches no Story (user_stories/**/${base}.md).` });
        continue;
      }
      if (owners.length > 1) {
        const stories = owners.flatMap(name => groups.get(name).stories).sort(byText);
        for (const name of owners) claimed.add(name);
        tests.push({
          path, files: [path], story: base, storyPath: null, storyPaths: stories,
          problem: `${path} matches ${stories.length} Stories: ${listed(stories)}. Rename one.`,
        });
        continue;
      }
      const same = groups.get(owners[0]).files;
      same.set(base, [...(same.get(base) ?? []), path]);
    }
    for (const [story, { stories, files: byName }] of groups) {
      if (!byName.size) {
        if (!claimed.has(story)) {
          untested.push(...stories.map(storyPath => ({
            story, storyPath,
            line: `${storyPath} has no test: expected ${expectedTestPath(storyPath)} (or ${story}.json in any test or tests folder).`,
          })));
        }
        continue;
      }
      const entry = (found, problem) => ({
        path: found[0], files: found, story, storyPath: stories.length === 1 ? stories[0] : null, storyPaths: stories, problem,
      });
      if (stories.length > 1) {
        const found = [...byName.values()].flat().sort(byText);
        tests.push(entry(found, `${listed(found)} ${found.length > 1 ? 'match' : 'matches'} ${stories.length} Stories: ${listed(stories)}. Rename one.`));
        continue;
      }
      for (const [base, found] of byName) {
        tests.push(entry(found, found.length > 1 ? `${stories[0]} has ${found.length} files named ${base}.json: ${listed(found)}. Keep one.` : null));
      }
    }
    const sorted = (items, key) => items.sort((a, b) => byText(a[key], b[key]));
    return { tests: sorted(tests, 'path'), untested: sorted(untested, 'storyPath'), orphans: sorted(orphans, 'path') };
  };
  const orphanSummary = orphans =>
    orphans.length === 1
      ? `Warning: ${orphans[0].line}`
      : `Warning: ${orphans.length} JSON files in test folders match no Story (the tests of user_stories/**/S.md are S.json and S.<variant>.json). pdd test --files lists them.`;
  const selectTests = (found, words = []) => {
    if (!words.length) return { selected: [...found.tests], nativeSelections: [], unknown: [], untested: [] };
    const picked = new Set(), unknown = [], untested = [];
    for (const raw of words) {
      const word = raw.replace(/^\.\//, '');
      const hits = found.tests.filter(test =>
        test.path === word || test.files?.includes(word) || test.storyPath === word || test.storyPaths?.includes(word) ||
        test.story === word || word === '.' ||
        (!word.startsWith('../') && word !== '..' &&
          [test.path, ...(test.files ?? []), ...(test.storyPaths ?? []), test.storyPath].some(path =>
            path?.startsWith(word.replace(/\/$/, '') + '/'))) ||
        basename(test.path, '.json') === word || test.storyPaths?.some(path => storyName(path) === word));
      const missing = hits.length ? [] : (found.untested ?? []).filter(item => item.storyPath === word || item.story === word);
      if (missing.length) untested.push(...missing.map(item => item.line));
      else if (!hits.length) unknown.push(raw);
      for (const hit of hits) picked.add(hit);
    }
    return { selected: found.tests.filter(test => picked.has(test)), nativeSelections: [], unknown, untested };
  };
  const whyNoTests = (root, visible, found, ports = {}) => {
    const resolved = found ?? ports.discoverTests(root, [...visible]);
    const files = [...visible].filter(path => ports.allowsPath(root, path)).sort();
    const why = [...(resolved.untested ?? []), ...(resolved.orphans ?? [])].map(item => item.line);
    for (const path of files.filter(file => file.endsWith('.prompt'))) {
      why.push(`PDD prompts must end in .prompt.md: rename ${path} to ${path}.md.`);
    }
    return why.length > 5 ? [...why.slice(0, 5), `…and ${why.length - 5} more`] : why;
  };
  const exitFor = value => {
    const state = typeof value === 'string' ? value : value?.overall ?? value?.state;
    return typeof state === 'string' && Object.hasOwn(EXIT_CODES, state) ? EXIT_CODES[state] : 3;
  };
  const exitCodeFor = (outcomes, options, ports = {}) => exitFor(ports.outcomeOverall(outcomes, options));
  const pkgVersion = clientVersion || (() => {
    try { return JSON.parse(readFileSync(join(HERE, '..', 'package.json'), 'utf8')).version ?? null; } catch { return null; }
  })();
  return {
    env,
    gh: createGhPort(env),
    clientVersion: pkgVersion,
    fetch: createHintAwareFetch({ activeVersion, env, interpreterAccount }),
    isStoryPath,
    hasAcceptance,
    expectedTestPath,
    matchTests,
    orphanSummary,
    selectTests,
    whyNoTests,
    NO_TESTS,
    noTestsMessage: NO_TESTS,
    exitFor,
    exitCodeFor,
    promptTestsLabel: 'Prompt tests',
    tryLauncherUrl: TRY_DOORS_URL,
    lintSvgLayouts: () => [],
    promptPath: () => null,
    askApproval: async () => false,
    loadAgentDefinitions: () => [],
    discoverAgents: () => [],
    askAgent: async () => { throw new Error('Agent chat requires an agent adapter.'); },
    parseProductDocuments: parseProductDocsSimple,
    parseProductWorldWriters: () => [],
    evidenceEligibility: () => ({ state: 'eligible' }),
    ...(liveLocal ? { liveLocal: createLiveLocalHost(env) } : {}),
  };
}

// ---------------------------------------------------------------------------
// Command execution
// ---------------------------------------------------------------------------

async function loadRuntimeEntry(env = process.env) {
  const located = resolveRuntimeClientLocation(env);
  if (!located) {
    throw Object.assign(
      new Error('The @promptdriven/runtime-client package is not installed. Run `pdd update` or `npm install -g @promptdriven/pdd`.'),
      { exitCode: 5 },
    );
  }
  const mod = await import(pathToFileURL(join(located.dir, 'src', 'runtime', 'index.mjs')).href);
  return { mod, located };
}

function findGitRoot(cwd) {
  if (!cwd) return null;
  const res = spawnSync('git', ['rev-parse', '--show-toplevel'], { cwd, encoding: 'utf8', timeout: 5000 });
  if (res.status === 0 && res.stdout.trim()) return res.stdout.trim();
  return null;
}

function isSafeSameOriginReportUrl(rawUrl, origin) {
  if (typeof rawUrl !== 'string' || !rawUrl.trim()) return false;
  try {
    const parsed = new URL(rawUrl);
    const base = new URL(origin);
    if (parsed.protocol !== 'http:' && parsed.protocol !== 'https:') return false;
    if (parsed.username || parsed.password) return false;
    if (parsed.origin !== base.origin) return false;
    return parsed.pathname.startsWith('/r/');
  } catch {
    return false;
  }
}

async function runRequestLookup({ mod, located, payload, env, interpreterAccount = null }) {
  const reqId = payload.request_id;
  const asJson = Boolean(payload.json);
  const origin = mod.runtimeOrigin(env);
  const fetchFn = createHintAwareFetch({ activeVersion: located.version, env, interpreterAccount });
  const token = env.PDD_RUNTIME_TOKEN?.trim()
    || env.GH_TOKEN?.trim()
    || env.GITHUB_TOKEN?.trim()
    || (() => {
      const gh = spawnSync('gh', ['auth', 'token'], { encoding: 'utf8', env, timeout: 5000 });
      return gh.status === 0 ? gh.stdout.trim() : '';
    })();
  if (!token) {
    process.stderr.write('Run gh auth login to use the Prompt Interpreter.\n');
    return 5;
  }
  const row = {
    test: '-', story: '-', title: '-', state: 'unknown', reason_code: null, reason: null,
    request_ids: [reqId], calls: 0, accounting_complete: false, seconds: null, report_url: null,
  };
  try {
    const res = await fetchFn(`${origin.replace(/\/$/, '')}/v1/runs/${encodeURIComponent(reqId)}`, {
      headers: { Authorization: `Bearer ${token}`, Accept: 'application/json' },
    });
    if (res.status === 200) {
      const doc = await res.json();
      if ((doc.requestId && doc.requestId !== reqId) || (doc.id && doc.id !== reqId) || (doc.command && doc.command !== 'check')) {
        row.reason_code = 'job-identity-mismatch';
        row.reason = 'The interpreter answered with another request ID or command.';
      } else {
        row.state = doc.state || 'unknown';
        row.test = doc.scenario || doc.test || '-';
        row.story = doc.story || '-';
        row.calls = doc.usage?.calls ?? doc.usage?.ai_calls ?? doc.result?.calls ?? 0;
        row.accounting_complete = doc.usage?.accounting_complete ?? ['passed', 'failed', 'refused', 'not_run', 'not run'].includes(row.state);
        const rawReportUrl = doc.report_url ?? doc.result?.report_url ?? null;
        row.report_url = isSafeSameOriginReportUrl(rawReportUrl, origin) ? rawReportUrl : null;
        row.engine_sha = doc.engine_sha ?? null;
        row.requested_model = doc.usage?.model ?? doc.usage?.requested_model ?? null;
        row.reason_code = doc.reason_code ?? doc.result?.reason_code ?? doc.error?.code ?? null;
        row.reason = doc.reason ?? doc.result?.reason ?? doc.error?.message ?? null;
        row.checks = doc.result?.checks ?? null;
        row.failed_checks = doc.result?.failed_checks ?? null;
        row.refusals = doc.result?.refusals ?? doc.result?.problems ?? null;
      }
    } else if (res.status === 404) {
      row.reason_code = 'run-not-found';
      row.reason = 'pdd could not read this run.';
    } else if (res.status === 410) {
      row.reason_code = 'result-expired';
      row.reason = 'The result expired.';
    } else {
      row.reason_code = `http-${res.status}`;
      row.reason = `pdd could not read this run (HTTP ${res.status}).`;
    }
  } catch (err) {
    row.reason_code = 'network-error';
    row.reason = String(err?.message || err);
    process.stderr.write(`${row.reason}\n`);
  }
  const ports = buildHostPorts({ env, activeVersion: located.version, interpreterAccount: null });
  const exitCode = ports.exitFor(row.state);
  if (asJson) {
    const callsLabel = row.calls === 1 ? '1 AI call' : `${row.calls} AI calls`;
    const summary = `${mod.summaryLine([row], null, ports)} (${callsLabel})`;
    const out = {
      schema_version: 'pdd-runtime.check-result.v1',
      ok: exitCode === 0,
      batch: null,
      repo: findGitRoot(payload.cwd),
      exit_code: exitCode,
      summary_line: summary,
      ...(row.report_url ? { report_url: row.report_url } : {}),
      rows: [{ ...row, request_id: reqId }],
      warnings: [],
    };
    process.stdout.write(JSON.stringify(out) + '\n');
  } else {
    process.stdout.write(mod.renderText([row], ports));
  }
  return exitCode;
}

export function flushStream(stream) {
  return new Promise(resolveFlush => {
    if (
      !stream
      || typeof stream.write !== 'function'
      || stream.destroyed
      || stream.errored
      || stream.writableEnded
      || stream.writableFinished
      || !stream.writable
    ) {
      resolveFlush();
      return;
    }
    let settled = false;
    const done = () => {
      if (settled) return;
      settled = true;
      stream.removeListener('close', onEnd);
      stream.removeListener('finish', onEnd);
      stream.removeListener('error', onError);
      resolveFlush();
    };
    const onEnd = () => done();
    const onError = () => done();
    stream.once('close', onEnd);
    stream.once('finish', onEnd);
    stream.once('error', onError);
    try {
      if (typeof stream.uncork === 'function') {
        while (stream.writableCorked > 0) stream.uncork();
      }
      stream.write('', err => {
        if (err) {
          // Keep the error listener attached through the next tick so Node's
          // deferred error emission does not become an unhandled 'error' event.
          setImmediate(done);
          return;
        }
        done();
      });
    } catch {
      done();
    }
  });
}

async function exitAfterFlush(code) {
  await Promise.all([flushStream(process.stdout), flushStream(process.stderr)]);
  process.exit(typeof code === 'number' ? code : 0);
}

async function main() {
  const command = process.argv[2];
  const env = process.env;

  if (command === 'refresh-managed') {
    const spec = process.argv[3] || '@promptdriven/runtime-client@latest';
    const result = refreshManagedRuntimeClient({ env, spec });
    if (env.PDD_REFRESH_PRINT_JSON === '1') {
      process.stdout.write(JSON.stringify(result) + '\n');
    }
    return result.ok ? 0 : 1;
  }

  let payload = {};
  if (env.PDD_RUNTIME_PAYLOAD_FILE) {
    payload = JSON.parse(readFileSync(env.PDD_RUNTIME_PAYLOAD_FILE, 'utf8'));
  } else if (env.PDD_RUNTIME_PAYLOAD) {
    payload = JSON.parse(env.PDD_RUNTIME_PAYLOAD);
  }

  if (payload.compiled_scenarios) {
    installCompiledScenarioOverlay(payload.compiled_scenarios);
  }

  const { mod, located } = await loadRuntimeEntry(env);
  const liveLocal = Boolean(payload.options?.['--live-local']);
  const isOfflineCheck = command === 'check' && Boolean(
    payload.options?.['--files']
    || payload.options?.['--explain-bindings']
    || payload.options?.['--local']
    || payload.options?.['--bind-criteria']
    || payload.options?.['--emit-v1'],
  );
  const isHostedCommand = (command === 'check' && !isOfflineCheck)
    || command === 'request'
    || (command === 'try' && !payload.options?.['--save-last'])
    || command === 'mcp';
  const interpreterAccount = isHostedCommand
    ? (payload.interpreter_account != null
      ? validateInterpreterAccount(payload.interpreter_account)
      : (env[INTERPRETER_ACCOUNT_ENV] !== undefined
        ? validateInterpreterAccount(env[INTERPRETER_ACCOUNT_ENV])
        : null))
    : null;
  const ports = buildHostPorts({
    env,
    activeVersion: located.version,
    clientVersion: payload.client_version ?? null,
    liveLocal,
    interpreterAccount,
  });

  if (command === 'check') {
    const code = await mod.runCheck(
      {
        cwd: payload.cwd ?? process.cwd(),
        words: payload.words ?? [],
        options: payload.options ?? {},
        cache: payload.cache !== false,
        client: {
          version: ports.clientVersion,
          pddVersion: ports.clientVersion,
          runtimeClientVersion: located.version,
        },
      },
      ports,
    );
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'request') {
    const code = await runRequestLookup({ mod, located, payload, env, interpreterAccount });
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'try') {
    const code = await mod.runTry(
      {
        cwd: payload.cwd ?? process.cwd(),
        words: payload.words ?? [],
        options: payload.options ?? {},
        client: {
          version: ports.clientVersion,
          pddVersion: ports.clientVersion,
          runtimeClientVersion: located.version,
        },
      },
      ports,
    );
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'mcp') {
    const code = await mod.runMcp(
      {
        cwd: payload.cwd ?? process.cwd(),
        words: payload.words ?? [],
        env,
        client: { version: ports.clientVersion },
      },
      ports,
    );
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'jobs') {
    const code = await mod.runJobs(
      {
        env,
        client: { commands: ['test', 'lint', 'pdd'] },
      },
      { stdout: process.stdout, stderr: process.stderr },
    );
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'saved-evidence') {
    const reply = await mod.savedStoryEvidence(
      {
        root: payload.root,
        comparisonRoot: payload.comparison_root ?? null,
        anyRoot: Boolean(payload.any_root),
        limit: payload.limit ?? null,
      },
      ports,
    );
    process.stdout.write(JSON.stringify(reply) + '\n');
    return 0;
  }

  if (command === 'capture-source') {
    const captured = mod.captureSource(
      payload.root,
      { ...(Array.isArray(payload.tests) ? { tests: payload.tests } : {}) },
      ports,
    );
    process.stdout.write(JSON.stringify({
      sha256: captured.sha256,
      files: (captured.files ?? []).map(f => f.path ?? f),
    }) + '\n');
    return 0;
  }

  process.stderr.write(`Unknown runtime-runner command: ${String(command)}\n`);
  return 2;
}

function isSameScriptPath(a, b) {
  if (!a || !b) return false;
  if (resolve(a) === resolve(b)) return true;
  try {
    return realpathSync(a) === realpathSync(b);
  } catch {
    return false;
  }
}

if (isSameScriptPath(process.argv[1], RUNNER_PATH)) {
  const ignoreBrokenPipe = err => {
    if (err?.code === 'EPIPE' || err?.code === 'ERR_STREAM_DESTROYED') return;
    throw err;
  };
  process.stdout.on('error', ignoreBrokenPipe);
  process.stderr.on('error', ignoreBrokenPipe);
  main()
    .then(code => exitAfterFlush(code))
    .catch(async err => {
      const msg = String(err?.message || err).split('\n')[0];
      process.stderr.write(`${msg}\n`);
      await exitAfterFlush(typeof err?.exitCode === 'number' ? err.exitCode : 5);
    });
}
