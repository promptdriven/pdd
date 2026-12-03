// Prompt: prompts/autopilot/run-bundle.prompt.md

import { randomBytes } from 'node:crypto';
import * as nativeFs from 'node:fs';
import { homedir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { assertSafePrivateDir, isPathAtOrInside, readJsonObjectQuiet, writeAtomicPrivate } from '../shared/atomic-fs.mjs';
import { redactJsonLine, redactOutbound } from './secret-redaction.mjs';

const own = (o, k) => (o != null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const fail = (msg, code = 'unsafe_run_dir') => { throw Object.assign(new Error(msg), { code }); };
const slugifyRepo = name => String(name || 'local-repo').trim().toLowerCase().replace(/[^a-z0-9._-]+/g, '-').replace(/^-+|-+$/g, '') || 'local-repo';
const safeSegment = s => {
  const clean = String(s || '').trim().replace(/[^a-zA-Z0-9._-]+/g, '-').replace(/^\.+/, '');
  if (!clean || clean === '.' || clean === '..' || hasCtrl(clean)) fail(`Invalid run segment "${String(s)}"`);
  return clean;
};

export function isNoPrMode({ flags = {}, env = process.env } = {}) {
  const f = flags && typeof flags === 'object' ? flags : {};
  const hasFlag = k => own(f, k) === true || own(f, `--${k}`) === true;
  if (hasFlag('no-pr') || hasFlag('noPr') || hasFlag('dry-run') || hasFlag('dryRun') || own(f, 'dry_run') === true) return true;
  const envVal = String(own(env, 'PDD_AUTOPILOT_NO_PR') ?? '').trim().toLowerCase();
  return envVal === '1' || envVal === 'true' || envVal === 'yes';
}

export function resolveRunsRoot({ env = process.env, home } = {}) {
  const explicit = own(env, 'PDD_AUTOPILOT_RUNS_DIR');
  if (typeof explicit === 'string' && explicit.trim() && !hasCtrl(explicit)) return resolve(explicit.trim());
  const xdg = own(env, 'XDG_CACHE_HOME');
  const baseHome = home || own(env, 'HOME') || homedir();
  const cacheBase = typeof xdg === 'string' && xdg.trim() && !hasCtrl(xdg) ? resolve(xdg.trim()) : join(resolve(baseHome), '.cache');
  return join(cacheBase, 'pdd', 'runs');
}

function appendSafeJsonl(fs, baseDir, filePath, row) {
  assertSafePrivateDir(fs, dirname(filePath), { label: 'Autopilot run artifact' });
  if (!isPathAtOrInside(filePath, baseDir, fs)) fail('Run artifact escaped runDir');
  const c = fs.constants ?? nativeFs.constants;
  const line = `${redactJsonLine(row)}\n`;
  const fd = fs.openSync(filePath, c.O_WRONLY | c.O_CREAT | c.O_APPEND | (c.O_NOFOLLOW || 0), 0o600);
  try {
    if (!fs.fstatSync(fd).isFile()) fail('Refusing non-regular run artifact file', 'symlink_rejected');
    fs.writeSync(fd, line, undefined, 'utf8');
  } finally { fs.closeSync(fd); }
}

export function createRunBundle({ repoFullName = 'local', runId, noPr = false, env = process.env, home, fs = nativeFs, now = Date.now } = {}) {
  const ts = typeof now === 'function' ? now() : (Number.isFinite(now) ? now : Date.now());
  const stamp = new Date(ts).toISOString().replace(/[:.]/g, '-');
  const id = safeSegment(runId || `${stamp}-${randomBytes(3).toString('hex')}`);
  const root = resolveRunsRoot({ env, home });
  const repoDir = join(root, slugifyRepo(repoFullName));
  const runDir = join(repoDir, id);
  const stagesDir = join(runDir, 'stages');
  const screenshotsDir = join(runDir, 'screenshots');
  assertSafePrivateDir(fs, runDir, { label: 'Autopilot run dir' });
  assertSafePrivateDir(fs, stagesDir, { label: 'Autopilot stages dir' });
  assertSafePrivateDir(fs, screenshotsDir, { label: 'Autopilot screenshots dir' });

  const resolveRel = relPath => {
    const p = resolve(runDir, relPath);
    if (!isPathAtOrInside(p, runDir, fs)) fail(`Artifact path escaped runDir: ${relPath}`);
    assertSafePrivateDir(fs, dirname(p), { label: 'Autopilot run artifact' });
    return p;
  };
  const writeText = (relPath, text) => {
    const target = resolveRel(relPath);
    writeAtomicPrivate(fs, target, `${redactOutbound(String(text ?? ''))}`);
    return target;
  };
  const writeJson = (relPath, obj) => {
    const target = resolveRel(relPath);
    const safe = JSON.parse(redactJsonLine(obj));
    writeAtomicPrivate(fs, target, `${JSON.stringify(safe, null, 2)}\n`);
    return target;
  };
  const appendEvent = event => {
    const at = new Date(typeof now === 'function' ? now() : Date.now()).toISOString();
    appendSafeJsonl(fs, runDir, join(runDir, 'events.jsonl'), { at, ...event });
  };
  const recordWouldBeWrite = action => {
    const at = new Date(typeof now === 'function' ? now() : Date.now()).toISOString();
    appendSafeJsonl(fs, runDir, join(runDir, 'would-be-github-writes.jsonl'), { at, intercepted: true, ...action });
  };
  const stagePaths = stage => {
    const dir = join(stagesDir, safeSegment(stage));
    assertSafePrivateDir(fs, dir, { label: `Autopilot stage ${stage}` });
    return {
      dir,
      inputPath: join(dir, 'input.json'),
      outJsonPath: join(dir, 'out.json'),
      promptPath: join(dir, 'starter-prompt.md'),
      logPath: join(dir, 'agent.log'),
    };
  };
  const readStageOut = outJsonPath => {
    if (!isPathAtOrInside(outJsonPath, runDir, fs)) return null;
    return readJsonObjectQuiet(fs, outJsonPath);
  };

  return { runId: id, runDir, stagesDir, screenshotsDir, noPr: Boolean(noPr), writeText, writeJson, appendEvent, recordWouldBeWrite, stagePaths, readStageOut };
}

export function listRunBundles({ repoFullName = 'local', env = process.env, home, fs = nativeFs, limit = 20 } = {}) {
  const repoDir = join(resolveRunsRoot({ env, home }), slugifyRepo(repoFullName));
  let names;
  try { names = fs.readdirSync(repoDir); } catch { return []; }
  const runs = [];
  for (const name of names) {
    const runDir = join(repoDir, name);
    try {
      const st = fs.lstatSync(runDir);
      if (st.isSymbolicLink() || !st.isDirectory()) continue;
      const summary = readJsonObjectQuiet(fs, join(runDir, 'summary.json'));
      runs.push({ runId: name, runDir, updatedAt: new Date(st.mtimeMs).toISOString(), mtimeMs: st.mtimeMs, summary });
    } catch {}
  }
  return runs.sort((a, b) => b.mtimeMs - a.mtimeMs).slice(0, Math.max(1, limit)).map(({ mtimeMs: _, ...rest }) => rest);
}

export function readRunEvents({ runDir, fs = nativeFs, tail = 100 } = {}) {
  if (typeof runDir !== 'string' || !runDir) return [];
  const file = join(resolve(runDir), 'events.jsonl');
  try {
    const st = fs.lstatSync(file);
    if (st.isSymbolicLink() || !st.isFile()) return [];
    const lines = fs.readFileSync(file, 'utf8').split(/\r?\n/).filter(Boolean);
    const out = [];
    for (const l of lines.slice(-Math.max(1, tail))) {
      try { const o = JSON.parse(l); if (o && typeof o === 'object') out.push(o); } catch {}
    }
    return out;
  } catch { return []; }
}
