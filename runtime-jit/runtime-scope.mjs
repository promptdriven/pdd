// Prompt: prompts/cli/runtime-upload-scope.prompt.md

import childProcess from 'node:child_process';
import fs from 'node:fs';
import { syncBuiltinESMExports } from 'node:module';
import { tmpdir } from 'node:os';
import { dirname, isAbsolute, join, posix, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';
import { tarPaths } from './hosted-context.mjs';

export const RUNTIME_CONFIG_FILE = 'pdd.json';
export const LEGACY_SOURCE_CONFIG_FILE = 'pdd-source.json';
export const DEPRECATED_SOURCE_WARNING =
  'pdd-source.json is deprecated; move "include" into "runtime.include" in pdd.json and remove pdd-source.json.';
export const DEPRECATED_SOURCE_IGNORED_WARNING =
  'pdd-source.json is deprecated and ignored because pdd.json defines "runtime.include"; remove pdd-source.json.';
const WORKSPACE_CONTROL_FILE = 'pdd-workspace.json';
const MAX_POLICY_BYTES = 10_485_760;
const MAX_ALLOWLIST_PATTERN_LEN = 256;
const MAX_GLOB_WILDCARDS = 12;

const SECRET_DIRS = new Set(['secrets', '.ssh', '.codex', '.terraform', '.aws']);
const SECRET_EXACT_NAMES = new Set([
  'auth.json',
  'credentials.json',
  'id_rsa',
  'id_ed25519',
  'id_ecdsa',
  'id_dsa',
  '.npmrc',
  '.netrc',
  '.git-credentials',
  '.pypirc',
]);
const SECRET_EXTS = ['.pem', '.key', '.p12', '.pfx', '.keystore', '.tfstate', '.tfvars'];

const DIRECT_PROGRAM_STORY_PATH = 'user_stories/pdd-direct-program.md';
const DIRECT_PROGRAM_TEST_PATH = 'test/pdd-direct-program.json';
const DIRECT_PROGRAM_STORY_MARKER = '# Direct program setup\n\n## Acceptance criteria\n\n1. Generated CLI setup; not behavioral evidence.\n';

export class RuntimeScopeError extends Error {
  constructor(code, reason) {
    super(`${code}: ${reason}`);
    this.name = 'RuntimeScopeError';
    this.code = code;
    this.exitCode = 4;
  }
}

function hasWindowsDrivePrefix(value) {
  return value.length >= 2 && /^[A-Za-z]:/.test(value);
}

function hasForbiddenRootChars(value) {
  return /[\x00-\x1f\x7f\\*?[\]{}:$%]/.test(value);
}

function hasForbiddenAllowlistChars(value) {
  return /[\x00-\x1f\x7f\\[\]{}:$%]/.test(value);
}

function hasInvalidSegment(trimmed) {
  return trimmed.split('/').some(part => {
    if (!part || part === '.' || part === '..') return true;
    const lower = part.toLowerCase();
    return lower === '.git' || lower === '.pdd';
  });
}

export function isCanonicalRepoPath(value) {
  if (typeof value !== 'string') return false;
  if (!value.trim() || value.length > 1000) return false;
  if (value.startsWith('/') || hasWindowsDrivePrefix(value)) return false;
  if (/[\x00-\x1f\x7f\\]/.test(value)) return false;
  return !value.split('/').some(part => !part || part === '.' || part === '..' || part.toLowerCase() === '.git');
}

export function isSecretPath(filePath) {
  if (typeof filePath !== 'string' || !filePath) return false;
  const trimmed = filePath.replace(/\/+$/, '');
  const idx = trimmed.lastIndexOf('/');
  const base = idx >= 0 ? trimmed.slice(idx + 1) : trimmed;
  if (
    base.startsWith('.env')
    || SECRET_EXACT_NAMES.has(base)
    || SECRET_EXTS.some(ext => base.endsWith(ext) && base.length > ext.length)
  ) {
    return true;
  }
  if (filePath.split('/').some(part => SECRET_DIRS.has(part))) return true;
  if (filePath === '.docker/config.json' || filePath.endsWith('/.docker/config.json')) return true;
  const lower = filePath.toLowerCase();
  return (
    lower === '.pdd/agents.json'
    || lower.endsWith('/.pdd/agents.json')
    || lower === '.config/pdd/agents.json'
    || lower.endsWith('/.config/pdd/agents.json')
  );
}

export function isProtectedUploadPath(path) {
  if (typeof path !== 'string') return true;
  if (isSecretPath(path) || path === WORKSPACE_CONTROL_FILE) return true;
  const lowerPath = path.toLowerCase();
  if (lowerPath.endsWith('.prompt.svg') || lowerPath.endsWith('.arch.svg')) return true;
  return path.split('/').some(seg => {
    const lower = seg.toLowerCase();
    return lower === '.pdd' || lower === '.git';
  });
}

function normalizeGlobSlashes(input) {
  const replaced = input.trim().replaceAll('\\', '/').replace(/^\.\//, '');
  return replaced.replace(/\/+/g, '/').replace(/^\/+|\/+$/g, '');
}

function matchSegmentLinear(pattern, text) {
  const p = Array.from(pattern);
  const t = Array.from(text);
  let pi = 0;
  let ti = 0;
  let starIdx = -1;
  let matchIdx = 0;
  while (ti < t.length) {
    if (pi < p.length && (p[pi] === '?' || p[pi] === t[ti])) {
      pi += 1;
      ti += 1;
    } else if (pi < p.length && p[pi] === '*') {
      starIdx = pi;
      pi += 1;
      matchIdx = ti;
    } else if (starIdx !== -1) {
      pi = starIdx + 1;
      matchIdx += 1;
      ti = matchIdx;
    } else {
      return false;
    }
  }
  while (pi < p.length && p[pi] === '*') pi += 1;
  return pi === p.length;
}

function matchGlobSegments(globSegs, pathSegs) {
  const m = globSegs.length;
  const n = pathSegs.length;
  let prev = new Array(n + 1).fill(false);
  prev[0] = true;
  for (let i = 1; i <= m; i += 1) {
    const g = globSegs[i - 1];
    const curr = new Array(n + 1).fill(false);
    if (g === '**') {
      curr[0] = prev[0];
      for (let j = 1; j <= n; j += 1) {
        curr[j] = prev[j] || curr[j - 1];
      }
    } else {
      for (let j = 1; j <= n; j += 1) {
        if (prev[j - 1] && matchSegmentLinear(g, pathSegs[j - 1])) {
          curr[j] = true;
        }
      }
    }
    prev = curr;
  }
  return prev[n];
}

function compileGlobMatcher(glob) {
  const clean = normalizeGlobSlashes(glob);
  if (!clean || clean.length > MAX_ALLOWLIST_PATTERN_LEN) return null;
  const segments = [];
  for (const rawSeg of clean.split('/')) {
    let collapsed;
    if (rawSeg.length > 0 && [...rawSeg].every(c => c === '*')) {
      collapsed = rawSeg.length >= 2 ? '**' : '*';
    } else {
      collapsed = rawSeg.replace(/\*+/g, '*');
    }
    if (collapsed === '**' && segments.at(-1) === '**') continue;
    segments.push(collapsed);
  }
  let wildcards = 0;
  for (const seg of segments) {
    if (seg === '**') wildcards += 1;
    else {
      for (const ch of seg) {
        if (ch === '*' || ch === '?') wildcards += 1;
      }
    }
  }
  if (wildcards > MAX_GLOB_WILDCARDS) return null;
  return {
    raw: clean,
    matches(candidatePath) {
      if (!candidatePath) return false;
      const norm = normalizeGlobSlashes(candidatePath);
      if (!norm) return false;
      return matchGlobSegments(segments, norm.split('/'));
    },
  };
}

export function normalizeRuntimeRoot(raw) {
  if (typeof raw !== 'string' || !raw || raw.trim() !== raw || raw.length > MAX_ALLOWLIST_PATTERN_LEN) {
    return null;
  }
  if (raw.startsWith('/') || raw.startsWith('~') || hasWindowsDrivePrefix(raw)) return null;
  if (hasForbiddenRootChars(raw)) return null;
  const clean = raw.endsWith('/') ? raw.slice(0, -1) : raw;
  if (!clean || hasInvalidSegment(clean)) return null;
  return `${clean}/`;
}

function parseAllowlistEntry(raw) {
  if (typeof raw !== 'string' || !raw || raw.trim() !== raw || raw.length > MAX_ALLOWLIST_PATTERN_LEN) {
    return null;
  }
  if (raw.startsWith('/') || raw.startsWith('~') || hasWindowsDrivePrefix(raw)) return null;
  if (hasForbiddenAllowlistChars(raw)) return null;
  const hasWildcards = raw.includes('*') || raw.includes('?');
  if (raw.endsWith('/')) {
    const dir = raw.slice(0, -1);
    if (hasWildcards || !dir || hasInvalidSegment(dir)) return null;
    const prefix = `${dir}/`;
    return { raw, kind: 'dir', prefix, matches: path => path.startsWith(prefix) && path.length > prefix.length };
  }
  if (hasInvalidSegment(raw)) return null;
  if (hasWildcards) {
    const matcher = compileGlobMatcher(raw);
    if (!matcher) return null;
    return { raw, kind: 'glob', matches: path => matcher.matches(path) };
  }
  return { raw, kind: 'exact', matches: path => path === raw };
}

export function normalizeRuntimeIncludeEntry(raw) {
  if (typeof raw !== 'string' || !raw || raw.trim() !== raw || raw.length > MAX_ALLOWLIST_PATTERN_LEN) {
    return null;
  }
  if (raw.startsWith('/') || raw.startsWith('~') || raw.endsWith('/') || hasWindowsDrivePrefix(raw)) {
    return null;
  }
  if (hasForbiddenRootChars(raw) || hasInvalidSegment(raw)) return null;
  if (isProtectedUploadPath(raw) || raw === LEGACY_SOURCE_CONFIG_FILE) return null;
  return raw;
}

function normalizeLegacySourceIncludeEntry(raw) {
  if (typeof raw !== 'string' || !raw || raw.trim() !== raw || raw.length > MAX_ALLOWLIST_PATTERN_LEN) {
    return null;
  }
  const stripped = raw.startsWith('./') ? raw.slice(2) : raw;
  if (
    !stripped
    || stripped.trim() !== stripped
    || stripped.startsWith('/')
    || stripped.startsWith('~')
    || stripped.endsWith('/')
    || hasWindowsDrivePrefix(stripped)
  ) {
    return null;
  }
  if (/[\x00-\x1f\x7f\\]/.test(stripped)) return null;
  if (hasInvalidSegment(stripped) || isProtectedUploadPath(stripped) || stripped === LEGACY_SOURCE_CONFIG_FILE) {
    return null;
  }
  return stripped;
}

export function parseLegacySourceConfig(text) {
  let doc;
  try {
    doc = JSON.parse(text);
  } catch {
    throw new RuntimeScopeError('runtime-config-invalid', `${LEGACY_SOURCE_CONFIG_FILE} contains invalid JSON.`);
  }
  if (!doc || typeof doc !== 'object' || Array.isArray(doc)) {
    throw new RuntimeScopeError(
      'runtime-config-invalid',
      `${LEGACY_SOURCE_CONFIG_FILE} must be a JSON object with only an "include" array.`,
    );
  }
  const keys = Object.keys(doc);
  if (keys.length !== 1 || keys[0] !== 'include') {
    throw new RuntimeScopeError(
      'runtime-config-invalid',
      `${LEGACY_SOURCE_CONFIG_FILE} must contain only an "include" array of repository-relative file paths.`,
    );
  }
  if (!Array.isArray(doc.include)) {
    throw new RuntimeScopeError(
      'runtime-config-invalid',
      `"include" in ${LEGACY_SOURCE_CONFIG_FILE} must be an array of exact repository-relative file paths.`,
    );
  }
  const seen = new Set();
  const ordered = [];
  for (const item of doc.include) {
    if (typeof item !== 'string') {
      throw new RuntimeScopeError(
        'runtime-config-invalid',
        `"include" in ${LEGACY_SOURCE_CONFIG_FILE} must be an array of exact repository-relative file paths.`,
      );
    }
    const norm = normalizeLegacySourceIncludeEntry(item);
    if (!norm) {
      throw new RuntimeScopeError(
        'runtime-config-invalid',
        `Invalid "include" path "${item}" in ${LEGACY_SOURCE_CONFIG_FILE}: must be a safe repository-relative file path.`,
      );
    }
    if (!seen.has(norm)) {
      seen.add(norm);
      ordered.push(norm);
    }
  }
  return Object.freeze(ordered);
}

export function resolveRuntimeIncludeFromJson(policy, legacySourceJson = null) {
  if (Array.isArray(policy?.include)) {
    return Object.freeze({
      include: Object.freeze([...policy.include]),
      source: 'pdd.json',
      warning: legacySourceJson !== null && legacySourceJson !== undefined ? DEPRECATED_SOURCE_IGNORED_WARNING : null,
    });
  }
  if (legacySourceJson === null || legacySourceJson === undefined) {
    return Object.freeze({ include: null, source: 'none', warning: null });
  }
  const include = parseLegacySourceConfig(legacySourceJson);
  return Object.freeze({
    include,
    source: 'pdd-source.json',
    warning: DEPRECATED_SOURCE_WARNING,
  });
}

export function parseRuntimeUploadPolicyObject(doc) {
  if (!doc || typeof doc !== 'object' || Array.isArray(doc)) {
    throw new RuntimeScopeError('runtime-config-invalid', `${RUNTIME_CONFIG_FILE} must be a JSON object.`);
  }
  if (!Object.hasOwn(doc, 'runtime') || doc.runtime === null || doc.runtime === undefined) {
    return Object.freeze({ configured: false, root: null, upload_allowlist: null, include: null, _entries: null });
  }
  const rt = doc.runtime;
  if (typeof rt !== 'object' || Array.isArray(rt)) {
    throw new RuntimeScopeError('runtime-config-invalid', `"runtime" in ${RUNTIME_CONFIG_FILE} must be a JSON object.`);
  }
  for (const key of Object.keys(rt)) {
    if (key !== 'root' && key !== 'upload_allowlist' && key !== 'include') {
      throw new RuntimeScopeError(
        'runtime-config-invalid',
        `Unknown key "runtime.${key}" in ${RUNTIME_CONFIG_FILE}; allowed keys are "root", "upload_allowlist", and "include".`,
      );
    }
  }
  let root = null;
  if (Object.hasOwn(rt, 'root') && rt.root !== null && rt.root !== undefined) {
    root = normalizeRuntimeRoot(rt.root);
    if (!root) {
      throw new RuntimeScopeError(
        'runtime-config-invalid',
        `"runtime.root" in ${RUNTIME_CONFIG_FILE} must be a safe repository-relative directory path.`,
      );
    }
  }
  let entries = null;
  let rawList = null;
  if (Object.hasOwn(rt, 'upload_allowlist') && rt.upload_allowlist !== null && rt.upload_allowlist !== undefined) {
    if (!Array.isArray(rt.upload_allowlist)) {
      throw new RuntimeScopeError(
        'runtime-config-invalid',
        `"runtime.upload_allowlist" in ${RUNTIME_CONFIG_FILE} must be an array of safe repository-relative paths or glob patterns.`,
      );
    }
    entries = [];
    rawList = [];
    const seen = new Set();
    for (const item of rt.upload_allowlist) {
      if (typeof item !== 'string') {
        throw new RuntimeScopeError(
          'runtime-config-invalid',
          `"runtime.upload_allowlist" in ${RUNTIME_CONFIG_FILE} must be an array of safe repository-relative paths or glob patterns.`,
        );
      }
      const parsed = parseAllowlistEntry(item);
      if (!parsed) {
        throw new RuntimeScopeError(
          'runtime-config-invalid',
          `Invalid "runtime.upload_allowlist" pattern "${item}" in ${RUNTIME_CONFIG_FILE}: must be a safe repository-relative path, directory/, or bounded glob.`,
        );
      }
      if (!seen.has(item)) {
        seen.add(item);
        rawList.push(item);
        entries.push(parsed);
      }
    }
  }
  let include = null;
  if (Object.hasOwn(rt, 'include') && rt.include !== null && rt.include !== undefined) {
    if (!Array.isArray(rt.include)) {
      throw new RuntimeScopeError(
        'runtime-config-invalid',
        `"runtime.include" in ${RUNTIME_CONFIG_FILE} must be an array of exact repository-relative file paths.`,
      );
    }
    include = [];
    const seen = new Set();
    for (const item of rt.include) {
      if (typeof item !== 'string') {
        throw new RuntimeScopeError(
          'runtime-config-invalid',
          `"runtime.include" in ${RUNTIME_CONFIG_FILE} must be an array of exact repository-relative file paths.`,
        );
      }
      const norm = normalizeRuntimeIncludeEntry(item);
      if (!norm) {
        throw new RuntimeScopeError(
          'runtime-config-invalid',
          `Invalid "runtime.include" path "${item}" in ${RUNTIME_CONFIG_FILE}: must be an exact safe repository-relative file path.`,
        );
      }
      if (!seen.has(norm)) {
        seen.add(norm);
        include.push(norm);
      }
    }
  }
  if (root === null && entries === null && include === null) {
    throw new RuntimeScopeError(
      'runtime-config-invalid',
      `"runtime" in ${RUNTIME_CONFIG_FILE} must specify "root", "upload_allowlist", and/or "include".`,
    );
  }
  return Object.freeze({
    configured: root !== null || entries !== null,
    root,
    upload_allowlist: rawList ? Object.freeze(rawList) : null,
    include: include ? Object.freeze(include) : null,
    _entries: entries ? Object.freeze(entries) : null,
  });
}

export function parseRuntimeUploadPolicy(configJson) {
  let doc;
  try {
    doc = JSON.parse(configJson);
  } catch {
    throw new RuntimeScopeError('runtime-config-invalid', `${RUNTIME_CONFIG_FILE} contains invalid JSON.`);
  }
  return parseRuntimeUploadPolicyObject(doc);
}

function readRegularPolicyFile(root, fileName, io) {
  const realRoot = io.realpathSync(resolve(root));
  const full = join(realRoot, fileName);
  let stat;
  try {
    stat = io.lstatSync(full);
  } catch (err) {
    if (err?.code === 'ENOENT') return null;
    throw new RuntimeScopeError('runtime-config-unsafe', `${fileName}: cannot safely inspect configuration file.`);
  }
  if (stat.isSymbolicLink() || !stat.isFile()) {
    throw new RuntimeScopeError('runtime-config-unsafe', `${fileName} must be a regular file, not a symlink.`);
  }
  if (stat.size > MAX_POLICY_BYTES) {
    throw new RuntimeScopeError('runtime-config-unsafe', `${fileName} exceeds the maximum size limit.`);
  }
  const flags = (fs.constants?.O_RDONLY ?? 0) | (fs.constants?.O_NOFOLLOW ?? 0);
  let fd;
  try {
    fd = io.openSync(full, flags);
    const fstat = io.fstatSync(fd);
    if (!fstat.isFile() || fstat.size > MAX_POLICY_BYTES) {
      throw new RuntimeScopeError('runtime-config-unsafe', `${fileName} must be a regular local file within the size limit.`);
    }
    const buf = io.readFileSync(fd);
    return new TextDecoder('utf-8', { fatal: true }).decode(buf);
  } catch (err) {
    if (err instanceof RuntimeScopeError) throw err;
    throw new RuntimeScopeError('runtime-config-unsafe', `${fileName}: cannot safely read configuration file.`);
  } finally {
    if (fd !== undefined) {
      try { io.closeSync(fd); } catch { /* ignore */ }
    }
  }
}

function defaultIo(overrides = {}) {
  return {
    lstatSync: overrides.lstatSync ?? fs.lstatSync,
    openSync: overrides.openSync ?? fs.openSync,
    fstatSync: overrides.fstatSync ?? fs.fstatSync,
    readFileSync: overrides.readFileSync ?? fs.readFileSync,
    closeSync: overrides.closeSync ?? fs.closeSync,
    realpathSync: overrides.realpathSync ?? fs.realpathSync,
    spawnSync: overrides.spawnSync ?? childProcess.spawnSync,
  };
}

export function loadRuntimeUploadPolicy(root, ioOverrides = {}) {
  const io = defaultIo(ioOverrides);
  const text = readRegularPolicyFile(root, RUNTIME_CONFIG_FILE, io);
  if (text === null) {
    return Object.freeze({ configured: false, root: null, upload_allowlist: null, include: null, _entries: null });
  }
  return parseRuntimeUploadPolicy(text);
}

export function loadRuntimeInclude(root, policy, ioOverrides = {}) {
  const io = defaultIo(ioOverrides);
  const realRoot = io.realpathSync(resolve(root));
  const legacyFull = join(realRoot, LEGACY_SOURCE_CONFIG_FILE);
  if (Array.isArray(policy?.include)) {
    let legacyExists = false;
    try {
      io.lstatSync(legacyFull);
      legacyExists = true;
    } catch (err) {
      if (err?.code !== 'ENOENT') {
        throw new RuntimeScopeError(
          'runtime-config-unsafe',
          `${LEGACY_SOURCE_CONFIG_FILE}: cannot safely inspect configuration file.`,
        );
      }
    }
    return Object.freeze({
      include: Object.freeze([...policy.include]),
      source: 'pdd.json',
      warning: legacyExists ? DEPRECATED_SOURCE_IGNORED_WARNING : null,
    });
  }
  const text = readRegularPolicyFile(realRoot, LEGACY_SOURCE_CONFIG_FILE, io);
  return resolveRuntimeIncludeFromJson(policy, text);
}

const isValidWorkspaceAllowedPath = p =>
  typeof p === 'string'
  && !!p
  && !/[\\\x00-\x1f\x7f*?[\]{}:$%]/.test(p)
  && !p.startsWith('~')
  && !p.startsWith('/')
  && !p.replace(/\/$/, '').split('/').some(seg => !seg || seg === '.' || seg === '..' || seg.toLowerCase() === '.git');

export function loadPhysicalWorkspaceAllowedPaths(root, ioOverrides = {}) {
  const io = defaultIo(ioOverrides);
  const text = readRegularPolicyFile(root, WORKSPACE_CONTROL_FILE, io);
  if (text === null) return null;
  let doc;
  try {
    doc = JSON.parse(text);
  } catch {
    throw new RuntimeScopeError('workspace-config-invalid', `${WORKSPACE_CONTROL_FILE}: expected valid JSON.`);
  }
  if (
    !doc
    || typeof doc !== 'object'
    || Array.isArray(doc)
    || Object.keys(doc).length !== 1
    || !Array.isArray(doc.allowed_paths)
    || !doc.allowed_paths.every(isValidWorkspaceAllowedPath)
  ) {
    throw new RuntimeScopeError(
      'workspace-config-invalid',
      `${WORKSPACE_CONTROL_FILE}: expected only allowed_paths with safe repository-relative files or directory/ entries.`,
    );
  }
  return [...new Set(doc.allowed_paths)];
}

function matchesWorkspacePaths(workspaceAllowedPaths, path) {
  return workspaceAllowedPaths.some(allowed =>
    allowed.endsWith('/') ? path.startsWith(allowed) && path.length > allowed.length : path === allowed,
  );
}

export function allowsUploadPath(policy, path, workspaceAllowedPaths = null) {
  if (!isCanonicalRepoPath(path)) return { allowed: false, reason: 'non-canonical-path' };
  if (isProtectedUploadPath(path)) return { allowed: false, reason: 'protected-path' };
  if (policy?.configured) {
    if (policy.root && !(path.startsWith(policy.root) && path.length > policy.root.length)) {
      return { allowed: false, reason: 'outside-runtime-root' };
    }
    if (policy._entries) {
      if (!policy._entries.some(entry => entry.matches(path))) {
        return { allowed: false, reason: 'outside-upload-allowlist' };
      }
    } else if (Array.isArray(policy.upload_allowlist)) {
      const compiled = policy.upload_allowlist.map(parseAllowlistEntry).filter(Boolean);
      if (!compiled.some(entry => entry.matches(path))) {
        return { allowed: false, reason: 'outside-upload-allowlist' };
      }
    }
  }
  if (Array.isArray(workspaceAllowedPaths) && !matchesWorkspacePaths(workspaceAllowedPaths, path)) {
    return { allowed: false, reason: 'outside-workspace' };
  }
  return { allowed: true };
}

export function validateUploadEntries(policy, entries, workspaceAllowedPaths = null) {
  const allowed_paths = [];
  const rejected = [];
  for (const entry of entries) {
    if (policy?.configured && (entry.is_symlink || entry.has_symlink_ancestor)) {
      rejected.push({ path: entry.path, code: 'runtime-upload-symlink' });
      continue;
    }
    if (!allowsUploadPath(policy, entry.path, workspaceAllowedPaths).allowed) {
      rejected.push({ path: entry.path, code: 'runtime-upload-outside-allowlist' });
      continue;
    }
    allowed_paths.push(entry.path);
  }
  if (rejected.length > 0) {
    return { ok: false, allowed_paths: [], rejected };
  }
  return { ok: true, allowed_paths, rejected: [] };
}

export function checkRegularNoSymlink(root, relPath, ioOverrides = {}) {
  const io = defaultIo(ioOverrides);
  if (!isCanonicalRepoPath(relPath)) {
    throw new RuntimeScopeError('runtime-upload-outside-allowlist', `${relPath}: path is not a canonical repository-relative path.`);
  }
  const realRoot = io.realpathSync(resolve(root));
  const parts = relPath.split('/');
  let cur = realRoot;
  for (let i = 0; i < parts.length; i += 1) {
    cur = join(cur, parts[i]);
    const isLast = i + 1 === parts.length;
    let st;
    try {
      st = io.lstatSync(cur);
    } catch (err) {
      if (err?.code === 'ENOENT') return { exists: false };
      throw new RuntimeScopeError('runtime-upload-outside-allowlist', `${relPath}: cannot safely inspect path.`);
    }
    if (st.isSymbolicLink()) {
      throw new RuntimeScopeError(
        'runtime-upload-symlink',
        `${relPath}: symlinks are not allowed when pdd.json runtime upload scoping is configured.`,
      );
    }
    if (isLast) {
      if (!st.isFile()) {
        throw new RuntimeScopeError('runtime-upload-outside-allowlist', `${relPath}: only regular files may be uploaded.`);
      }
    } else if (!st.isDirectory()) {
      throw new RuntimeScopeError('runtime-upload-outside-allowlist', `${relPath}: ancestor is not a directory.`);
    }
  }
  let realLeaf;
  try {
    realLeaf = io.realpathSync(cur);
  } catch {
    throw new RuntimeScopeError('runtime-upload-outside-allowlist', `${relPath}: cannot resolve canonical path.`);
  }
  const prefix = realRoot.endsWith(sep) ? realRoot : realRoot + sep;
  if (!realLeaf.startsWith(prefix)) {
    throw new RuntimeScopeError('runtime-upload-symlink', `${relPath}: resolved path escapes repository root.`);
  }
  return { exists: true };
}

export function assertCaptureAllowed(root, policy, workspaceAllowedPaths, capture, ioOverrides = {}) {
  if (!policy?.configured || !capture || typeof capture !== 'object') return capture;
  const io = defaultIo(ioOverrides);
  const paths = new Set();
  if (Array.isArray(capture.files)) {
    for (const entry of capture.files) {
      const p = typeof entry === 'string' ? entry : entry?.path;
      if (typeof p === 'string') paths.add(p);
    }
  }
  if (Array.isArray(capture.sources)) {
    for (const entry of capture.sources) {
      const p = typeof entry === 'string' ? entry : entry?.path;
      if (typeof p === 'string') paths.add(p);
    }
  }
  if (capture.tar !== undefined && capture.tar !== null) {
    const archivePaths = tarPaths(capture.tar);
    if (archivePaths.size === 0 && (capture.sources?.length ?? 0) > 0) {
      throw new RuntimeScopeError(
        'runtime-upload-outside-allowlist',
        'Could not inspect source tar archive under pdd.json runtime upload policy.',
      );
    }
    for (const p of archivePaths) paths.add(p);
  }
  for (const path of paths) {
    const decision = allowsUploadPath(policy, path, workspaceAllowedPaths);
    if (!decision.allowed) {
      throw new RuntimeScopeError(
        'runtime-upload-outside-allowlist',
        `${path}: blocked by pdd.json runtime upload policy (${decision.reason}).`,
      );
    }
    checkRegularNoSymlink(root, path, io);
  }
  return capture;
}

async function readBodyBytes(body) {
  if (!body) return null;
  if (body instanceof Uint8Array) return body;
  if (body instanceof ArrayBuffer) return new Uint8Array(body);
  if (typeof body === 'string') return Buffer.from(body, 'utf8');
  if (typeof body.arrayBuffer === 'function') return new Uint8Array(await body.arrayBuffer());
  return null;
}

function tarEntriesWithBytes(bytes) {
  const entries = new Map();
  const data = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  let offset = 0;
  let nextName = null;
  while (offset + 512 <= data.length) {
    const block = data.subarray(offset, offset + 512);
    if (block.every(b => b === 0)) break;
    const field = (start, length) => {
      const end = block.indexOf(0, start);
      return Buffer.from(block.subarray(start, end >= start && end < start + length ? end : start + length)).toString('utf8');
    };
    const size = parseInt(field(124, 12).trim() || '0', 8);
    if (!Number.isFinite(size) || size < 0 || offset + 512 + size > data.length) return null;
    const type = String.fromCharCode(block[156] || 48);
    const body = data.subarray(offset + 512, offset + 512 + size);
    if (type === 'x') {
      const match = Buffer.from(body).toString('utf8').match(/(?:^|\n)\d+ path=([^\n]*)\n/);
      if (match) nextName = match[1];
    } else if (type === 'L') {
      nextName = Buffer.from(body).toString('utf8').replace(/\0+$/, '');
    } else {
      let name = field(0, 100);
      const prefix = field(345, 155);
      if (prefix && field(257, 5) === 'ustar') name = `${prefix}/${name}`;
      if (nextName) name = nextName;
      nextName = null;
      if (type === '0' || type === '\0' || type === '7') {
        entries.set(name.replace(/^\.\/+/, ''), Buffer.from(body));
      } else if (type !== '5') {
        // Non-regular entry inside upload tar (e.g. symlink type '2') must fail closed.
        return null;
      }
    }
    offset += 512 + Math.ceil(size / 512) * 512;
  }
  return entries;
}

function isSyntheticDirectProgramEntry(path, rawContent, root, policy, workspaceAllowedPaths, io) {
  if (path !== DIRECT_PROGRAM_STORY_PATH && path !== DIRECT_PROGRAM_TEST_PATH) return false;
  // Never exempt if a real file with this path exists on disk.
  try {
    io.lstatSync(join(io.realpathSync(resolve(root)), path));
    return false;
  } catch (err) {
    if (err?.code !== 'ENOENT') return false;
  }
  const text = Buffer.isBuffer(rawContent) ? rawContent.toString('utf8') : String(rawContent ?? '');
  if (path === DIRECT_PROGRAM_STORY_PATH) {
    return text === DIRECT_PROGRAM_STORY_MARKER;
  }
  try {
    const doc = JSON.parse(text);
    const step = Array.isArray(doc?.steps) && doc.steps.length === 1 ? doc.steps[0] : null;
    if (doc?.story_path !== DIRECT_PROGRAM_STORY_PATH || step?.step_id !== 'direct-program') return false;
    if (typeof step.entry_path !== 'string') return false;
    if (!allowsUploadPath(policy, step.entry_path, workspaceAllowedPaths).allowed) return false;
    checkRegularNoSymlink(root, step.entry_path, io);
    return true;
  } catch {
    return false;
  }
}

export function withRuntimeScopeFetchGuard(fetchFn, {
  root,
  policy,
  workspaceAllowedPaths = null,
  ioOverrides = {},
} = {}) {
  if (!policy?.configured || !root) return fetchFn;
  const io = defaultIo(ioOverrides);
  const validatePathAndContent = (path, content) => {
    const clean = String(path ?? '').replace(/^\.\/+/, '');
    if (isSyntheticDirectProgramEntry(clean, content, root, policy, workspaceAllowedPaths, io)) {
      return;
    }
    const decision = allowsUploadPath(policy, clean, workspaceAllowedPaths);
    if (!decision.allowed) {
      throw new RuntimeScopeError(
        'runtime-upload-outside-allowlist',
        `${clean}: blocked from hosted upload by pdd.json runtime upload policy (${decision.reason}).`,
      );
    }
    checkRegularNoSymlink(root, clean, io);
  };

  return async (url, init = {}) => {
    const method = String(init?.method || 'GET').toUpperCase();
    let pathname = '';
    try {
      pathname = new URL(String(url)).pathname;
    } catch {
      pathname = '';
    }
    if (method === 'POST' && /\/v1\/trees$/.test(pathname)) {
      const bytes = await readBodyBytes(init.body);
      if (!bytes) {
        throw new RuntimeScopeError('runtime-upload-outside-allowlist', 'Cannot verify /v1/trees upload payload under pdd.json runtime upload policy.');
      }
      let tree;
      try {
        tree = JSON.parse(Buffer.from(bytes).toString('utf8'));
      } catch {
        throw new RuntimeScopeError('runtime-upload-outside-allowlist', 'Malformed /v1/trees upload payload blocked by pdd.json runtime upload policy.');
      }
      if (!tree || typeof tree !== 'object' || !tree.files || typeof tree.files !== 'object' || Array.isArray(tree.files)) {
        throw new RuntimeScopeError('runtime-upload-outside-allowlist', 'Unexpected /v1/trees payload shape blocked by pdd.json runtime upload policy.');
      }
      for (const [filePath, content] of Object.entries(tree.files)) {
        validatePathAndContent(filePath, content);
      }
    } else if (method === 'POST' && /\/v1\/sources$/.test(pathname)) {
      const bytes = await readBodyBytes(init.body);
      const entries = bytes ? tarEntriesWithBytes(bytes) : null;
      if (!entries) {
        throw new RuntimeScopeError('runtime-upload-outside-allowlist', 'Cannot verify /v1/sources tar archive under pdd.json runtime upload policy.');
      }
      for (const [filePath, content] of entries) {
        validatePathAndContent(filePath, content);
      }
    } else if (method === 'POST' && /\/v1\/(?:check|try)$/.test(pathname)) {
      if (init.body && typeof init.body.get === 'function') {
        const inline = init.body.get('source');
        if (inline) {
          const bytes = await readBodyBytes(inline);
          const entries = bytes ? tarEntriesWithBytes(bytes) : null;
          if (!entries) {
            throw new RuntimeScopeError('runtime-upload-outside-allowlist', `Cannot verify inline source archive on ${pathname} under pdd.json runtime upload policy.`);
          }
          for (const [filePath, content] of entries) {
            validatePathAndContent(filePath, content);
          }
        }
      }
    }
    return fetchFn(url, init);
  };
}

// Active per-root overlays so nested callers (main + buildHostPorts) stay idempotent.
const activeOverlays = new Map();
const warnedLegacySourceRoots = new Set();

export function emitLegacySourceWarningOnce(root, warning, options = {}) {
  if (!warning) return;
  const key = `${resolve(root)}\0${warning}`;
  if (typeof options.onWarning === 'function') {
    warnedLegacySourceRoots.add(key);
    options.onWarning(warning);
    return;
  }
  if (options.emitWarning === false) {
    warnedLegacySourceRoots.add(key);
    return;
  }
  if (warnedLegacySourceRoots.has(key)) return;
  warnedLegacySourceRoots.add(key);
  try {
    process.stderr.write(`Warning: ${warning}\n`);
  } catch { /* ignore */ }
}

function appendVirtualGitFile(res, fileName) {
  if (!res || res.status !== 0 || res.stdout === null || res.stdout === undefined) return res;
  const rawText = Buffer.isBuffer(res.stdout) ? res.stdout.toString('utf8') : String(res.stdout);
  const existing = new Set(rawText.split('\0').filter(Boolean));
  if (existing.has(fileName)) return res;
  const suffix = (rawText.length > 0 && !rawText.endsWith('\0') ? '\0' : '') + fileName + '\0';
  const nextStdout = Buffer.isBuffer(res.stdout)
    ? Buffer.concat([res.stdout, Buffer.from(suffix, 'utf8')])
    : rawText + suffix;
  res.stdout = nextStdout;
  if (Array.isArray(res.output) && res.output.length > 1) {
    res.output[1] = nextStdout;
  }
  return res;
}

function makeSyntheticGitLsFiles(fileName, encoding) {
  const out = `${fileName}\0`;
  const payload = encoding ? out : Buffer.from(out, 'utf8');
  return {
    pid: 0,
    output: [null, payload, encoding ? '' : Buffer.alloc(0)],
    stdout: payload,
    stderr: encoding ? '' : Buffer.alloc(0),
    status: 0,
    signal: null,
    error: undefined,
  };
}

function collectAllowlistedExcludedSvgPaths(rootAbs, allowlistedFiles, io) {
  const svgPaths = new Set();
  const safePath = rel =>
    typeof rel === 'string' && !!rel && rel !== '.' && !rel.includes('\\') && !/[\x00-\x1f\x7f]/.test(rel)
    && !rel.startsWith('/') && !hasWindowsDrivePrefix(rel) && !rel.split('/').includes('..') && rel.split('/')[0] !== '.git';
  for (const file of allowlistedFiles) {
    if (!file.endsWith('.md')) continue;
    let text;
    try {
      const full = join(rootAbs, file);
      const st = io.lstatSync(full);
      if (!st.isFile() || st.size > MAX_POLICY_BYTES) continue;
      text = io.readFileSync(full, 'utf8');
    } catch {
      continue;
    }
    if (!/\.(?:prompt|arch)\.svg/i.test(text)) continue;
    for (const m of text.matchAll(/!?\[[^\]\r\n]*\]\(\s*(?:<([^<>\r\n]+)>|([^\s()<>]+))/g)) {
      const raw = (m[1] ?? m[2] ?? '').trim().split(/[?#]/, 1)[0];
      if (!raw || raw.startsWith('#') || /^(?:[a-z][a-z0-9+.-]*:|\/\/)/i.test(raw)) continue;
      let decoded = raw;
      try { decoded = decodeURIComponent(raw); } catch { /* keep */ }
      if (!/\.(?:prompt|arch)\.svg$/i.test(decoded)) continue;
      const rel = posix.normalize(posix.join(posix.dirname(file), decoded));
      if (safePath(rel) && isValidWorkspaceAllowedPath(rel)) svgPaths.add(rel);
    }
  }
  return [...svgPaths];
}

export function installRuntimeScopeOverlay(root, options = {}) {
  if (typeof root !== 'string' || !root || !fs.existsSync(root)) {
    return {
      configured: false,
      policy: Object.freeze({ configured: false, root: null, upload_allowlist: null, include: null, _entries: null }),
      workspaceAllowedPaths: null,
      include: null,
      includeSource: 'none',
      deprecationWarning: null,
      refresh: () => {},
      cleanup: () => {},
    };
  }
  const rootAbs = resolve(root);
  let rootReal = rootAbs;
  try { rootReal = fs.realpathSync(rootAbs); } catch { /* keep */ }

  const revalidatePolicyAndWorkspace = (io, basePolicy, baseWorkspace, baseInclude) => {
    // Re-validate pdd.json, pdd-workspace.json, and legacy pdd-source.json against disk using raw original I/O so live tampering fails closed.
    const livePolicy = loadRuntimeUploadPolicy(rootReal, io);
    const liveWorkspace = loadPhysicalWorkspaceAllowedPaths(rootReal, io);
    const liveInclude = loadRuntimeInclude(rootReal, livePolicy, io);
    if (
      livePolicy.configured !== basePolicy.configured
      || livePolicy.root !== basePolicy.root
      || JSON.stringify(livePolicy.upload_allowlist) !== JSON.stringify(basePolicy.upload_allowlist)
      || JSON.stringify(liveWorkspace) !== JSON.stringify(baseWorkspace)
      || JSON.stringify(liveInclude.include) !== JSON.stringify(baseInclude)
    ) {
      throw new RuntimeScopeError(
        'runtime-config-unsafe',
        'pdd.json or pdd-source.json changed during hosted execution; retry the command.',
      );
    }
    if (Array.isArray(liveInclude.include)) {
      for (const incPath of liveInclude.include) {
        if (livePolicy.configured) {
          const decision = allowsUploadPath(livePolicy, incPath, liveWorkspace);
          if (!decision.allowed) {
            throw new RuntimeScopeError(
              'runtime-upload-outside-allowlist',
              `${incPath}: included path is blocked by pdd.json runtime upload policy (${decision.reason}).`,
            );
          }
        }
        checkRegularNoSymlink(rootReal, incPath, io);
      }
    }
  };

  const existing = activeOverlays.get(rootReal);
  if (existing) {
    revalidatePolicyAndWorkspace(
      existing.origIo,
      existing.policy,
      existing.workspaceAllowedPaths,
      existing.include,
    );
    return {
      configured: existing.configured,
      policy: existing.policy,
      workspaceAllowedPaths: existing.workspaceAllowedPaths,
      include: existing.include,
      includeSource: existing.includeSource,
      deprecationWarning: existing.deprecationWarning,
      origIo: existing.origIo,
      refresh: existing.refresh,
      cleanup: () => {},
    };
  }

  const origIo = {
    lstatSync: fs.lstatSync,
    statSync: fs.statSync,
    openSync: fs.openSync,
    fstatSync: fs.fstatSync,
    readFileSync: fs.readFileSync,
    closeSync: fs.closeSync,
    realpathSync: fs.realpathSync,
    spawnSync: childProcess.spawnSync,
  };

  const policy = loadRuntimeUploadPolicy(rootReal, origIo);
  const workspaceAllowedPaths = loadPhysicalWorkspaceAllowedPaths(rootReal, origIo);
  const includeInfo = loadRuntimeInclude(rootReal, policy, origIo);

  if (includeInfo.warning) {
    emitLegacySourceWarningOnce(rootReal, includeInfo.warning, options);
  }

  if (Array.isArray(includeInfo.include)) {
    for (const incPath of includeInfo.include) {
      if (policy.configured) {
        const decision = allowsUploadPath(policy, incPath, workspaceAllowedPaths);
        if (!decision.allowed) {
          throw new RuntimeScopeError(
            'runtime-upload-outside-allowlist',
            `${incPath}: included path is blocked by pdd.json runtime upload policy (${decision.reason}).`,
          );
        }
      }
      checkRegularNoSymlink(rootReal, incPath, origIo);
    }
  }

  const needsWorkspaceOverlay = policy.configured;
  const needsSourceOverlay = includeInfo.source === 'pdd.json';
  if (!needsWorkspaceOverlay && !needsSourceOverlay) {
    return {
      configured: false,
      policy,
      workspaceAllowedPaths,
      include: includeInfo.include,
      includeSource: includeInfo.source,
      deprecationWarning: includeInfo.warning,
      origIo,
      refresh: () => {
        revalidatePolicyAndWorkspace(origIo, policy, workspaceAllowedPaths, includeInfo.include);
      },
      cleanup: () => {},
    };
  }

  const materializeAllowedPaths = () => {
    const listed = origIo.spawnSync('git', ['ls-files', '-z', '-co', '--exclude-standard'], {
      cwd: rootReal,
      maxBuffer: 512 * 1024 * 1024,
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    if (listed.status !== 0 || !listed.stdout) {
      throw new RuntimeScopeError(
        'runtime-config-unsafe',
        'Could not enumerate Git-visible files to enforce pdd.json runtime upload policy.',
      );
    }
    const gitVisible = listed.stdout.toString('utf8').split('\0').filter(Boolean);
    const allowlistedRegular = [];
    for (const rel of gitVisible) {
      if (!allowsUploadPath(policy, rel, workspaceAllowedPaths).allowed) continue;
      const checked = checkRegularNoSymlink(rootReal, rel, origIo);
      if (!checked.exists) continue;
      if (!isValidWorkspaceAllowedPath(rel)) continue;
      allowlistedRegular.push(rel);
    }
    // Include 0-byte excluded *.prompt.svg / *.arch.svg card references from allowlisted prompts so
    // runtime-client's pre-strip capture does not fail on generated cards; withExcludedPromptSvgOverlay
    // serves 0 bytes and stripExcludedPromptSvgsFromCapture strips them before Layer 2/3 verification.
    const virtualCardPaths = collectAllowlistedExcludedSvgPaths(rootReal, allowlistedRegular, origIo);
    return [...new Set([...allowlistedRegular, ...virtualCardPaths])].sort();
  };

  const materialized = needsWorkspaceOverlay ? materializeAllowedPaths() : null;

  const tmpDir = fs.mkdtempSync(join(tmpdir(), 'pdd-runtime-scope-'));
  const virtualPolicyFile = needsWorkspaceOverlay ? join(tmpDir, WORKSPACE_CONTROL_FILE) : null;
  if (virtualPolicyFile) {
    fs.writeFileSync(virtualPolicyFile, JSON.stringify({ allowed_paths: materialized }), { mode: 0o600 });
  }
  const virtualSourceFile = needsSourceOverlay ? join(tmpDir, LEGACY_SOURCE_CONFIG_FILE) : null;
  if (virtualSourceFile) {
    fs.writeFileSync(virtualSourceFile, JSON.stringify({ include: includeInfo.include ?? [] }), { mode: 0o600 });
  }

  const roots = rootReal === rootAbs ? [rootAbs] : [rootAbs, rootReal];
  const rootSet = new Set(roots);
  const workspaceTargetPaths = needsWorkspaceOverlay
    ? new Set(roots.map(r => join(r, WORKSPACE_CONTROL_FILE)))
    : null;
  const sourceTargetPaths = needsSourceOverlay
    ? new Set(roots.map(r => join(r, LEGACY_SOURCE_CONFIG_FILE)))
    : null;

  const mapVirtualPath = p => {
    if (typeof p !== 'string') return p;
    const abs = resolve(p);
    if (workspaceTargetPaths?.has(abs)) return virtualPolicyFile;
    if (sourceTargetPaths?.has(abs)) return virtualSourceFile;
    return p;
  };
  const isReadOnlyOpen = flags => {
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
  };

  fs.lstatSync = function (p, opts) {
    const mapped = mapVirtualPath(p);
    return arguments.length > 1 ? origIo.lstatSync.call(this, mapped, opts) : origIo.lstatSync.call(this, mapped);
  };
  fs.statSync = function (p, opts) {
    const mapped = mapVirtualPath(p);
    return arguments.length > 1 ? origIo.statSync.call(this, mapped, opts) : origIo.statSync.call(this, mapped);
  };
  fs.openSync = function (p, flags, mode) {
    const mapped = isReadOnlyOpen(flags) ? mapVirtualPath(p) : p;
    if (arguments.length === 1) return origIo.openSync.call(this, mapped);
    if (arguments.length === 2) return origIo.openSync.call(this, mapped, flags);
    return origIo.openSync.call(this, mapped, flags, mode);
  };
  fs.readFileSync = function (p, opts) {
    const mapped = mapVirtualPath(p);
    return arguments.length > 1 ? origIo.readFileSync.call(this, mapped, opts) : origIo.readFileSync.call(this, mapped);
  };
  childProcess.spawnSync = function (cmd, args, opts) {
    if (cmd === 'git' && Array.isArray(args) && args[0] === 'ls-files' && args.includes('-z')) {
      const cwdAbs = resolve(opts?.cwd ?? process.cwd());
      let cwdReal = cwdAbs;
      try { cwdReal = origIo.realpathSync(cwdAbs); } catch { /* keep */ }
      if (rootSet.has(cwdAbs) || rootSet.has(cwdReal)) {
        if (args.includes('--')) {
          if (needsWorkspaceOverlay && args.at(-1) === WORKSPACE_CONTROL_FILE) {
            return makeSyntheticGitLsFiles(WORKSPACE_CONTROL_FILE, opts?.encoding);
          }
          if (needsSourceOverlay && args.at(-1) === LEGACY_SOURCE_CONFIG_FILE) {
            return makeSyntheticGitLsFiles(LEGACY_SOURCE_CONFIG_FILE, opts?.encoding);
          }
        } else if (needsSourceOverlay && args.includes('-co')) {
          const res = origIo.spawnSync.apply(this, arguments);
          return appendVirtualGitFile(res, LEGACY_SOURCE_CONFIG_FILE);
        }
      }
    }
    return origIo.spawnSync.apply(this, arguments);
  };
  syncBuiltinESMExports();

  let restored = false;
  const cleanup = () => {
    if (restored) return;
    restored = true;
    process.removeListener('exit', cleanup);
    activeOverlays.delete(rootReal);
    fs.lstatSync = origIo.lstatSync;
    fs.statSync = origIo.statSync;
    fs.openSync = origIo.openSync;
    fs.readFileSync = origIo.readFileSync;
    childProcess.spawnSync = origIo.spawnSync;
    syncBuiltinESMExports();
    try { fs.rmSync(tmpDir, { recursive: true, force: true }); } catch { /* ignore */ }
  };
  process.once('exit', cleanup);

  const refresh = () => {
    if (restored) return;
    revalidatePolicyAndWorkspace(origIo, policy, workspaceAllowedPaths, includeInfo.include);
    if (virtualPolicyFile) {
      const nextMaterialized = materializeAllowedPaths();
      const tmpPolicyFile = join(tmpDir, `${WORKSPACE_CONTROL_FILE}.refresh.tmp`);
      try {
        fs.writeFileSync(tmpPolicyFile, JSON.stringify({ allowed_paths: nextMaterialized }), { mode: 0o600 });
        fs.renameSync(tmpPolicyFile, virtualPolicyFile);
      } catch (err) {
        try { fs.rmSync(tmpPolicyFile, { force: true }); } catch { /* ignore */ }
        throw err;
      }
    }
  };

  const handle = {
    configured: policy.configured,
    policy,
    workspaceAllowedPaths,
    include: includeInfo.include,
    includeSource: includeInfo.source,
    deprecationWarning: includeInfo.warning,
    origIo,
    refresh,
    cleanup,
  };
  activeOverlays.set(rootReal, handle);
  return handle;
}

function stripVerbatimPrefix(p) {
  if (p.startsWith('\\\\?\\UNC\\')) return '\\\\' + p.slice(8);
  if (p.startsWith('\\\\?\\')) return p.slice(4);
  return p;
}

function normalizeOverlayPathKey(p, isWin32) {
  let s = stripVerbatimPrefix(p);
  if (isWin32) {
    s = s.replaceAll('/', '\\').toLowerCase();
  }
  return s;
}

function splitRawParentAndBase(rawPath, isWin32) {
  if (typeof rawPath !== 'string' || !rawPath) return null;
  const lastSlash = rawPath.lastIndexOf('/');
  const lastSep = isWin32 ? Math.max(lastSlash, rawPath.lastIndexOf('\\')) : lastSlash;
  if (lastSep === -1) {
    if (isWin32 && /^[a-zA-Z]:/.test(rawPath)) {
      const base = rawPath.slice(2);
      return base ? { rawParent: rawPath.slice(0, 2), base } : null;
    }
    return { rawParent: '.', base: rawPath };
  }
  const base = rawPath.slice(lastSep + 1);
  if (!base) return null;
  if (lastSep === 0) {
    return { rawParent: rawPath.slice(0, 1), base };
  }
  if (isWin32 && lastSep === 2 && /^[a-zA-Z]:/.test(rawPath)) {
    return { rawParent: rawPath.slice(0, 3), base };
  }
  if (isWin32 && lastSep === 6 && /^\\\\\?\\[a-zA-Z]:\\/.test(rawPath)) {
    return { rawParent: rawPath.slice(0, 7), base };
  }
  return { rawParent: rawPath.slice(0, lastSep), base };
}

/**
 * Read-only fs + git ls-files overlay hiding any leftover root `pdd-bindings.json`
 * from `@promptdriven/runtime-client` (which inspects the repo via sync `fs` calls
 * and `git ls-files`) so stale or malformed owner lists never block hosted commands
 * (`pdd test`, `pdd lint --remote`, `pdd <PROMPT|STORY|.>`, `pdd mcp`).
 *
 * Always install AFTER `installRuntimeScopeOverlay` so `scopeOverlay.origIo` stays raw,
 * and unwind in strict LIFO order.
 */
export function installIgnoredBindingsOverlay(root, options = {}) {
  if (typeof root !== 'string' || !root) return { cleanup: () => {} };
  const isWin32 = (options?.platform ?? process.platform) === 'win32';
  const origRealpathSync = fs.realpathSync.native ?? fs.realpathSync;
  const rootAbs = resolve(root);
  let rootReal = rootAbs;
  try { rootReal = origRealpathSync(root); } catch { /* keep rootAbs */ }
  const rootKeys = new Set([
    normalizeOverlayPathKey(rootAbs, isWin32),
    normalizeOverlayPathKey(rootReal, isWin32),
  ]);
  const isBindingsBase = name => (
    isWin32 ? name.toLowerCase() === 'pdd-bindings.json' : name === 'pdd-bindings.json'
  );
  const isIgnored = p => {
    let candidate = null;
    if (typeof p === 'string') candidate = p;
    else if (p instanceof URL && p.protocol === 'file:') {
      try { candidate = fileURLToPath(p); } catch { return false; }
    } else if (Buffer.isBuffer(p)) candidate = p.toString('utf8');
    else return false;
    const split = splitRawParentAndBase(candidate, isWin32);
    if (!split || !isBindingsBase(split.base)) return false;
    // Resolve the raw parent directory before path.resolve() can collapse `..` past symlinks.
    try {
      const parentReal = origRealpathSync(split.rawParent);
      return rootKeys.has(normalizeOverlayPathKey(parentReal, isWin32));
    } catch {
      const fallbackParent = resolve(stripVerbatimPrefix(split.rawParent));
      return rootKeys.has(normalizeOverlayPathKey(fallbackParent, isWin32));
    }
  };
  const enoent = (op, p) => Object.assign(
    new Error(`ENOENT: no such file or directory, ${op} '${String(p)}'`),
    { code: 'ENOENT', syscall: op, path: String(p) },
  );
  const orig = {
    existsSync: fs.existsSync,
    accessSync: fs.accessSync,
    lstatSync: fs.lstatSync,
    statSync: fs.statSync,
    openSync: fs.openSync,
    readFileSync: fs.readFileSync,
    spawnSync: childProcess.spawnSync,
  };
  let active = true;
  fs.existsSync = function (p) {
    if (isIgnored(p)) return false;
    return orig.existsSync.call(this, p);
  };
  fs.accessSync = function (p, mode) {
    if (isIgnored(p)) throw enoent('access', p);
    return arguments.length > 1 ? orig.accessSync.call(this, p, mode) : orig.accessSync.call(this, p);
  };
  fs.lstatSync = function (p, opts) {
    if (isIgnored(p)) {
      if (opts?.throwIfNoEntry === false) return undefined;
      throw enoent('lstat', p);
    }
    return arguments.length > 1 ? orig.lstatSync.call(this, p, opts) : orig.lstatSync.call(this, p);
  };
  fs.statSync = function (p, opts) {
    if (isIgnored(p)) {
      if (opts?.throwIfNoEntry === false) return undefined;
      throw enoent('stat', p);
    }
    return arguments.length > 1 ? orig.statSync.call(this, p, opts) : orig.statSync.call(this, p);
  };
  fs.openSync = function (p, flags, mode) {
    if (isIgnored(p)) throw enoent('open', p);
    if (arguments.length === 1) return orig.openSync.call(this, p);
    if (arguments.length === 2) return orig.openSync.call(this, p, flags);
    return orig.openSync.call(this, p, flags, mode);
  };
  fs.readFileSync = function (p, opts) {
    if (isIgnored(p)) throw enoent('open', p);
    return arguments.length > 1 ? orig.readFileSync.call(this, p, opts) : orig.readFileSync.call(this, p);
  };
  const isAbsoluteDir = dir => (
    isWin32 ? /^[a-zA-Z]:[\\/]|^\\\\/.test(dir) || isAbsolute(dir) : isAbsolute(dir)
  );
  const parseGitLsFiles = (args, baseCwd) => {
    if (!Array.isArray(args)) return null;
    let effectiveCwd;
    try {
      effectiveCwd = origRealpathSync(baseCwd);
    } catch {
      effectiveCwd = resolve(baseCwd);
    }
    let i = 0;
    while (i < args.length) {
      const arg = args[i];
      if (arg === '-c' && i + 1 < args.length) {
        i += 2;
        continue;
      }
      if (arg === '-C' && i + 1 < args.length) {
        const dir = args[i + 1];
        if (typeof dir === 'string' && dir.length > 0) {
          const nextRaw = isAbsoluteDir(dir) ? dir : `${effectiveCwd}${sep}${dir}`;
          try {
            effectiveCwd = origRealpathSync(nextRaw);
          } catch {
            effectiveCwd = resolve(effectiveCwd, dir);
          }
        }
        i += 2;
        continue;
      }
      if (
        arg === '-p' || arg === '--paginate' || arg === '-P' || arg === '--no-pager'
        || arg === '--no-replace-objects' || arg === '--bare'
        || arg === '--no-optional-locks' || arg === '--literal-pathspecs'
        || arg === '--glob-pathspecs' || arg === '--noglob-pathspecs'
        || arg === '--icase-pathspecs'
      ) {
        i += 1;
        continue;
      }
      if (arg === 'ls-files') {
        return { effectiveCwd, subArgs: args.slice(i + 1) };
      }
      return null;
    }
    return null;
  };
  childProcess.spawnSync = function (cmd, args, opts) {
    const res = orig.spawnSync.apply(this, arguments);
    const isGitCmd = cmd === 'git' || (isWin32 && typeof cmd === 'string' && cmd.toLowerCase() === 'git.exe');
    if (isGitCmd && res?.status === 0 && res.stdout != null) {
      const rawCwd = opts?.cwd instanceof URL && opts.cwd.protocol === 'file:'
        ? fileURLToPath(opts.cwd)
        : (opts?.cwd ?? process.cwd());
      const parsed = parseGitLsFiles(args, rawCwd);
      if (parsed && rootKeys.has(normalizeOverlayPathKey(parsed.effectiveCwd, isWin32))) {
        const ddIdx = parsed.subArgs.indexOf('--');
        const flagArgs = ddIdx === -1 ? parsed.subArgs : parsed.subArgs.slice(0, ddIdx);
        const nul = flagArgs.includes('-z');
        if (Buffer.isBuffer(res.stdout)) {
          const sepByte = nul ? 0 : 0x0a;
          const chunks = [];
          let removed = false;
          let start = 0;
          const buf = res.stdout;
          while (start < buf.length) {
            const idx = buf.indexOf(sepByte, start);
            const end = idx === -1 ? buf.length : idx;
            let entryEnd = end;
            if (!nul && isWin32 && entryEnd > start && buf[entryEnd - 1] === 0x0d) entryEnd -= 1;
            const entryBuf = buf.subarray(start, entryEnd);
            const matches = entryBuf.length === 17 && isBindingsBase(entryBuf.toString('latin1'));
            if (matches) {
              removed = true;
            } else {
              chunks.push(buf.subarray(start, idx === -1 ? buf.length : idx + 1));
            }
            if (idx === -1) break;
            start = idx + 1;
          }
          if (removed) {
            res.stdout = Buffer.concat(chunks);
            if (Array.isArray(res.output)) res.output[1] = res.stdout;
          }
        } else {
          const sepChar = nul ? '\0' : '\n';
          const parts = String(res.stdout).split(sepChar);
          const filtered = parts.filter(entry => {
            const normalized = !nul && isWin32 ? entry.replace(/\r$/, '') : entry;
            return !isBindingsBase(normalized);
          });
          if (filtered.length !== parts.length) {
            res.stdout = filtered.join(sepChar);
            if (Array.isArray(res.output)) res.output[1] = res.stdout;
          }
        }
      }
    }
    return res;
  };
  syncBuiltinESMExports();
  return {
    cleanup() {
      if (!active) return;
      active = false;
      fs.existsSync = orig.existsSync;
      fs.accessSync = orig.accessSync;
      fs.lstatSync = orig.lstatSync;
      fs.statSync = orig.statSync;
      fs.openSync = orig.openSync;
      fs.readFileSync = orig.readFileSync;
      childProcess.spawnSync = orig.spawnSync;
      syncBuiltinESMExports();
    },
  };
}
