// Layer-0 Git repository context and file listing primitives.
import { execFile as execFileCallback, spawnSync } from 'node:child_process';
import { lstatSync, readdirSync, readFileSync, realpathSync } from 'node:fs';
import { join } from 'node:path';
import { promisify } from 'node:util';
import { compileGlobMatcher } from './glob-match.mjs';

const execFileAsync = promisify(execFileCallback);

const DEFAULT_IGNORED_DIRS = new Set([
  '.git',
  'node_modules',
  'build',
  'dist',
  '__pycache__',
  '.pytest_cache',
  '.venv',
  'venv',
  'target',
]);
const MAX_GITIGNORE_BYTES = 512 * 1024;

/**
 * Resolve `{ toplevel, commonDir }` (canonicalized via `realpathSync`) for the Git checkout at `cwd`,
 * or return `null` when `cwd` is outside a Git repository.
 */
export async function gitContext(cwd, ports = {}) {
  const exec = ports.execFile ?? ((file, args, options) => execFileAsync(file, args, { ...options, encoding: 'utf8' }));
  try {
    const read = async args => String((await exec('git', args, { cwd })).stdout ?? '').trim();
    return {
      toplevel: realpathSync(await read(['rev-parse', '--show-toplevel'])),
      commonDir: realpathSync(await read(['rev-parse', '--path-format=absolute', '--git-common-dir'])),
    };
  } catch {
    return null;
  }
}

/**
 * Resolve the canonical Git repository top-level directory for `cwd`, or `null` if unavailable.
 */
export async function resolveRepoRoot(cwd, ports = {}) {
  const ctx = await gitContext(cwd, ports);
  return ctx?.toplevel ?? null;
}

/**
 * Synchronously list all Git-tracked and non-ignored untracked files under `root`, sorted uniquely.
 * Throws an error with `name = 'PreflightError'` and `exitCode = 5` if Git listing fails.
 */
export function gitFiles(root) {
  const listed = spawnSync('git', ['ls-files', '-z', '-co', '--exclude-standard'], {
    cwd: root,
    maxBuffer: 512 * 1024 * 1024,
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  if (listed.status !== 0) {
    const err = new Error('pdd could not list the Git files of this repository.');
    err.name = 'PreflightError';
    err.exitCode = 5;
    throw err;
  }
  return [...new Set(listed.stdout.toString('utf8').split('\0').filter(Boolean))].sort();
}

function parseGitignoreFile(absPath, baseRelDir) {
  let raw;
  try {
    const st = lstatSync(absPath);
    if (st.isSymbolicLink() || !st.isFile() || st.size > MAX_GITIGNORE_BYTES) return [];
    raw = readFileSync(absPath, 'utf8');
  } catch {
    return [];
  }
  const rules = [];
  for (const rawLine of raw.split(/\r?\n/)) {
    const line = rawLine.replace(/(?<!\\)\s+$/, '');
    if (!line || line.startsWith('#')) continue;
    let pattern = line;
    let negated = false;
    if (pattern.startsWith('!')) {
      negated = true;
      pattern = pattern.slice(1);
    } else if (pattern.startsWith('\\#') || pattern.startsWith('\\!')) {
      pattern = pattern.slice(1);
    }
    if (!pattern) continue;
    let dirOnly = false;
    if (pattern.endsWith('/')) {
      dirOnly = true;
      pattern = pattern.replace(/\/+$/, '');
    }
    if (!pattern) continue;
    const leadingSlash = pattern.startsWith('/');
    if (leadingSlash) pattern = pattern.replace(/^\/+/, '');
    if (!pattern) continue;
    const anchored = leadingSlash || pattern.includes('/');
    const globSpec = anchored
      ? (baseRelDir ? `${baseRelDir}/${pattern}` : pattern)
      : (baseRelDir ? `${baseRelDir}/**/${pattern}` : `**/${pattern}`);
    const matcher = compileGlobMatcher(globSpec);
    const directMatcher = !anchored && baseRelDir ? compileGlobMatcher(`${baseRelDir}/${pattern}`) : (!anchored ? compileGlobMatcher(pattern) : null);
    if (!matcher && !directMatcher) continue;
    rules.push({ negated, dirOnly, matcher, directMatcher });
  }
  return rules;
}

function isIgnoredByRules(relPath, isDir, rules) {
  let ignored = false;
  for (const rule of rules) {
    if (rule.dirOnly && !isDir) continue;
    const matched = (rule.matcher && rule.matcher.test(relPath)) || (rule.directMatcher && rule.directMatcher.test(relPath));
    if (matched) ignored = !rule.negated;
  }
  return ignored;
}

/**
 * Symlink-safe, `.gitignore`-aware filesystem walk fallback for non-`.git` / air-gapped workspaces.
 * Skips `.git/`, `node_modules/`, `build/`, `dist/`, `__pycache__/`, `.pytest_cache/`, `.venv/`, `venv/`, and `target/`.
 */
export function walkWorkspaceFiles(root) {
  const realRoot = realpathSync(root);
  const collected = [];
  const walk = (absDir, relDir, inheritedRules) => {
    const localRules = parseGitignoreFile(join(absDir, '.gitignore'), relDir);
    const rules = localRules.length ? [...inheritedRules, ...localRules] : inheritedRules;
    let entries;
    try {
      entries = readdirSync(absDir, { withFileTypes: true });
    } catch {
      return;
    }
    entries.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
    for (const entry of entries) {
      if (entry.isSymbolicLink()) continue;
      const name = entry.name;
      const rel = relDir ? `${relDir}/${name}` : name;
      if (entry.isDirectory()) {
        if (DEFAULT_IGNORED_DIRS.has(name)) continue;
        if (isIgnoredByRules(rel, true, rules)) continue;
        walk(join(absDir, name), rel, rules);
      } else if (entry.isFile()) {
        if (name !== '.gitignore' && isIgnoredByRules(rel, false, rules)) continue;
        collected.push(rel);
      }
    }
  };
  walk(realRoot, '', []);
  return [...new Set(collected)].sort();
}
