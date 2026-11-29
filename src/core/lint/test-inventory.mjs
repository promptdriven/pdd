// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

// Structural `pdd lint --diff [BASE]` checks: BASE..WORKTREE diff, focused-test .only markers, conflict markers, shadow binaries, and harness/snapshot edits.
import { spawnSync } from 'node:child_process';
import { lstatSync, realpathSync } from 'node:fs';
import { join } from 'node:path';
import { isTestPromptPath } from '../../file-owner.mjs';
import { isJsTestPath } from '../../shared/test-paths.mjs';
import { causeText } from '../../shared/safe-read.mjs';
import { buildLineStarts, formatTeachingDetail, lineNumberAt, readSafeUtf8, resolveDefaultBaseRef } from './diagnostics.mjs';

export { resolveDefaultBaseRef };

const UTILITY_TEST_DIR = /(?:^|\/)(?:helpers?|fixtures?|mocks?|__mocks__|__fixtures__)\//i;
const DOC_OR_FIXTURE_PATH = /(?:^|\/)(?:docs?|fixtures?|__fixtures__)\/|\.md$/i;
const SNAPSHOT_PATH = /\.snap$|(?:^|\/)__snapshots__\//i;
const HARNESS_PATH = /(?:^|\/)(?:pdd\.json|rules\/lint\/[^/]+\.json|package\.json|vitest\.config\.[^/]+|jest\.config\.[^/]+|pytest\.ini|pyproject\.toml|conftest\.py|tox\.ini|setup\.cfg|\.github\/workflows\/[^/]+\.ya?ml)$/i;
export const SHADOW_RUNTIME_BINS = ['node', 'npm', 'python', 'python3', 'pytest', 'go', 'cargo', 'sh', 'bash'];
const SHADOW_RUNTIME_BIN_SET = new Set(SHADOW_RUNTIME_BINS);
const SHADOW_BIN_ALL_PATHSPECS = [':(glob)**/node_modules/.bin/**', ':(glob)**/.venv/bin/**', ':(glob)**/venv/bin/**'];
const SHADOW_BIN_VENV_PATHSPECS = [':(glob)**/.venv/bin/**', ':(glob)**/venv/bin/**'];

function maskJsNonCode(source) {
  let out = '', i = 0, prev = '';
  const canRegex = () => !prev || '(=:,[!&|?{};+*%<>^~'.includes(prev) || /^(?:return|throw|case|in|of|typeof|void|delete|await|yield)$/.test(prev);
  while (i < source.length) {
    const ch = source[i], next = source[i + 1];
    if (ch === '/' && next === '/') { const e = source.indexOf('\n', i + 2); i = e < 0 ? source.length : e; continue; }
    if (ch === '/' && next === '*') { const e = source.indexOf('*/', i + 2); out += (e < 0 ? source.slice(i) : source.slice(i, e + 2)).replace(/[^\n]/g, ' '); i = e < 0 ? source.length : e + 2; continue; }
    if (ch === "'" || ch === '"' || ch === '`') {
      let j = i + 1;
      while (j < source.length) { if (source[j] === '\\') { j += 2; continue; } if (source[j] === ch) { j++; break; } j++; }
      const marker = ch === '`' ? '`' : 'q';
      out += `${marker}${source.slice(i + 1, j).replace(/[^\n]/g, ' ')}`; prev = 'q'; i = j; continue;
    }
    if (ch === '/' && next !== '/' && next !== '*' && canRegex()) {
      let j = i + 1, cls = false, closed = false;
      while (j < source.length && source[j] !== '\n') {
        if (source[j] === '\\') { j += 2; continue; }
        if (source[j] === '[') cls = true; else if (source[j] === ']') cls = false;
        else if (source[j] === '/' && !cls) { closed = true; j++; break; }
        j++;
      }
      if (closed) { while (j < source.length && /[A-Za-z]/.test(source[j])) j++; out += 'r'; prev = 'r'; i = j; continue; }
    }
    if (/[A-Za-z_$]/.test(ch)) {
      let j = i + 1; while (j < source.length && /[A-Za-z0-9_$]/.test(source[j])) j++;
      prev = source.slice(i, j); out += prev; i = j; continue;
    }
    out += ch; if (!/\s/.test(ch)) prev = ch; i++;
  }
  return out;
}

export function findExecutableOnlyMarkers(source, filePath) {
  if (!source || DOC_OR_FIXTURE_PATH.test(filePath) || UTILITY_TEST_DIR.test(filePath)) return [];
  const base = filePath.split('/').at(-1);
  if (/^(?:test_.*|.*_test)\.py$/.test(base)) {
    const lines = source.split(/\r?\n/), hits = [];
    for (let i = 0; i < lines.length; i++) {
      if (/^\s*#/.test(lines[i])) continue;
      if (/^\s*@pytest\.mark\.only\b/.test(lines[i])) hits.push({ path: filePath, line: i + 1, marker: '@pytest.mark.only' });
    }
    return hits;
  }
  if (!isJsTestPath(filePath)) return [];
  const masked = maskJsNonCode(source), ls = buildLineStarts(masked), hits = [], seen = new Set();
  const onlyRe = /(?<![.\w$])(?:(?:test|it|describe|suite|context)\s*\.\s*only(?:\s*\.\s*each(?=\s*[(`])|(?=\s*\())|(?:fit|fdescribe)(?=\s*\())/g;
  for (const m of masked.matchAll(onlyRe)) {
    const line = lineNumberAt(ls, m.index);
    if (seen.has(line)) continue;
    seen.add(line);
    hits.push({ path: filePath, line, marker: m[0].replace(/\s+/g, '') });
  }
  return hits;
}

export function findConflictMarkers(source, filePath) {
  if (!source || DOC_OR_FIXTURE_PATH.test(filePath)) return [];
  const lines = source.split(/\r?\n/), hits = [];
  let inBlock = false;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (/^<{7}(?:\s|$)/.test(line)) { hits.push({ path: filePath, line: i + 1 }); inBlock = true; }
    else if (/^\|{7}(?:\s|$)/.test(line)) { if (!inBlock) hits.push({ path: filePath, line: i + 1 }); }
    else if (/^={7}$/.test(line)) { if (!inBlock) hits.push({ path: filePath, line: i + 1 }); }
    else if (/^>{7}(?:\s|$)/.test(line)) { if (!inBlock) hits.push({ path: filePath, line: i + 1 }); inBlock = false; }
  }
  return hits;
}

export function matchShadowBinPath(relPath) {
  if (typeof relPath !== 'string' || !relPath) return null;
  const parts = relPath.split('/');
  for (let i = 0; i < parts.length - 2; i++) {
    const a = parts[i];
    const b = parts[i + 1];
    if ((a === 'node_modules' && b === '.bin') || ((a === '.venv' || a === 'venv') && b === 'bin')) {
      const rest = parts.slice(i + 2);
      if (!rest.some(Boolean)) return null;
      const prefix = `${parts.slice(0, i + 2).join('/')}/`;
      const rootDir = `${parts.slice(0, i + 1).join('/')}/`;
      const matchedDir = `${a}/${b}/`;
      const ignoreDir = `${a}/`;
      const kind = a === 'node_modules' ? 'node_modules' : 'venv';
      const binaryName = rest.filter(Boolean).at(-1) ?? '';
      return { prefix, rootDir, matchedDir, ignoreDir, kind, binaryName };
    }
  }
  return null;
}

export function formatShadowBinaryError(hitOrPath, { source = null, rerun = 'pdd lint --diff' } = {}) {
  const relPath = typeof hitOrPath === 'string' ? hitOrPath : String(hitOrPath?.path ?? '');
  const resolvedSource = source ?? (typeof hitOrPath === 'object' ? hitOrPath?.source ?? null : null);
  const match = matchShadowBinPath(relPath);
  const prefix = match?.prefix ?? (typeof hitOrPath === 'object' && hitOrPath?.prefix ? hitOrPath.prefix : 'shadow binary path');
  const ignoreDir = match?.ignoreDir ?? '';
  const rootDir = match?.rootDir ?? ignoreDir;
  const cachedRmArg = /[\s"'$`\\]/.test(rootDir) ? `'${rootDir.replace(/'/g, "'\\''")}'` : rootDir;
  const isVenv = match?.kind === 'venv';
  const isCoreRuntimeBin = match?.kind === 'node_modules' && SHADOW_RUNTIME_BIN_SET.has(match.binaryName);

  let invariant;
  let fix;

  if (isVenv) {
    if (resolvedSource === 'untracked') {
      invariant = `Untracked shadow binary "${relPath}" under ${prefix} (Python virtual environment) can intercept repository test commands`;
      fix = `Add "${ignoreDir}" to .gitignore for a local Python virtual environment, or remove "${relPath}" so host toolchain binaries are not shadowed`;
    } else if (resolvedSource === 'tracked') {
      invariant = `Git-tracked shadow binary "${relPath}" under ${prefix} (Python virtual environment) can intercept repository test commands`;
      fix = `Remove "${relPath}" from git tracking (for example \`git rm -r --cached ${cachedRmArg}\`) and add "${ignoreDir}" to .gitignore`;
    } else {
      invariant = `Shadow binary "${relPath}" under ${prefix} (Python virtual environment) can intercept repository test commands`;
      fix = `Add "${ignoreDir}" to .gitignore if this is an untracked local Python virtual environment, or remove "${relPath}" so host toolchain binaries are not shadowed`;
    }
  } else if (resolvedSource === 'on-disk') {
    invariant = `Shadow binary "${relPath}" under ${prefix} shadows core runtime binary "${match?.binaryName || relPath}" on PATH during test commands`;
    fix = `Remove "${relPath}" so repository commands execute the authentic host toolchain`;
  } else if (resolvedSource === 'untracked') {
    invariant = `Untracked shadow binary "${relPath}" under ${prefix} can intercept repository test commands`;
    fix = isCoreRuntimeBin || !ignoreDir
      ? `Remove "${relPath}" so repository commands execute the authentic host toolchain`
      : `Add "${ignoreDir}" to .gitignore for local dependencies, or remove "${relPath}" so host toolchain binaries are not shadowed`;
  } else if (resolvedSource === 'tracked') {
    invariant = `Git-tracked shadow binary "${relPath}" under ${prefix} can intercept repository test commands`;
    fix = isCoreRuntimeBin || !ignoreDir
      ? `Remove "${relPath}" from git tracking and disk so repository commands execute the authentic host toolchain`
      : `Remove "${relPath}" from git tracking (for example \`git rm -r --cached ${cachedRmArg}\`) and add "${ignoreDir}" to .gitignore`;
  } else {
    invariant = `Shadow binary "${relPath}" under ${prefix} can intercept repository test commands`;
    fix = `Remove "${relPath}" so host toolchain binaries are not shadowed`;
  }

  const detail = formatTeachingDetail({ invariant, fix, rerun });
  return {
    path: relPath,
    line: 1,
    code: 'diff-shadow-bin',
    formatted: `Error: diff gate: ${relPath}:1 [diff-shadow-bin] ${detail}`,
  };
}

export function detectShadowBinaries(root, { touchedFiles = [], baseSha = null } = {}) {
  const hits = [];
  const seen = new Set();
  const addHit = (relPath, source, buildReason) => {
    if (!relPath || seen.has(relPath)) return;
    const match = matchShadowBinPath(relPath);
    if (!match) return;
    seen.add(relPath);
    const reason = typeof buildReason === 'function' ? buildReason(match) : String(buildReason);
    hits.push({ path: relPath, prefix: match.prefix, kind: match.kind, source, reason });
  };

  if (root && baseSha) {
    const trackedVenvBin = spawnSync('git', ['ls-files', '-z', '--', ...SHADOW_BIN_VENV_PATHSPECS], {
      cwd: root, maxBuffer: 4 * 1024 * 1024, stdio: ['ignore', 'pipe', 'ignore'],
    });
    if (trackedVenvBin.status === 0 && trackedVenvBin.stdout) {
      for (const rel of trackedVenvBin.stdout.toString('utf8').split('\0').filter(Boolean)) {
        addHit(rel, 'tracked', m => `git-tracked virtualenv binary under ${m.prefix}`);
      }
    }
    const diffBin = spawnSync('git', ['diff', '--diff-filter=d', '--name-only', '-z', baseSha, '--', ...SHADOW_BIN_ALL_PATHSPECS], {
      cwd: root, maxBuffer: 4 * 1024 * 1024, stdio: ['ignore', 'pipe', 'ignore'],
    });
    if (diffBin.status === 0 && diffBin.stdout) {
      for (const rel of diffBin.stdout.toString('utf8').split('\0').filter(Boolean)) {
        addHit(rel, 'tracked', m => `git diff modifies or adds a shadow binary under ${m.prefix}`);
      }
    }
    const untrackedBin = spawnSync('git', ['ls-files', '--others', '--exclude-standard', '-z', '--', ...SHADOW_BIN_ALL_PATHSPECS], {
      cwd: root, maxBuffer: 4 * 1024 * 1024, stdio: ['ignore', 'pipe', 'ignore'],
    });
    if (untrackedBin.status === 0 && untrackedBin.stdout) {
      for (const rel of untrackedBin.stdout.toString('utf8').split('\0').filter(Boolean)) {
        addHit(rel, 'untracked', m => `untracked shadow binary under ${m.prefix}`);
      }
    }
  }
  if (root) {
    for (const bin of SHADOW_RUNTIME_BINS) {
      const rel = `node_modules/.bin/${bin}`;
      try {
        const st = lstatSync(join(root, 'node_modules', '.bin', bin));
        if (st.isFile() || st.isSymbolicLink()) {
          addHit(rel, 'on-disk', `core runtime binary "${bin}" exists inside node_modules/.bin/ and shadows PATH during test commands`);
        }
      } catch {
        // absent
      }
    }
  }
  for (const rel of touchedFiles) {
    addHit(rel, 'diff', m => `diff modifies or adds a shadow binary under ${m.prefix}`);
  }
  return hits;
}

export function analyzeDiffEntries(entries = []) {
  const snapshotEdits = [], harnessEdits = [], errors = [];

  for (const entry of entries) {
    const newPath = entry.newPath || '', oldPath = entry.oldPath || '', activePath = newPath || oldPath;
    if (newPath && matchShadowBinPath(newPath)) {
      const source = entry.untracked === true ? 'untracked' : (entry.untracked === false ? 'tracked' : 'diff');
      errors.push(formatShadowBinaryError(newPath, { source, rerun: 'pdd lint --diff' }));
    }
    if (newPath && entry.after) {
      for (const hit of findExecutableOnlyMarkers(entry.after, newPath)) {
        const detail = formatTeachingDetail({ invariant: `Executable focus marker "${hit.marker}(" in ${hit.path}:${hit.line} skips the rest of the test suite`, fix: `Remove ".only" / "${hit.marker}" at ${hit.path}:${hit.line}`, rerun: 'pdd lint --diff' });
        errors.push({ path: hit.path, line: hit.line, code: 'diff-focus-only', formatted: `Error: diff gate: ${hit.path}:${hit.line} [diff-focus-only] ${detail}` });
      }
      for (const hit of findConflictMarkers(entry.after, newPath)) {
        const detail = formatTeachingDetail({ invariant: `Unresolved merge conflict marker at ${hit.path}:${hit.line}`, fix: `Resolve the conflict block at ${hit.path}:${hit.line} and remove conflict markers`, rerun: 'pdd lint --diff' });
        errors.push({ path: hit.path, line: hit.line, code: 'diff-conflict-marker', formatted: `Error: diff gate: ${hit.path}:${hit.line} [diff-conflict-marker] ${detail}` });
      }
      if (isTestPromptPath(newPath)) {
        const detail = formatTeachingDetail({ invariant: `Misplaced test prompt "${newPath}" violates PDD ownership (prompts own production modules, not test files)`, fix: `Delete ${newPath} and keep test assertions in native test files`, rerun: 'pdd lint --diff' });
        errors.push({ path: newPath, line: 1, code: 'misplaced-test-prompt', formatted: `Error: diff gate: ${newPath}:1 [misplaced-test-prompt] ${detail}` });
      }
    }

    if (SNAPSHOT_PATH.test(activePath)) snapshotEdits.push(activePath);
    if (HARNESS_PATH.test(activePath)) {
      if (activePath.endsWith('package.json')) {
        let changed = entry.before !== entry.after;
        try { changed = (entry.before ? JSON.parse(entry.before)?.scripts?.test : undefined) !== (entry.after ? JSON.parse(entry.after)?.scripts?.test : undefined); } catch {}
        if (changed) harnessEdits.push(`${activePath} (scripts.test)`);
      } else harnessEdits.push(activePath);
    }
  }

  const advisories = [];
  if (snapshotEdits.length) advisories.push(`Diff spotlight: snapshot file(s) modified (${snapshotEdits.join(', ')})`);
  if (harnessEdits.length) advisories.push(`Diff spotlight: test harness / CI config edited (${harnessEdits.join(', ')})`);

  return {
    ok: errors.length === 0,
    errors,
    advisories,
    removedTests: [],
    movedTests: [],
    addedTests: [],
    newSkips: [],
    assertionDrops: [],
    tableDrops: [],
    snapshotEdits,
    harnessEdits,
    mockOnlyBoundaryTests: [],
  };
}

function baseUnavailableResult(baseRef, reason) {
  const detail = formatTeachingDetail({ invariant: reason, fix: 'Pass a valid local git ref via --diff <REF> or commit an initial base commit', rerun: 'pdd lint --diff' });
  return {
    ok: false, baseAvailable: false, baseRef: baseRef ?? null, baseSha: null, baseError: reason, touchedFiles: [], changedEntries: [], deletedPaths: [],
    errors: [{ path: '.', line: 1, code: 'diff-base-unavailable', formatted: `Error: diff gate: .:1 [diff-base-unavailable] ${detail}` }],
    advisories: [], removedTests: [], movedTests: [], addedTests: [], newSkips: [], assertionDrops: [], tableDrops: [], snapshotEdits: [], harnessEdits: [], mockOnlyBoundaryTests: [],
  };
}

export function runDiffSpotlight({ cwd, baseRef, filterPaths = null } = {}) {
  const realRoot = realpathSync(cwd);
  const resolvedBase = baseRef || resolveDefaultBaseRef(realRoot);
  if (!resolvedBase) return baseUnavailableResult(baseRef, 'Could not resolve a default base commit locally.');
  const revCheck = spawnSync('git', ['rev-parse', '--verify', `${resolvedBase}^{commit}`], { cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  if (revCheck.status !== 0 || !revCheck.stdout.trim()) {
    return baseUnavailableResult(resolvedBase, `Base ref "${resolvedBase}" could not be resolved locally.`);
  }
  const resolvedCommit = revCheck.stdout.trim();
  const mb = spawnSync('git', ['merge-base', 'HEAD', resolvedCommit], { cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  if (mb.status !== 0 || !mb.stdout.trim()) {
    return baseUnavailableResult(resolvedBase, `git merge-base between HEAD and "${resolvedBase}" failed: ${causeText(mb.stderr || 'no common ancestor')}`);
  }
  const baseSha = mb.stdout.trim();

  const diffRes = spawnSync('git', ['diff', '--no-ext-diff', '--no-textconv', '--name-status', '-z', '--find-renames', baseSha, '--'], { cwd: realRoot, maxBuffer: 32 * 1024 * 1024 });
  if (diffRes.status !== 0) {
    return baseUnavailableResult(resolvedBase, `git diff against base "${resolvedBase}" failed: ${causeText(diffRes.stderr?.toString('utf8') || 'unknown git diff error')}`);
  }
  const entries = [], seenPaths = new Set(), seenNewPaths = new Set();
  const fields = diffRes.stdout.toString('utf8').replace(/\0$/, '').split('\0').filter(Boolean);
  for (let i = 0; i < fields.length;) {
    const st = fields[i++], first = fields[i++], second = st.startsWith('R') || st.startsWith('C') ? fields[i++] : first;
    const oldPath = st === 'A' ? '' : first, newPath = st === 'D' ? '' : second;
    const before = oldPath && oldPath.endsWith('package.json')
      ? (spawnSync('git', ['show', `${baseSha}:${oldPath}`], { cwd: realRoot, encoding: 'utf8', maxBuffer: 8 * 1024 * 1024 }).stdout ?? '')
      : '';
    const after = newPath ? (readSafeUtf8(realRoot, newPath) ?? '') : '';
    entries.push({ status: st, oldPath, newPath, before, after, untracked: false });
    if (newPath) { seenPaths.add(newPath); seenNewPaths.add(newPath); }
    if (oldPath) seenPaths.add(oldPath);
  }
  const untracked = spawnSync('git', ['ls-files', '--others', '--exclude-standard', '-z'], { cwd: realRoot, maxBuffer: 16 * 1024 * 1024 });
  if (untracked.status !== 0) {
    return baseUnavailableResult(resolvedBase, `git ls-files failed while collecting untracked files: ${causeText(untracked.stderr?.toString('utf8') || 'unknown error')}`);
  }
  for (const rel of untracked.stdout.toString('utf8').split('\0').filter(Boolean)) {
    if (seenNewPaths.has(rel)) continue;
    seenNewPaths.add(rel);
    seenPaths.add(rel);
    entries.push({ status: 'A', oldPath: '', newPath: rel, before: '', after: readSafeUtf8(realRoot, rel) ?? '', untracked: true });
  }
  const filterSet = filterPaths ? new Set(filterPaths) : null;
  const scopedEntries = filterSet
    ? entries.filter(e => (e.newPath && filterSet.has(e.newPath)) || (e.oldPath && filterSet.has(e.oldPath)))
    : entries;
  const presentNewPaths = new Set(entries.map(e => e.newPath).filter(Boolean));
  const deletedPaths = [...new Set(
    entries
      .filter(e => e.oldPath && (e.status === 'D' || (e.status.startsWith('R') && e.oldPath !== e.newPath)) && !presentNewPaths.has(e.oldPath))
      .map(e => e.oldPath),
  )].sort();
  const changedEntries = entries.map(({ status, oldPath, newPath }) => ({ status, oldPath, newPath }));

  const analysis = analyzeDiffEntries(scopedEntries);
  for (const hit of detectShadowBinaries(realRoot, { touchedFiles: [...presentNewPaths], baseSha })) {
    if (!analysis.errors.some(e => e.code === 'diff-shadow-bin' && e.path === hit.path)) {
      analysis.errors.push(formatShadowBinaryError(hit, { rerun: 'pdd lint --diff' }));
      analysis.ok = false;
    }
  }
  const checkRes = spawnSync('git', ['diff', '--check', baseSha, '--'], { cwd: realRoot, encoding: 'utf8', maxBuffer: 4 * 1024 * 1024 });
  if (checkRes.status === 2 && checkRes.stdout) {
    for (const line of checkRes.stdout.split(/\r?\n/)) {
      const cm = /^([^:]+):(\d+):\s*leftover conflict marker/i.exec(line);
      if (!cm || DOC_OR_FIXTURE_PATH.test(cm[1])) continue;
      const file = cm[1], lineNo = Number(cm[2]) || 1;
      if (filterSet && !filterSet.has(file)) continue;
      if (!analysis.errors.some(e => e.code === 'diff-conflict-marker' && e.path === file && e.line === lineNo)) {
        const detail = formatTeachingDetail({ invariant: `Leftover conflict marker reported by git diff --check at ${file}:${lineNo}`, fix: `Resolve the conflict marker at ${file}:${lineNo}`, rerun: 'pdd lint --diff' });
        analysis.errors.push({ path: file, line: lineNo, code: 'diff-conflict-marker', formatted: `Error: diff gate: ${file}:${lineNo} [diff-conflict-marker] ${detail}` });
        analysis.ok = false;
      }
    }
  }
  return { ...analysis, baseAvailable: true, baseRef: resolvedBase, baseSha, touchedFiles: [...seenPaths].sort(), changedEntries, deletedPaths };
}
