// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

// Everyday `pdd lint --diff [BASE]` checks: graceful BASE..WORKTREE diff, focused-test `.only` markers, and complete conflict-marker blocks.
import { spawnSync } from 'node:child_process';
import { realpathSync } from 'node:fs';
import { isJsTestPath } from '../../shared/test-paths.mjs';
import { causeText } from '../../shared/safe-read.mjs';
import { buildLineStarts, formatTeachingDetail, lineNumberAt, readSafeUtf8, resolveDefaultBaseRef } from './diagnostics.mjs';

export { resolveDefaultBaseRef };

export const GIT_EMPTY_TREE_SHA = '4b825dc642cb6eb9a060e54bf8d69288fbee4904';

const UTILITY_TEST_DIR = /(?:^|\/)(?:helpers?|fixtures?|mocks?|__mocks__|__fixtures__|testdata)\//i;
const ONLY_DOC_OR_FIXTURE_PATH = /(?:^|\/)(?:docs?|fixtures?|__fixtures__|testdata)\/|\.md$/i;
const CONFLICT_FIXTURE_PATH = /(?:^|\/)(?:fixtures?|__fixtures__|testdata)\//i;
const MARKDOWN_EXT_RE = /\.(?:md|mdx|markdown)$/i;
const RUBY_SPEC_PATH_RE = /(?:^|\/)(?:spec\/.*\.rb|[^/]+_spec\.rb)$/i;
const IMPLICIT_BASE_CANDIDATES = ['origin/HEAD', 'origin/main', 'origin/master', 'main', 'master', '@{upstream}', 'HEAD'];

function hasControlChars(str) {
  for (let i = 0; i < str.length; i += 1) {
    const code = str.charCodeAt(i);
    if (code < 0x20 || code === 0x7f) return true;
  }
  return false;
}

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
  if (!source || ONLY_DOC_OR_FIXTURE_PATH.test(filePath) || UTILITY_TEST_DIR.test(filePath)) return [];
  const base = filePath.split('/').at(-1);

  // Python pytest-only plugin marker
  if (/^(?:test_.*|.*_test)\.py$/.test(base)) {
    const lines = source.split(/\r?\n/), hits = [];
    for (let i = 0; i < lines.length; i++) {
      if (/^\s*#/.test(lines[i])) continue;
      if (/^\s*@pytest\.mark\.only\b/.test(lines[i])) hits.push({ path: filePath, line: i + 1, marker: '@pytest.mark.only' });
    }
    return hits;
  }

  // Ruby RSpec focus markers (`focus: true`, `:focus => true`, statement-start string-arg `fit`/`fdescribe`/`fcontext`)
  if (RUBY_SPEC_PATH_RE.test(filePath)) {
    const lines = source.split(/\r?\n/), hits = [];
    for (let i = 0; i < lines.length; i++) {
      const line = lines[i];
      if (/^\s*#/.test(line)) continue;
      const codeOnly = line.replace(/#.*$/, '');
      const focusCall = /^\s*(fit|fdescribe|fcontext)(?:\s*\(\s*|\s+)['"]/.exec(codeOnly);
      if (focusCall) {
        hits.push({ path: filePath, line: i + 1, marker: focusCall[1] });
        continue;
      }
      if (/^\s*(?:it|describe|context|example|specify|RSpec\.describe)\b.*(?:\bfocus\s*:\s*true\b|:focus\s*=>\s*true\b)/.test(codeOnly)) {
        hits.push({ path: filePath, line: i + 1, marker: 'focus: true' });
      }
    }
    return hits;
  }

  // JS/TS test focus markers
  if (!isJsTestPath(filePath)) return [];
  const masked = maskJsNonCode(source), ls = buildLineStarts(masked), hits = [], seen = new Set();
  const dotOnlyRe = /(?<![.\w$])(?:test|it|describe|suite|context)\s*\.\s*only(?:\s*\.\s*each(?=\s*[(`])|(?=\s*\())/g;
  for (const m of masked.matchAll(dotOnlyRe)) {
    const line = lineNumberAt(ls, m.index);
    if (seen.has(line)) continue;
    seen.add(line);
    hits.push({ path: filePath, line, marker: m[0].replace(/\s+/g, '') });
  }
  // Restrict `fit(` / `fdescribe(` strictly to statement start with a string or template literal first argument
  // so normal calls like `const m = fit(x, y)` or `fit(data)` never false-fail.
  const fitRe = /(?:^|[;{}])[ \t]*(fit|fdescribe)[ \t]*\([ \t]*[q`]/gm;
  for (const m of masked.matchAll(fitRe)) {
    const callIdx = m.index + m[0].indexOf(m[1]);
    const line = lineNumberAt(ls, callIdx);
    if (seen.has(line)) continue;
    seen.add(line);
    hits.push({ path: filePath, line, marker: m[1] });
  }
  hits.sort((a, b) => a.line - b.line);
  return hits;
}

/**
 * Match ONLY complete Git merge conflict blocks (`<<<<<<<` ... `=======` ... `>>>>>>>`).
 * Skips fixture directories and Markdown fenced code blocks, while checking `.prompt.md` and `user_stories/*.md`
 * and never false-failing on `.rst` `=======` underlines.
 */
export function findConflictMarkers(source, filePath = '') {
  if (!source || CONFLICT_FIXTURE_PATH.test(filePath)) return [];
  const isMarkdown = MARKDOWN_EXT_RE.test(filePath);
  const lines = String(source).split(/\r?\n/);
  const hits = [];
  let fence = null;
  let state = 0; // 0 = outside, 1 = saw <<<<<<<, 2 = saw =======
  let startLine = 0;

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (isMarkdown) {
      const fm = /^ {0,3}(`{3,}|~{3,})(.*)$/.exec(line);
      if (fence) {
        if (fm && fm[1][0] === fence.char && fm[1].length >= fence.len && /^ {0,3}(?:`+|~+)[ \t]*$/.test(line)) {
          fence = null;
        }
        continue;
      }
      if (fm && !(fm[1][0] === '`' && fm[2].includes('`'))) {
        fence = { char: fm[1][0], len: fm[1].length };
        state = 0;
        continue;
      }
    }
    if (/^<{7}(?:\s|$)/.test(line)) {
      state = 1;
      startLine = i + 1;
    } else if (state === 1 && /^={7}$/.test(line)) {
      state = 2;
    } else if (state === 2 && /^>{7}(?:\s|$)/.test(line)) {
      hits.push({ path: filePath, line: startLine });
      state = 0;
    }
  }
  return hits;
}

export function analyzeDiffEntries(entries = []) {
  const errors = [];
  for (const entry of entries) {
    const newPath = entry.newPath || '';
    if (newPath && entry.after) {
      for (const hit of findExecutableOnlyMarkers(entry.after, newPath)) {
        const detail = formatTeachingDetail({
          invariant: `Executable focus marker "${hit.marker}" in ${hit.path}:${hit.line} skips the rest of the test suite`,
          fix: `Remove ".only" / "${hit.marker}" at ${hit.path}:${hit.line}`,
          rerun: 'pdd lint --diff',
        });
        errors.push({
          path: hit.path,
          line: hit.line,
          code: 'diff-focus-only',
          formatted: `Error: diff gate: ${hit.path}:${hit.line} [diff-focus-only] ${detail}`,
        });
      }
      for (const hit of findConflictMarkers(entry.after, newPath)) {
        const detail = formatTeachingDetail({
          invariant: `Unresolved merge conflict marker block at ${hit.path}:${hit.line}`,
          fix: `Resolve the conflict block at ${hit.path}:${hit.line} and remove conflict markers`,
          rerun: 'pdd lint --diff',
        });
        errors.push({
          path: hit.path,
          line: hit.line,
          code: 'diff-conflict-marker',
          formatted: `Error: diff gate: ${hit.path}:${hit.line} [diff-conflict-marker] ${detail}`,
        });
      }
    }
  }
  return {
    ok: errors.length === 0,
    errors,
    advisories: [],
  };
}

function baseUnavailableResult(baseRef, reason, { invalidExplicitBase = false, notGit = false } = {}) {
  const detail = formatTeachingDetail({
    invariant: reason,
    fix: 'Pass a valid local git ref via --diff <REF> or commit an initial base commit',
    rerun: 'pdd lint --diff',
  });
  return {
    ok: false,
    baseAvailable: false,
    invalidExplicitBase,
    notGit,
    baseRef: baseRef ?? null,
    baseSha: null,
    baseError: reason,
    note: null,
    touchedFiles: [],
    changedEntries: [],
    deletedPaths: [],
    errors: [{ path: '.', line: 1, code: 'diff-base-unavailable', formatted: `Error: diff gate: .:1 [diff-base-unavailable] ${detail}` }],
    advisories: [],
  };
}

function gitRevParseCommit(realRoot, ref) {
  const res = spawnSync('git', ['rev-parse', '--verify', '--end-of-options', `${ref}^{commit}`], {
    cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], timeout: 10_000,
  });
  return res.status === 0 && res.stdout.trim() ? res.stdout.trim() : null;
}

export function resolveDiffBase(realRoot, explicitBaseRef = undefined, { strictBase = false } = {}) {
  const gitDir = spawnSync('git', ['rev-parse', '--git-dir'], {
    cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], timeout: 10_000,
  });
  if (gitDir.status !== 0) {
    return { ok: false, notGit: true, invalidExplicitBase: false, baseRef: explicitBaseRef ?? null, baseSha: null, reason: 'pdd lint --diff requires a Git repository.' };
  }

  const explicit = typeof explicitBaseRef === 'string' && explicitBaseRef.trim().length > 0 ? explicitBaseRef.trim() : null;
  if (explicit && (explicit.startsWith('-') || hasControlChars(explicit))) {
    return {
      ok: false,
      notGit: false,
      invalidExplicitBase: true,
      baseRef: explicit,
      baseSha: null,
      reason: `Invalid base ref "${explicit}": base ref cannot start with "-" or contain control characters.`,
    };
  }

  const headSha = gitRevParseCommit(realRoot, 'HEAD');
  if (!headSha) {
    if (explicit) {
      return {
        ok: false,
        notGit: false,
        invalidExplicitBase: true,
        baseRef: explicit,
        baseSha: null,
        reason: `Repository has no commits yet; cannot resolve base ref "${explicit}".`,
      };
    }
    if (strictBase) {
      return { ok: false, notGit: false, invalidExplicitBase: false, baseRef: null, baseSha: null, reason: 'Repository has no commits yet.' };
    }
    return {
      ok: true,
      baseRef: 'empty-tree',
      baseSha: GIT_EMPTY_TREE_SHA,
      note: 'Note: repository has no commits yet; linting all working-tree files.',
    };
  }

  if (explicit) {
    const commit = gitRevParseCommit(realRoot, explicit);
    if (!commit) {
      return {
        ok: false,
        notGit: false,
        invalidExplicitBase: true,
        baseRef: explicit,
        baseSha: null,
        reason: `"${explicit}" is not a valid branch, tag, or commit in this repository.`,
      };
    }
    const mb = spawnSync('git', ['merge-base', headSha, commit], {
      cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], timeout: 10_000,
    });
    if (mb.status === 0 && mb.stdout.trim()) {
      return { ok: true, baseRef: explicit, baseSha: mb.stdout.trim(), note: null };
    }
    if (strictBase) {
      return {
        ok: false,
        notGit: false,
        invalidExplicitBase: false,
        baseRef: explicit,
        baseSha: null,
        reason: `git merge-base between HEAD and "${explicit}" failed: ${causeText(mb.stderr || 'no common ancestor')}`,
      };
    }
    return {
      ok: true,
      baseRef: explicit,
      baseSha: commit,
      note: `Note: shallow clone or no common ancestor with "${explicit}"; diffing directly against ${explicit}.`,
    };
  }

  if (strictBase) {
    const ref = resolveDefaultBaseRef(realRoot);
    if (!ref) return { ok: false, notGit: false, invalidExplicitBase: false, baseRef: null, baseSha: null, reason: 'Could not resolve a default base commit locally.' };
    const commit = gitRevParseCommit(realRoot, ref);
    if (!commit) return { ok: false, notGit: false, invalidExplicitBase: false, baseRef: ref, baseSha: null, reason: `Base ref "${ref}" could not be resolved locally.` };
    const mb = spawnSync('git', ['merge-base', headSha, commit], { cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], timeout: 10_000 });
    if (mb.status !== 0 || !mb.stdout.trim()) {
      return { ok: false, notGit: false, invalidExplicitBase: false, baseRef: ref, baseSha: null, reason: `git merge-base between HEAD and "${ref}" failed: ${causeText(mb.stderr || 'no common ancestor')}` };
    }
    return { ok: true, baseRef: ref, baseSha: mb.stdout.trim(), note: null };
  }

  for (const candidate of IMPLICIT_BASE_CANDIDATES) {
    const commit = gitRevParseCommit(realRoot, candidate);
    if (!commit) continue;
    if (candidate === 'HEAD') {
      const status = spawnSync('git', ['status', '--porcelain'], { cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'], timeout: 10_000 });
      const isClean = status.status === 0 && !status.stdout.trim();
      const countRes = spawnSync('git', ['rev-list', '--count', 'HEAD'], { cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'], timeout: 10_000 });
      const commitCount = countRes.status === 0 ? Number(countRes.stdout.trim()) : 0;
      if (isClean && commitCount === 1) {
        return {
          ok: true,
          baseRef: 'HEAD',
          baseSha: GIT_EMPTY_TREE_SHA,
          note: 'Note: no default base branch found; linting initial commit files.',
        };
      }
      return {
        ok: true,
        baseRef: 'HEAD',
        baseSha: headSha,
        note: 'Note: no default base branch found; diffing working tree against HEAD.',
      };
    }
    const mb = spawnSync('git', ['merge-base', headSha, commit], {
      cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], timeout: 10_000,
    });
    if (mb.status === 0 && mb.stdout.trim()) {
      return { ok: true, baseRef: candidate, baseSha: mb.stdout.trim(), note: null };
    }
    return {
      ok: true,
      baseRef: candidate,
      baseSha: commit,
      note: `Note: shallow clone or no common ancestor with "${candidate}"; diffing directly against ${candidate}.`,
    };
  }

  return {
    ok: true,
    baseRef: 'empty-tree',
    baseSha: GIT_EMPTY_TREE_SHA,
    note: 'Note: no default base branch found; linting all working-tree files.',
  };
}

export function runDiffSpotlight({ cwd, baseRef, filterPaths = null, strictBase = false } = {}) {
  const realRoot = realpathSync(cwd);
  const baseInfo = resolveDiffBase(realRoot, baseRef, { strictBase });
  if (!baseInfo.ok) {
    return baseUnavailableResult(baseInfo.baseRef, baseInfo.reason, {
      invalidExplicitBase: baseInfo.invalidExplicitBase,
      notGit: baseInfo.notGit,
    });
  }
  const { baseRef: resolvedBase, baseSha, note } = baseInfo;

  const diffRes = spawnSync('git', ['diff', '--no-ext-diff', '--no-textconv', '--name-status', '-z', '--find-renames', baseSha, '--'], {
    cwd: realRoot, maxBuffer: 32 * 1024 * 1024,
  });
  if (diffRes.status !== 0) {
    return baseUnavailableResult(resolvedBase, `git diff against base "${resolvedBase}" failed: ${causeText(diffRes.stderr?.toString('utf8') || 'unknown git diff error')}`);
  }
  const entries = [], seenPaths = new Set(), seenNewPaths = new Set();
  const fields = diffRes.stdout.toString('utf8').replace(/\0$/, '').split('\0').filter(Boolean);
  for (let i = 0; i < fields.length;) {
    const st = fields[i++], first = fields[i++], second = st.startsWith('R') || st.startsWith('C') ? fields[i++] : first;
    const oldPath = st === 'A' ? '' : first, newPath = st === 'D' ? '' : second;
    const after = newPath ? (readSafeUtf8(realRoot, newPath) ?? '') : '';
    entries.push({ status: st, oldPath, newPath, after, untracked: false });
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
    entries.push({ status: 'A', oldPath: '', newPath: rel, after: readSafeUtf8(realRoot, rel) ?? '', untracked: true });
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

  return {
    ...analysis,
    baseAvailable: true,
    invalidExplicitBase: false,
    notGit: false,
    baseRef: resolvedBase,
    baseSha,
    note,
    touchedFiles: [...seenPaths].sort(),
    changedEntries,
    deletedPaths,
  };
}
