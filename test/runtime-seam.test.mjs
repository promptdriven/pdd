import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readFileSync, readdirSync } from 'node:fs';
import { join, posix } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('..', import.meta.url));

const hasControlledDiagnostic = error =>
  error?.constructor === Error &&
  typeof error.message === 'string' &&
  error.message.trim().length > 0;

function walk(dir, prefix = dir) {
  const entries = readdirSync(join(root, dir), { withFileTypes: true });
  const out = [];
  for (const entry of entries) {
    const rel = posix.join(prefix, entry.name);
    if (entry.isDirectory()) out.push(...walk(rel, rel));
    else if (entry.isFile()) out.push(rel);
  }
  return out.sort();
}

// Decode JavaScript string and template escape sequences before resolving module/file paths.
function decodeJsEscapes(raw) {
  let out = '';
  for (let i = 0; i < raw.length; i++) {
    if (raw[i] !== '\\') {
      out += raw[i];
      continue;
    }
    i++;
    if (i >= raw.length) break;
    const c = raw[i];
    if (c === '\r') {
      if (raw[i + 1] === '\n') i++;
      continue;
    }
    if (c === '\n' || c === '\u2028' || c === '\u2029') continue;
    if (c === 'x' && /^[0-9a-fA-F]{2}$/.test(raw.slice(i + 1, i + 3))) {
      out += String.fromCharCode(Number.parseInt(raw.slice(i + 1, i + 3), 16));
      i += 2;
      continue;
    }
    if (c === 'u' && raw[i + 1] === '{') {
      const close = raw.indexOf('}', i + 2);
      const hex = close > i + 2 ? raw.slice(i + 2, close) : '';
      if (/^[0-9a-fA-F]{1,6}$/.test(hex)) {
        const cp = Number.parseInt(hex, 16);
        if (cp <= 0x10ffff) {
          out += String.fromCodePoint(cp);
          i = close;
          continue;
        }
      }
    }
    if (c === 'u' && /^[0-9a-fA-F]{4}$/.test(raw.slice(i + 1, i + 5))) {
      out += String.fromCharCode(Number.parseInt(raw.slice(i + 1, i + 5), 16));
      i += 4;
      continue;
    }
    if (/[0-7]/.test(c)) {
      const oct = raw.slice(i, i + 3).match(/^[0-7]{1,3}/)[0];
      out += String.fromCharCode(Number.parseInt(oct, 8));
      i += oct.length - 1;
      continue;
    }
    const single = { n: '\n', r: '\r', t: '\t', b: '\b', f: '\f', v: '\v' };
    out += single[c] ?? c;
  }
  return out;
}

// Extract embedded JS module specifiers (import/export ... from, import(), require(), new URL()) inside string/template text.
function embeddedModuleSpecifiers(text) {
  const specs = [];
  const patterns = [
    /\bimport\s+(?:[^;]*?\bfrom\s*)?(['"`])((?:\\[\s\S]|(?!\1)[\s\S])*)\1/g,
    /\bexport\s+[^;]*?\bfrom\s*(['"`])((?:\\[\s\S]|(?!\1)[\s\S])*)\1/g,
    /\b(?:import|require|req)\s*\(\s*(['"`])((?:\\[\s\S]|(?!\1)[\s\S])*)\1/g,
    /\bnew\s+URL\s*\(\s*(['"`])((?:\\[\s\S]|(?!\1)[\s\S])*)\1/g,
  ];
  for (const pattern of patterns) {
    let match;
    while ((match = pattern.exec(text)) !== null) {
      specs.push(decodeJsEscapes(match[2]));
    }
  }
  return specs;
}

// Extract string and template-chunk literals while skipping JS comments and regex literals.
function stringLiterals(source) {
  const out = [];
  const stack = [];
  let i = 0;
  let prev = '';
  const history = [];
  const pushToken = token => {
    prev = token;
    history.push(token);
    if (history.length > 4) history.shift();
  };
  const isSpecifierContext = () => (
    prev === 'import'
    || prev === 'from'
    || (prev === '(' && ['import', 'require', 'req'].includes(history.at(-2)))
    || (prev === '(' && history.at(-2) === 'URL' && history.at(-3) === 'new')
  );
  const regexAllowed = () => !prev || ['(', ',', '=', ':', '[', '!', '&', '|', '?', '{', '}', ';', '+', '-', '*', '%', '<', '>', '^', '~', 'return', 'throw', 'case', 'in', 'of', 'typeof', 'void', 'delete', 'await', 'yield'].includes(prev);

  const lineAt = index => source.slice(0, index).split('\n').length;

  while (i < source.length) {
    const c = source[i];
    const next = source[i + 1];
    if (c === '/' && next === '/') {
      const end = source.indexOf('\n', i + 2);
      i = end < 0 ? source.length : end + 1;
      continue;
    }
    if (c === '/' && next === '*') {
      const end = source.indexOf('*/', i + 2);
      i = end < 0 ? source.length : end + 2;
      continue;
    }
    if (c === "'" || c === '"') {
      const start = i;
      const isModuleSpecifier = isSpecifierContext();
      let j = i + 1;
      while (j < source.length && source[j] !== c) {
        if (source[j] === '\\') j += 2;
        else j++;
      }
      const rawBody = source.slice(i + 1, j);
      out.push({ value: decodeJsEscapes(rawBody), raw: source.slice(start, j + 1), start, end: j + 1, standalone: true, line: lineAt(start), isModuleSpecifier });
      pushToken('string');
      i = j + 1;
      continue;
    }
    if (c === '`') {
      const start = i;
      const isModuleSpecifier = isSpecifierContext();
      let j = i + 1;
      const chunkStart = i + 1;
      let interpolated = false;
      while (j < source.length && source[j] !== '`') {
        if (source[j] === '\\') { j += 2; continue; }
        if (source[j] === '$' && source[j + 1] === '{') {
          out.push({ value: decodeJsEscapes(source.slice(chunkStart, j)), raw: source.slice(start, j + 2), start, end: j + 2, standalone: false, line: lineAt(start), isModuleSpecifier });
          stack.push({ depth: 1, tickStart: start });
          pushToken('${');
          j += 2;
          interpolated = true;
          break;
        }
        j++;
      }
      if (!interpolated) {
        out.push({ value: decodeJsEscapes(source.slice(chunkStart, j)), raw: source.slice(start, j + 1), start, end: j + 1, standalone: true, line: lineAt(start), isModuleSpecifier });
        pushToken('string');
        i = j + 1;
      } else {
        i = j;
      }
      continue;
    }
    if (c === '{' && stack.length) { stack.at(-1).depth++; pushToken(c); i++; continue; }
    if (c === '}' && stack.length && --stack.at(-1).depth === 0) {
      stack.pop();
      const resume = i;
      let j = i + 1;
      const chunkStart = i + 1;
      prev = '';
      let interpolated = false;
      while (j < source.length && source[j] !== '`') {
        if (source[j] === '\\') { j += 2; continue; }
        if (source[j] === '$' && source[j + 1] === '{') {
          out.push({ value: decodeJsEscapes(source.slice(chunkStart, j)), raw: source.slice(resume, j + 2), start: resume, end: j + 2, standalone: false, line: lineAt(resume), isModuleSpecifier: false });
          stack.push({ depth: 1, tickStart: resume });
          pushToken('${');
          j += 2;
          interpolated = true;
          break;
        }
        j++;
      }
      if (!interpolated) {
        out.push({ value: decodeJsEscapes(source.slice(chunkStart, j)), raw: source.slice(resume, j + 1), start: resume, end: j + 1, standalone: false, line: lineAt(resume), isModuleSpecifier: false });
        pushToken('string');
        i = j + 1;
      } else {
        i = j;
      }
      continue;
    }
    if (c === '/' && next !== '/' && next !== '*' && regexAllowed()) {
      let j = i + 1;
      let inClass = false;
      while (j < source.length && (inClass || source[j] !== '/')) {
        if (source[j] === '\\') j += 2;
        else {
          if (source[j] === '[') inClass = true;
          else if (source[j] === ']') inClass = false;
          j++;
        }
      }
      while (/[a-z]/i.test(source[j + 1] ?? '')) j++;
      pushToken('regex');
      i = j + 1;
      continue;
    }
    if (/\s/.test(c)) { i++; continue; }
    if (/[A-Za-z0-9_$]/.test(c)) {
      let j = i;
      while (/[A-Za-z0-9_$]/.test(source[j] ?? '')) j++;
      pushToken(source.slice(i, j));
      i = j;
      continue;
    }
    pushToken(c);
    i++;
  }
  return out;
}

const REGEX_PRECEDING_KEYWORDS = new Set([
  'return', 'throw', 'case', 'in', 'of', 'typeof', 'void', 'delete', 'await', 'yield', 'new', 'else', 'do',
]);

function canStartRegexBefore(text, slashIndex) {
  let j = slashIndex - 1;
  while (j >= 0 && /\s/.test(text[j])) j--;
  if (j < 0) return true;
  const prev = text[j];
  if ((prev === '+' && text[j - 1] === '+') || (prev === '-' && text[j - 1] === '-')) return false;
  if ('=([,;:!&|?~+-*%^<>{}'.includes(prev)) return true;
  if (/[A-Za-z0-9_$]/.test(prev)) {
    let k = j;
    while (k >= 0 && /[A-Za-z0-9_$]/.test(text[k])) k--;
    return REGEX_PRECEDING_KEYWORDS.has(text.slice(k + 1, j + 1));
  }
  return false;
}

function stripCommentsPreservingLines(text) {
  let out = '';
  let i = 0;
  const tplBraceDepths = [];
  const copyTemplateText = () => {
    while (i < text.length) {
      const ch = text[i];
      if (ch === '\\') {
        out += text.slice(i, i + 2);
        i += 2;
        continue;
      }
      if (ch === '`') {
        out += ch;
        i++;
        return;
      }
      if (ch === '$' && text[i + 1] === '{') {
        out += '${';
        i += 2;
        tplBraceDepths.push(0);
        return;
      }
      out += ch;
      i++;
    }
  };
  while (i < text.length) {
    const c = text[i];
    const next = text[i + 1];
    if (c === '/' && next === '/') {
      const end = text.indexOf('\n', i + 2);
      if (end < 0) break;
      out += '\n';
      i = end + 1;
      continue;
    }
    if (c === '/' && next === '*') {
      const end = text.indexOf('*/', i + 2);
      const body = end < 0 ? text.slice(i + 2) : text.slice(i + 2, end);
      out += body.replace(/[^\n]/g, ' ');
      i = end < 0 ? text.length : end + 2;
      continue;
    }
    if (c === '/' && canStartRegexBefore(out, out.length)) {
      out += c;
      i++;
      let inClass = false;
      while (i < text.length && text[i] !== '\n') {
        if (text[i] === '\\') {
          out += text.slice(i, i + 2);
          i += 2;
          continue;
        }
        if (text[i] === '[') { inClass = true; out += text[i]; i++; continue; }
        if (text[i] === ']') { inClass = false; out += text[i]; i++; continue; }
        if (text[i] === '/' && !inClass) { out += text[i]; i++; break; }
        out += text[i];
        i++;
      }
      continue;
    }
    if (c === "'" || c === '"') {
      out += c;
      i++;
      while (i < text.length && text[i] !== c) {
        if (text[i] === '\\') {
          out += text.slice(i, i + 2);
          i += 2;
        } else {
          out += text[i];
          i++;
        }
      }
      if (i < text.length) { out += text[i]; i++; }
      continue;
    }
    if (c === '`') {
      out += c;
      i++;
      copyTemplateText();
      continue;
    }
    if (tplBraceDepths.length > 0) {
      if (c === '{') {
        tplBraceDepths[tplBraceDepths.length - 1]++;
        out += c;
        i++;
        continue;
      }
      if (c === '}') {
        const top = tplBraceDepths[tplBraceDepths.length - 1];
        if (top === 0) {
          tplBraceDepths.pop();
          out += c;
          i++;
          copyTemplateText();
          continue;
        }
        tplBraceDepths[tplBraceDepths.length - 1] = top - 1;
        out += c;
        i++;
        continue;
      }
    }
    out += c;
    i++;
  }
  return out;
}

function isPlusSeparator(between) {
  return stripCommentsPreservingLines(between).trim() === '+';
}

function evalStaticStringExpr(expr) {
  const trimmed = stripCommentsPreservingLines(expr).trim();
  if (!trimmed) return null;
  const tokens = stringLiterals(trimmed);
  if (!tokens.length || !tokens.every(t => t.standalone)) return null;
  if (trimmed.slice(0, tokens[0].start).trim() !== '' || trimmed.slice(tokens.at(-1).end).trim() !== '') return null;
  for (let i = 0; i < tokens.length - 1; i++) {
    if (trimmed.slice(tokens[i].end, tokens[i + 1].start).trim() !== '+') return null;
  }
  return tokens.map(t => t.value).join('');
}

function parsePathBuilderCalls(clean) {
  const calls = [];
  const callStart = /\b(?:join|resolve)\s*\(/g;
  let match;
  while ((match = callStart.exec(clean)) !== null) {
    const openIdx = clean.indexOf('(', match.index);
    let depth = 1;
    let k = openIdx + 1;
    const args = [];
    let argStart = k;
    while (k < clean.length && depth > 0) {
      const ch = clean[k];
      if (ch === "'" || ch === '"' || ch === '`') {
        k++;
        while (k < clean.length && clean[k] !== ch) {
          if (clean[k] === '\\') k += 2;
          else k++;
        }
        k++;
        continue;
      }
      if (ch === '(') depth++;
      else if (ch === ')') {
        depth--;
        if (depth === 0) {
          args.push(clean.slice(argStart, k));
          break;
        }
      } else if (ch === ',' && depth === 1) {
        args.push(clean.slice(argStart, k));
        argStart = k + 1;
      }
      k++;
    }
    if (depth === 0) {
      calls.push({ index: match.index, raw: clean.slice(match.index, k + 1).trim(), args });
    }
  }
  return calls;
}

function inwardPathCallViolations(relPath, codeText, baseLine = null) {
  const clean = stripCommentsPreservingLines(codeText);
  const hits = [];
  const lineAt = index => baseLine ?? clean.slice(0, index).split('\n').length;

  const doubleDirname = /\bdirname\s*\(\s*dirname\s*\([^;]*?\bimport\.meta\b|\bdirname\s*\(\s*import\.meta\.dirname\b/g;
  let match;
  while ((match = doubleDirname.exec(clean)) !== null) {
    hits.push(`${relPath}:${lineAt(match.index)}: ${match[0].trim()}`);
  }

  for (const call of parsePathBuilderCalls(clean)) {
    const evaluated = call.args.map(evalStaticStringExpr);
    for (let idx = 0; idx < evaluated.length; idx++) {
      const val = evaluated[idx];
      if (val === null) continue;
      const isParent = val === '..' || val === '../' || val.startsWith('../');
      if (!isParent) continue;
      const earlierMentionsImportMeta = call.args.slice(0, idx).some(a => /\bimport\.meta\b/.test(a));
      if (idx < call.args.length - 1 || (val.startsWith('../') && val.length > 3) || earlierMentionsImportMeta) {
        hits.push(`${relPath}:${lineAt(call.index)}: ${call.raw}`);
        break;
      }
    }
  }
  return hits;
}

function outwardPathCallViolations(relPath, codeText, baseLine = null) {
  const clean = stripCommentsPreservingLines(codeText);
  const hits = [];
  const lineAt = index => baseLine ?? clean.slice(0, index).split('\n').length;

  const evalOutwardSegment = argExpr => {
    const literal = evalStaticStringExpr(argExpr);
    if (literal !== null) return literal;
    if (!/\bimport\.meta\b/.test(argExpr)) return null;
    let dir = posix.dirname(relPath);
    if (
      /\bdirname\s*\(\s*import\.meta\.dirname\b/.test(argExpr)
      || /\bdirname\s*\(\s*dirname\s*\([^)]*\bimport\.meta\.url\b/.test(argExpr)
    ) {
      dir = posix.dirname(dir);
    }
    return dir;
  };

  for (const call of parsePathBuilderCalls(clean)) {
    const segs = call.args.map(evalOutwardSegment);
    let run = [];
    const flushRun = () => {
      if (run.length === 0) return false;
      const joined = posix.normalize(posix.join(...run));
      run = [];
      return (
        joined === 'src/runtime'
        || joined.startsWith('src/runtime/')
        || referencesRuntimeDir(relPath, joined)
      );
    };
    let flagged = false;
    for (const seg of segs) {
      if (seg !== null && seg !== '') {
        run.push(seg);
      } else if (flushRun()) {
        flagged = true;
        break;
      }
    }
    if (!flagged && flushRun()) flagged = true;
    if (flagged) hits.push(`${relPath}:${lineAt(call.index)}: ${call.raw}`);
  }
  return hits;
}

function scannedCandidates(source) {
  const candidates = [];
  const tokens = stringLiterals(source);
  for (const token of tokens) {
    candidates.push({ value: token.value, raw: token.raw, line: token.line, isModuleSpecifier: token.isModuleSpecifier });
    for (const embedded of embeddedModuleSpecifiers(token.value)) {
      candidates.push({ value: embedded, raw: token.raw, line: token.line, isModuleSpecifier: true });
    }
  }
  for (let i = 0; i < tokens.length; i++) {
    if (!tokens[i].standalone) continue;
    let endIdx = i;
    while (
      endIdx + 1 < tokens.length
      && tokens[endIdx + 1].standalone
      && isPlusSeparator(source.slice(tokens[endIdx].end, tokens[endIdx + 1].start))
    ) {
      endIdx++;
    }
    if (endIdx > i) {
      const folded = tokens.slice(i, endIdx + 1).map(t => t.value).join('');
      const raw = source.slice(tokens[i].start, tokens[endIdx].end);
      candidates.push({ value: folded, raw, line: tokens[i].line, isModuleSpecifier: tokens[i].isModuleSpecifier });
      for (const embedded of embeddedModuleSpecifiers(folded)) {
        candidates.push({ value: embedded, raw, line: tokens[i].line, isModuleSpecifier: true });
      }
      i = endIdx;
    }
  }
  return candidates;
}

function referencesRuntimeDir(relPath, candidate) {
  const clean = candidate.split('?')[0].split('#')[0].trim();
  if (!clean) return false;
  if (
    clean === '@promptdriven/runtime-client'
    || clean.startsWith('@promptdriven/runtime-client/')
    || /(?:^|[^A-Za-z0-9_.-])node_modules\/@promptdriven\/runtime-client(?:\/|$)/.test(clean)
  ) {
    return true;
  }
  if (/(?:^|[^A-Za-z0-9_.-])src\/runtime(?:\/|$)/.test(clean)) return true;
  if (clean.startsWith('./') || clean.startsWith('../')) {
    const resolved = posix.normalize(posix.join(posix.dirname(relPath), clean));
    if (resolved === 'src/runtime' || resolved.startsWith('src/runtime/')) return true;
  }
  if (posix.dirname(relPath) === 'src' && /^runtime\/[^'"]*\.(?:mjs|cjs|js)$/.test(clean)) return true;
  return false;
}

export function findSeamViolations(relPath, source) {
  if (relPath === 'src/runtime-seam.mjs' || relPath.startsWith('src/runtime/')) return [];
  const hits = [];
  if (/\.(?:mjs|cjs|js)$/.test(relPath)) {
    hits.push(...outwardPathCallViolations(relPath, source));
    for (const item of scannedCandidates(source)) {
      if (referencesRuntimeDir(relPath, item.value)) {
        hits.push(`${relPath}:${item.line}: ${item.raw}`);
      }
      hits.push(...outwardPathCallViolations(relPath, item.value, item.line));
    }
    return [...new Set(hits)];
  }
  const lines = source.split('\n');
  lines.forEach((line, index) => {
    const trimmed = line.trim();
    if (!trimmed || trimmed.startsWith('#')) return;
    if (/(?:^|[^A-Za-z0-9_.-])(?:src\/runtime(?:\/|$)|@promptdriven\/runtime-client(?![A-Za-z0-9_.-]))/.test(line)) {
      hits.push(`${relPath}:${index + 1}: ${trimmed}`);
    }
  });
  return hits;
}

function referencesOutsideRuntime(relPath, candidate, { isModuleSpecifier = false } = {}) {
  const clean = candidate.split('?')[0].split('#')[0].trim();
  if (!clean) return false;
  if (isModuleSpecifier && (clean === '..' || clean === '../')) return true;
  if ((clean.startsWith('./') || clean.startsWith('../')) && clean !== './' && clean !== '../') {
    const resolved = posix.normalize(posix.join(posix.dirname(relPath), clean));
    if (resolved !== 'src/runtime' && !resolved.startsWith('src/runtime/')) return true;
  }
  if (/(?:^|[^A-Za-z0-9_.-])(?:src\/(?!runtime(?:\/|$))[A-Za-z0-9_./-]+\.(?:mjs|cjs|js)|bin\/pdd\.mjs)(?:$|[^A-Za-z0-9_.-])/.test(clean)) {
    return true;
  }
  return false;
}

export function findInwardViolations(relPath, source) {
  if (!relPath.startsWith('src/runtime/')) return [];
  const hits = [...inwardPathCallViolations(relPath, source)];
  for (const item of scannedCandidates(source)) {
    if (referencesOutsideRuntime(relPath, item.value, { isModuleSpecifier: item.isModuleSpecifier })) {
      hits.push(`${relPath}:${item.line}: ${item.raw}`);
    }
    hits.push(...inwardPathCallViolations(relPath, item.value, item.line));
  }
  return [...new Set(hits)];
}

test('SEAM1: src/runtime/ is removed and only src/runtime-seam.mjs imports @promptdriven/runtime-client across src, bin and scripts', () => {
  assert.equal(existsSync(join(root, 'src/runtime')), false, 'src/runtime/ must not exist post-cutoff');
  assert.equal(existsSync(join(root, 'test/runtime-package')), false, 'test/runtime-package/ must not exist post-cutoff');
  const files = [...walk('src'), ...walk('bin'), ...walk('scripts')]
    .filter(rel => rel !== 'src/runtime-seam.mjs');
  assert.ok(files.length >= 75, `expected full pdd file scan, got ${files.length}`);
  const violations = files.flatMap(rel => findSeamViolations(rel, readFileSync(join(root, rel), 'utf8')));
  assert.deepEqual(violations, [], `Files outside src/runtime-seam.mjs must not import @promptdriven/runtime-client or src/runtime/:\n${violations.join('\n')}`);
});

test('SEAM2: src/runtime-seam.mjs imports only @promptdriven/runtime-client root entry and exposes its surface', async () => {
  const seamSource = readFileSync(join(root, 'src/runtime-seam.mjs'), 'utf8');
  const runtimeSpecifiers = scannedCandidates(seamSource)
    .map(item => item.value)
    .filter(specifier => referencesRuntimeDir('src/runtime-seam.mjs', specifier));
  assert.deepEqual([...new Set(runtimeSpecifiers)], ['@promptdriven/runtime-client']);
  const seam = await import('../src/runtime-seam.mjs');
  const entry = await import('@promptdriven/runtime-client');
  const seamOnlyHostExports = [
    'COMMAND_EXIT_CODE',
    'NO_TESTS',
    'PROMPT_TESTS_LABEL',
    'PROMPT_TESTS_WORDS',
    'STATE_EXIT_CODES',
    'exitCodeFor',
    'exitFor',
    'expectedTestPath',
    'hasAcceptance',
    'isStoryPath',
    'matchTests',
    'orphanSummary',
    'outcomeExitCode',
    'selectTests',
    'whyNoTests',
  ];
  const seamForwardCompatExports = [
    'projectCheckReconciliation',
    'reconcileCheckReceipt',
  ];
  const retiredRuntimeClientExports = new Set(['contracts', 'runContracts']);
  const seamRetiredRuntimeExports = new Set([
    'fillHashes',
    'formatWarningLines',
    'interfaceFormatWarnings',
    'migrateRuntimeWorkspace',
    'planProgramCase',
    'planProgramSession',
    'prepareProgramInvocation',
    'run',
    'runProgram',
    'runtimeWorkspaceMigrationStore',
    'schemaKeywordWarningLines',
  ]);
  const activeEntryKeys = Object.keys(entry).filter(
    key => !retiredRuntimeClientExports.has(key) && !seamRetiredRuntimeExports.has(key),
  );
  assert.deepEqual(
    Object.keys(seam).sort(),
    [...new Set([...activeEntryKeys, ...seamOnlyHostExports, ...seamForwardCompatExports])].sort(),
  );
  for (const key of retiredRuntimeClientExports) {
    assert.equal(Object.hasOwn(seam, key), false, `retired CLI export ${key} must not remain on src/runtime-seam.mjs`);
  }
  for (const key of seamOnlyHostExports) {
    assert.equal(Object.hasOwn(entry, key), false, `cut host symbol ${key} must not remain on @promptdriven/runtime-client`);
  }
  for (const key of seamRetiredRuntimeExports) {
    assert.equal(Object.hasOwn(seam, key), false, `retired runtime symbol ${key} must not remain on src/runtime-seam.mjs`);
  }
  for (const key of seamForwardCompatExports) {
    assert.equal(typeof seam[key], 'function', `forward-compatible seam export ${key} must be a function`);
  }
  for (const key of activeEntryKeys) {
    assert.equal(typeof seam[key], typeof entry[key], `seam export ${key} must match typeof @promptdriven/runtime-client`);
  }
});

test('SEAM4: Try CLI launcher names stable pdd-owned src/try-doors.mjs entry', async t => {
  const { pathToFileURL } = await import('node:url');
  const { Readable } = await import('node:stream');
  const { rmSync, writeFileSync } = await import('node:fs');
  const { harbor, fakeRuntime, portsFor, PLACE } = await import('./helpers/runtime-fake.mjs');
  const seam = await import('../src/runtime-seam.mjs');
  const stableEntry = await import('../src/try-doors.mjs');
  assert.equal(stableEntry.runShim, seam.runShim);
  const setup = harbor(t, repo => {
    rmSync(join(repo, 'tests/unknown-item.json'));
    const input = { type: 'object', properties: { argv: { type: 'array', items: { type: 'string' } } }, required: ['argv'], additionalProperties: false };
    const result = { type: 'object', properties: { stdout: { type: 'string' }, stderr: { type: 'string' }, exit_code: { type: 'integer' } }, required: ['stdout', 'stderr', 'exit_code'], additionalProperties: false };
    const iface = { status: 'draft', prose_sha256: '', entries: [{ operation: 'main', input_schema: input, result_schema: result, errors: [] }], calls: [], resources: [], limits: { max_steps: 1, max_model_calls: 1 }, conventions: ['input_schema', 'result_schema'].map(key => ({ path: `/entries/0/${key}`, convention: 'cli' })) };
    const content = () => `# paperclip\n\nPrint each argument.\n\n## Dependencies\n\nNone.\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${JSON.stringify(iface)}\n\`\`\`\n</details>\n`;
    iface.prose_sha256 = seam.proseSha256(content());
    writeFileSync(join(repo, PLACE), content());
    writeFileSync(join(repo, 'user_stories/place-order.md'), '# Arguments\n\nI can pass words.\n\n## Acceptance criteria\n\n1. Each argument prints.\n');
    const doc = { schema_version: 'prompt-runtime.program-scenario.v1', story_path: 'user_stories/place-order.md', criteria: [{ id: 'AC1', text: 'Each argument prints.' }], initial_world: {}, simulation: {}, context: [], steps: [{ step_id: 'one', entry_path: PLACE, operation: 'main', input: { argv: ['hi'] }, checks: [{ criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'hi\n' }] }] };
    writeFileSync(join(repo, 'tests/place-order.json'), JSON.stringify(doc, null, 2) + '\n');
  });
  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.url.endsWith('/model')) return { status: 200, json: { calls: { cap: 40, remaining: 40 } } };
    if (entry.command === 'lint') return { status: 200, json: f.lint(entry.request.requestId) };
    if (entry.command === 'try') return { status: 200, json: f.tryJob(entry.request.requestId) };
    return { status: 200, json: f.tryJob(entry.url.split('/').at(-1)) };
  });
  const { ports } = portsFor({ HOME: setup.home, PDD_RUNTIME_URL: fake.origin, PDD_STATE_DIR: setup.state }, { stdin: Readable.from([]), openUrl: async () => false });
  const code = await seam.runTry({ cwd: setup.repo, words: ['place-order'], options: { '--cli': true } }, ports);
  assert.equal(code, 0, ports.stderr.text);
  const launcherText = readFileSync(join(setup.repo, '.pdd/try/bin/paperclip'), 'utf8');
  const expectedUrl = pathToFileURL(join(root, 'src/try-doors.mjs')).href;
  assert.ok(launcherText.includes(expectedUrl), `expected launcher to include ${expectedUrl}, got:\n${launcherText}`);
  assert.ok(!launcherText.includes('/src/runtime/try-doors.mjs'), launcherText);
});

test('SEAM3: detector catches static, dynamic, re-export, URL, escaped and child-process imports of src/runtime/', () => {
  const cases = [
    ['src/pdd-cli.mjs', "import { runCheck } from './runtime/runtime-client.mjs';\n"],
    ['src/pdd-cli.mjs', "export * from './runtime/index.mjs';\n"],
    ['src/autopilot/cli-and-ledger.mjs', "const m = await import('../runtime/runtime-client.mjs');\n"],
    ['src/workflow-replay.mjs', "const u = new URL('./runtime/runtime-preflight.mjs', import.meta.url);\n"],
    ['src/workflow-replay.mjs', "const script = `import {captureSource} from ${JSON.stringify(new URL('./runtime/runtime-preflight.mjs', import.meta.url).href)};`;\n"],
    ['src/pdd-cli.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', \"import {runCheck} from './runtime/runtime-client.mjs';\"], {cwd: new URL('.', import.meta.url)});\n"],
    ['src/pdd-cli.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', `export { runCheck } from './runtime/runtime-client.mjs';`]);\n"],
    ['src/pdd-cli.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', \"await import('./runtime/runtime-client.mjs');\"]);\n"],
    ['src/pdd-cli.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', \"new URL('./runtime/runtime-client.mjs', import.meta.url);\"]);\n"],
    ['src/pdd-cli.mjs', "import './\\x72untime/runtime-client.mjs';\n"],
    ['src/pdd-cli.mjs', "import './\\u0072untime/runtime-client.mjs';\n"],
    ['src/pdd-cli.mjs', "const m = await import(`./\\u{72}untime/runtime-client.mjs`);\n"],
    ['src/pdd-cli.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', \"import './\\\\x72untime/runtime-client.mjs';\"]);\n"],
    ['src/pdd-cli.mjs', "const m = await import('./run' + 'time/runtime-client.mjs');\n"],
    ['src/pdd-cli.mjs', "import(pathToFileURL(join(import.meta.dirname, 'runtime', 'runtime-client.mjs')).href);\n"],
    ['src/pdd-cli.mjs', "import(pathToFileURL(join(dirname(fileURLToPath(import.meta.url)), 'runtime', 'index.mjs')).href);\n"],
    ['src/pdd-cli.mjs', "const p = join(here, 'runtime', 'runtime-client.mjs');\n"],
    ['src/pdd-cli.mjs', "const p = resolve(packageRoot, 'src', 'runtime', 'index.mjs');\n"],
    ['src/pdd-cli.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', \"import(pathToFileURL(join(import.meta.dirname, 'runtime', 'runtime-client.mjs')).href);\"]);\n"],
    ['bin/pdd.mjs', "import '../src/runtime/index.mjs';\n"],
    ['bin/pdd.mjs', "import(pathToFileURL(join(import.meta.dirname, '..', 'src', 'runtime', 'index.mjs')).href);\n"],
    ['scripts/list-tests.mjs', "const p = 'src/runtime/runtime-client.mjs';\n"],
    ['scripts/vm-suite.sh', "node src/runtime/runtime-client.mjs\n"],
    ['src/pdd-cli.mjs', "import { runCheck } from '@promptdriven/runtime-client';\n"],
    ['src/pdd-cli.mjs', "const m = await import('@promptdriven/runtime-client/runtime-client.mjs');\n"],
    ['scripts/vm-suite.sh', "node --input-type=module -e 'import \"@promptdriven/runtime-client\"'\n"],
  ];
  for (const [file, code] of cases) {
    assert.ok(findSeamViolations(file, code).length > 0, `expected violation for ${file}: ${code.trim()}`);
  }
  // Comments, .pdd/runtime, test/runtime/ and prompts/cli/runtime-entry.prompt.md are allowed.
  assert.deepEqual(findSeamViolations('src/workflow-view.mjs', "// Moved to src/runtime/runtime-preflight.mjs\nimport { findTests } from './runtime-seam.mjs';\nconst a = '.pdd/runtime';\nconst b = 'test/runtime/foo.json';\nconst c = 'prompts/cli/runtime-entry.prompt.md';\nconst d = join(env.HOME, '.pdd', 'runtime');\n"), []);
});

const RUNTIME_OUTPUT_PURE_LEAVES = ['src/lint-compatibility-display.mjs'];
const RUNTIME_CLIENT_PURE_LEAVES = ['src/try-session.mjs'];

test('SEAM5 (R2-3): every CLI command family, child entry, Autopilot tick and library entry respects module boundaries, cycles and guarded load failures', async t => {
  const { execFile, execFileSync, spawnSync } = await import('node:child_process');
  const { chmodSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } = await import('node:fs');
  const { tmpdir } = await import('node:os');
  const { relative, sep } = await import('node:path');
  const { pathToFileURL } = await import('node:url');
  const { promisify } = await import('node:util');
  const { PUBLIC_COMMAND_ROUTES } = await import('../src/command-catalog.mjs');

  const execFileAsync = promisify(execFile);
  const scratch = mkdtempSync(join(tmpdir(), 'pdd-seam5-'));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));

  const home = join(scratch, 'home');
  const stateDir = join(scratch, 'state');
  const nonGit = join(scratch, 'nongit');
  const repo = join(scratch, 'repo');
  const fakeBin = join(scratch, 'bin');
  for (const d of [home, stateDir, nonGit, join(repo, 'prompts'), join(repo, 'user_stories'), join(repo, 'tests'), fakeBin]) {
    mkdirSync(d, { recursive: true });
  }
  for (const tool of ['gh', 'claude', 'gemini', 'agy', 'herdr']) {
    const p = join(fakeBin, tool);
    writeFileSync(p, '#!/bin/sh\nexit 1\n');
    chmodSync(p, 0o755);
  }
  writeFileSync(join(fakeBin, 'codex'), '#!/bin/sh\nif [ "$1" = "login" ]; then echo "Logged in"; exit 0; fi\nexit 1\n');
  chmodSync(join(fakeBin, 'codex'), 0o755);
  writeFileSync(join(repo, 'prompts/a.prompt.md'), '# A\n\nDo a.\n\n## Dependencies\n\nNone.\n');
  writeFileSync(join(repo, 'user_stories/a.md'), '# A\n\nI can a.\n\n## Acceptance criteria\n\n1. A.\n');
  writeFileSync(
    join(repo, 'tests/a.json'),
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/a.md',
      criteria: [{ id: 'AC1', text: 'A.' }],
      initial_world: {},
      steps: [{ step_id: 's1', entry_path: 'prompts/a.prompt.md', operation: 'a', input: {}, checks: [{ criterion_id: 'AC1', target: 'result', path: '', op: 'equals', value: 1 }] }],
    }) + '\n',
  );
  execFileSync('git', ['init', '-q'], { cwd: repo });
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['-c', 'user.name=T', '-c', 'user.email=t@e.c', 'commit', '-q', '-m', 'init'], { cwd: repo });

  const preload = join(scratch, 'hook.mjs');
  writeFileSync(
    preload,
    `import { registerHooks } from 'node:module';
import { appendFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
const out = process.env.PROBE_OUT;
registerHooks({
  resolve(specifier, context, nextResolve) {
    const res = nextResolve(specifier, context);
    if (res.url && res.url.startsWith('file://')) {
      const parent = context.parentURL && context.parentURL.startsWith('file://') ? fileURLToPath(context.parentURL) : '';
      appendFileSync(out, parent + '\\t' + fileURLToPath(res.url) + '\\n');
    }
    return res;
  }
});\n`,
  );

  const ALLOWED_BASE_CYCLES = new Set([
    'src/runtime/runtime-client.mjs <-> src/runtime/runtime-slots.mjs',
    'src/runtime/runtime-client.mjs <-> src/runtime/runtime-slots.mjs <-> src/runtime/try-doors.mjs',
    'src/toml-string.mjs <-> src/workflow-herdr-layout.mjs',
  ]);

  const findTarjanCycles = adj => {
    let idx = 0;
    const indices = new Map();
    const low = new Map();
    const stack = [];
    const onStack = new Set();
    const cycles = [];
    const strong = v => {
      indices.set(v, idx);
      low.set(v, idx);
      idx++;
      stack.push(v);
      onStack.add(v);
      for (const w of adj.get(v) ?? []) {
        if (!indices.has(w)) {
          strong(w);
          low.set(v, Math.min(low.get(v), low.get(w)));
        } else if (onStack.has(w)) {
          low.set(v, Math.min(low.get(v), indices.get(w)));
        }
      }
      if (low.get(v) === indices.get(v)) {
        const scc = [];
        let w;
        do {
          w = stack.pop();
          onStack.delete(w);
          scc.push(w);
        } while (w !== v);
        if (scc.length > 1) cycles.push(scc.sort().join(' <-> '));
      }
    };
    for (const v of adj.keys()) {
      if (!indices.has(v)) strong(v);
    }
    return cycles.sort();
  };

  // 1. Static ESM import/re-export graph across all src/ and installed @promptdriven/runtime-client files.
  const pkgRuntimeDir = 'node_modules/@promptdriven/runtime-client/src/runtime';
  const staticFiles = [
    ...walk('src').filter(f => f.endsWith('.mjs')).map(rel => [rel, rel]),
    ...walk(pkgRuntimeDir).filter(f => f.endsWith('.mjs')).map(diskRel => [`src/runtime/${diskRel.slice(pkgRuntimeDir.length + 1)}`, diskRel]),
  ];
  const staticAdj = new Map();
  for (const [rel, diskRel] of staticFiles) {
    const clean = stripCommentsPreservingLines(readFileSync(join(root, diskRel), 'utf8'));
    const edges = new Set();
    const staticRe = /\b(?:import|export)\s+(?:[^'"]*?\bfrom\s*)?(['"])([^'"]+)\1/g;
    let m;
    while ((m = staticRe.exec(clean)) !== null) {
      const spec = decodeJsEscapes(m[2]);
      if (spec === '@promptdriven/runtime-client') {
        edges.add('src/runtime/index.mjs');
        continue;
      }
      if (!spec.startsWith('./') && !spec.startsWith('../')) continue;
      const target = posix.normalize(posix.join(posix.dirname(rel), spec));
      if (target.startsWith('src/') && target.endsWith('.mjs') && target !== rel) edges.add(target);
    }
    staticAdj.set(rel, edges);
  }
  const novelStaticCycles = findTarjanCycles(staticAdj).filter(c => !ALLOWED_BASE_CYCLES.has(c));
  assert.deepEqual(novelStaticCycles, [], `unexpected new static import cycle: ${novelStaticCycles.join('; ')}`);
  for (const [parent, leaves] of [
    ['src/runtime/runtime-output.mjs', RUNTIME_OUTPUT_PURE_LEAVES],
    ['src/runtime/runtime-client.mjs', RUNTIME_CLIENT_PURE_LEAVES],
  ]) {
    for (const leaf of leaves) {
      const runtimeLeaf = `src/runtime/${leaf.slice('src/'.length)}`;
      assert.ok(staticAdj.get(parent)?.has(runtimeLeaf), `${leaf} must remain a ${parent} dependency`);
      assert.deepEqual([...staticAdj.get(runtimeLeaf) ?? []], [], `${leaf} must remain a pure leaf`);
    }
  }

  const ASYNC_SEAM_BRIDGE_PROBES = new Set([
    'cli:test', 'cli:lint', 'cli:direct-try',
    'cli:jobs', 'cli:mcp', 'child:try-doors-launcher',
  ]);

  const analyzeProbeLines = (lines, { ignoreAsyncSeamOutgoing = false } = {}) => {
    const out = new Set();
    const adj = new Map();
    const pkgRuntimePrefix = `${pkgRuntimeDir}/`;
    const pkgEntryRel = 'node_modules/@promptdriven/runtime-client/src/index.mjs';
    const toRel = full => {
      if (!full) return null;
      const rel = relative(root, full).split(sep).join('/');
      if (rel === pkgEntryRel) return 'src/runtime/index.mjs';
      if (rel.startsWith(pkgRuntimePrefix) && rel.endsWith('.mjs')) {
        return `src/runtime/${rel.slice(pkgRuntimePrefix.length)}`;
      }
      return rel.startsWith('src/') && rel.endsWith('.mjs') ? rel : null;
    };
    for (const line of lines) {
      const tab = line.indexOf('\t');
      const parentRel = tab >= 0 ? toRel(line.slice(0, tab)) : null;
      const targetFull = tab >= 0 ? line.slice(tab + 1) : line;
      let rel = toRel(targetFull);
      if (!rel) continue;
      if (parentRel && parentRel !== rel && !(ignoreAsyncSeamOutgoing && parentRel === 'src/runtime-seam.mjs' && !rel.startsWith('src/runtime/'))) {
        if (!adj.has(parentRel)) adj.set(parentRel, new Set());
        adj.get(parentRel).add(rel);
      }
      if (
        rel === 'src/runtime-seam.mjs' ||
        rel === 'src/runtime/index.mjs' ||
        rel === 'src/runtime/secret-redaction.mjs' ||
        rel === 'src/secret-redaction.mjs' ||
        rel === 'src/product-documents.mjs' ||
        rel === 'src/workflow-eligibility.mjs' ||
        rel === 'src/test-selection.mjs' ||
        rel === 'src/runtime-exit.mjs' ||
        rel === 'src/prompt-tests-words.mjs'
      ) continue;
      if (rel === 'src/runtime/agent-ask.mjs') rel = 'src/shared/agent-process.mjs';
      if (rel.startsWith('src/runtime/')) rel = `src/${rel.slice('src/runtime/'.length)}`;
      out.add(rel);
    }
    return { loaded: [...out].sort(), cycles: findTarjanCycles(adj) };
  };

  let seq = 0;
  const runProbe = async (key, args, cwd) => {
    const outFile = join(scratch, `out-${++seq}.txt`);
    writeFileSync(outFile, '');
    const child = execFileAsync(process.execPath, ['--import', pathToFileURL(preload).href, ...args], {
      cwd,
      env: {
        PATH: `${fakeBin}:/usr/bin:/bin`,
        HOME: home,
        PDD_STATE_DIR: stateDir,
        PDD_RUNTIME_URL: 'http://127.0.0.1:9',
        PROBE_OUT: outFile,
      },
      timeout: 8000,
    });
    child.child.stdin?.end();
    try { await child; } catch {}
    const lines = readFileSync(outFile, 'utf8').split('\n').filter(Boolean);
    return analyzeProbeLines(lines, { ignoreAsyncSeamOutgoing: ASYNC_SEAM_BRIDGE_PROBES.has(key) });
  };

  // Every route local in PUBLIC_COMMAND_ROUTES must map to a probed switch arm.
  const coveredLocals = new Set([
    'help', 'version', 'version-detailed', 'completion', 'setup', 'init', 'status', 'lint', 'vector-export', 'prove', 'file-owner',
    'runtime-check', 'runtime-try', 'runtime-jobs', 'mcp',
    'product-status', 'product-next', 'product-start',
    'autopilot-start', 'autopilot-stop', 'autopilot-status', 'autopilot-tick', 'autopilot-cluster', 'autopilot-investigate', 'autopilot-eject',
    'metrics',
    'accounts', 'tool', 'update', 'doctor',
  ]);
  for (const route of PUBLIC_COMMAND_ROUTES) {
    assert.ok(coveredLocals.has(route.local), `PUBLIC_COMMAND_ROUTES local ${route.local} (${route.id}) must be covered in SEAM5`);
  }

  // The JavaScript CLI module graph: bin/pdd.mjs now only starts the native program.
  const bin = join(root, 'test/helpers/js-cli/pdd.js');
  const launcherScript = 'import(process.argv[1]).then(async ({ runShim }) => { process.exitCode = await runShim(process.argv[2], process.argv.slice(3)); }).catch(() => { process.exitCode = 125; });';
  const probes = [
    ['cli:--help', [bin, '--help'], repo],
    ['cli:help-topic', [bin, 'help', 'prompting'], repo],
    ['cli:--version', [bin, '--version'], repo],
    ['cli:completion', [bin, 'completion', 'bash'], repo],
    ['cli:setup', [bin, 'setup', '--yes'], repo],
    ['cli:doctor', [bin, 'doctor', '--json'], nonGit],
    ['cli:init', [bin, 'init'], repo],
    ['cli:status', [bin, 'status', '--json'], repo],
    ['cli:status-files', [bin, 'status', '--files', '--json'], repo],
    ['cli:owner', [bin, 'owner', 'prompts/a.prompt.md', '--json'], repo],
    ['cli:status-changed', [bin, 'status', '--changed', 'prompts/a.prompt.md', '--json'], repo],
    ['cli:test', [bin, 'test', 'a'], repo],
    ['cli:lint', [bin, 'lint', '--local'], repo],
    ['cli:vector-export', [bin, 'vector', 'export', '--json'], repo],
    ['cli:prove', [bin, 'prove', '--json'], repo],
    ['cli:direct-try', [bin, '--stop', 'a'], repo],
    ['cli:jobs', [bin, 'jobs'], repo],
    ['cli:codex', [bin, 'codex', '--pdd-help'], nonGit],
    ['cli:claude', [bin, 'claude', '--pdd-help'], nonGit],
    ['cli:agy', [bin, 'agy', '--pdd-help'], nonGit],
    ['cli:mcp', [bin, 'mcp'], repo],
    ['cli:product-status', [bin, 'product', 'status'], repo],
    ['cli:product-next', [bin, 'product', 'next'], repo],
    ['cli:product-start', [bin, 'product', 'start', 'r1', '--no-run'], repo],
    ['cli:autopilot-start', [bin, 'autopilot', 'start', '--mode', 'bad'], nonGit],
    ['cli:autopilot-stop', [bin, 'autopilot', 'stop'], nonGit],
    ['cli:autopilot-status', [bin, 'autopilot', 'status'], nonGit],
    ['cli:autopilot-investigate', [bin, 'autopilot', 'investigate'], nonGit],
    ['cli:autopilot-tick', [bin, 'autopilot', 'tick', '--mode', 'bad', '--json'], nonGit],
    ['cli:autopilot-cluster', [bin, 'autopilot', 'cluster', '--json'], nonGit],
    ['cli:autopilot-eject', [bin, 'autopilot', 'eject', 'UNKNOWN.md', '--json'], nonGit],
    ['cli:metrics', [bin, 'metrics', '--repo', 'acme/demo', '--offline', '--json'], nonGit],
    ['child:try-doors-launcher', ['--input-type=commonjs', '-e', launcherScript, '--', pathToFileURL(join(root, 'src/try-doors.mjs')).href, join(scratch, 'missing.door.json')], nonGit],
    ['lib:svg-layout.mjs', ['--input-type=module', '-e', `await import(${JSON.stringify(pathToFileURL(join(root, 'src/svg-layout.mjs')).href)})`], nonGit],
    ['lib:file-owner.mjs', ['--input-type=module', '-e', `await import(${JSON.stringify(pathToFileURL(join(root, 'src/file-owner.mjs')).href)})`], nonGit],
    ['lib:changed-map.mjs', ['--input-type=module', '-e', `await import(${JSON.stringify(pathToFileURL(join(root, 'src/core/changed-map.mjs')).href)})`], nonGit],
    ['lib:shared/agent-process.mjs', ['--input-type=module', '-e', `await import(${JSON.stringify(pathToFileURL(join(root, 'src/shared/agent-process.mjs')).href)})`], nonGit],
    ['lib:product.mjs', ['--input-type=module', '-e', `await import(${JSON.stringify(pathToFileURL(join(root, 'src/product.mjs')).href)})`], nonGit],
  ];

  const ACYCLIC_ENTRIES = new Set([
    'cli:--help', 'cli:doctor', 'cli:owner', 'cli:status-changed', 'cli:status-files', 'cli:vector-export',
    'lib:svg-layout.mjs',
    'lib:file-owner.mjs', 'lib:changed-map.mjs', 'lib:shared/agent-process.mjs',
  ]);
  const ZERO_SRC_ENTRIES = new Set();
  const LIGHT_ENTRIES = new Set([
    'cli:--help', 'cli:help-topic', 'cli:--version', 'cli:completion', 'cli:doctor',
    'cli:status-files', 'cli:owner', 'cli:status-changed', 'cli:vector-export',
    'cli:jobs', 'cli:direct-try', 'cli:mcp',
    'cli:codex', 'cli:claude', 'cli:agy',
    'child:try-doors-launcher',
    'lib:svg-layout.mjs', 'lib:file-owner.mjs', 'lib:changed-map.mjs', 'lib:shared/agent-process.mjs',
  ]);
  const HEAVY_ORCHESTRATORS = new Set([
    'src/autopilot/cli-and-ledger.mjs',
    'src/product.mjs',
  ]);
  for (let i = 0; i < probes.length; i += 8) {
    const chunk = probes.slice(i, i + 8);
    const probeBatch = await Promise.all(chunk.map(([key, args, cwd]) => runProbe(key, args, cwd)));
    chunk.forEach(([key], idx) => {
      const { loaded, cycles } = probeBatch[idx];
      for (const mod of loaded) {
        assert.ok(
          existsSync(join(root, mod)) || (mod.startsWith('src/') && existsSync(join(root, pkgRuntimeDir, mod.slice(4)))),
          `missing loaded module on disk for ${key}: ${mod}`,
        );
      }
      if (ZERO_SRC_ENTRIES.has(key)) {
        assert.deepEqual(loaded, [], `standalone script ${key} must not load src/ modules`);
      }
      if (LIGHT_ENTRIES.has(key)) {
        const heavy = loaded.filter(mod => HEAVY_ORCHESTRATORS.has(mod));
        assert.deepEqual(heavy, [], `light entry ${key} must not pull heavy orchestrators: ${heavy.join(', ')}`);
      }
      if (ACYCLIC_ENTRIES.has(key)) {
        assert.deepEqual(cycles, [], `expected zero import cycles for ${key}`);
      } else {
        const novel = cycles.filter(c => !ALLOWED_BASE_CYCLES.has(c));
        assert.deepEqual(novel, [], `unexpected new import cycle for ${key}: ${novel.join('; ')}`);
      }
    });
  }

  // Guarded load failures must not escape try/catch, and light/leaf entries must not depend on unrelated leaves.
  const runWithRejectedModule = (rejectSuffix, entryArgs, cwd = nonGit) => {
    const hook = `import { registerHooks } from 'node:module'; registerHooks({ resolve(s, c, n) { const r = n(s, c); if (r.url && r.url.endsWith(${JSON.stringify(rejectSuffix)})) throw new Error('REVIEW_LOAD_FAILURE'); return r; } });`;
    return spawnSync(process.execPath, ['--import', `data:text/javascript,${encodeURIComponent(hook)}`, ...entryArgs], {
      cwd,
      env: {
        PATH: `${fakeBin}:/usr/bin:/bin`,
        HOME: home,
        PDD_STATE_DIR: stateDir,
        PDD_RUNTIME_URL: 'http://127.0.0.1:9',
      },
      encoding: 'utf8',
      stdio: ['ignore', 'pipe', 'pipe'],
    });
  };

  assert.equal(runWithRejectedModule('/runtime-client.mjs', [bin, '--help']).status, 0);
  for (const tool of ['codex', 'claude']) {
    assert.equal(runWithRejectedModule('/runtime-client.mjs', [bin, tool, '--pdd-help']).status, 0);
  }

  for (const [cmdArgs, suffix] of [
    [['test', 'a'], '/file-owner.mjs'],
    [['--stop', 'a'], '/agent-config.mjs'],
  ]) {
    const checkOrTryFail = runWithRejectedModule(suffix, [bin, ...cmdArgs], repo);
    assert.equal(checkOrTryFail.status, 3);
    assert.equal(
      checkOrTryFail.stderr.trim(),
      'pdd stopped with an internal error. If it sent checks, read them with pdd test --read. Do not send them again. Reason: REVIEW_LOAD_FAILURE',
    );
  }

  // Lazy-loading proof: rejecting screen-compare.mjs must not break ordinary lint --local or mcp startup.
  assert.equal(runWithRejectedModule('/screen-compare.mjs', [bin, 'lint', '--local'], repo).status, 0);
  assert.equal(runWithRejectedModule('/screen-compare.mjs', [bin, 'mcp']).status, 0);

  for (const suffix of ['/runtime-client.mjs', '/product-documents.mjs']) {
    const mcpFail = runWithRejectedModule(suffix, [bin, 'mcp']);
    assert.equal(mcpFail.status, 1);
    assert.equal(mcpFail.stderr.trim(), 'pdd mcp could not start. Reason: REVIEW_LOAD_FAILURE');
  }
  const jobsFail = runWithRejectedModule('/runtime-slots.mjs', [bin, 'jobs']);
  assert.equal(jobsFail.status, 5);
  assert.equal(jobsFail.stderr.trim(), 'Local interpreter jobs could not be read. Reason: REVIEW_LOAD_FAILURE');

  const launcherFailScript = 'import(process.argv[1]).then(async ({ runShim }) => { process.exitCode = await runShim(process.argv[2], process.argv.slice(3)); }).catch(() => { process.stderr.write("pdd: The installed adapter could not load. Run pdd simulate STORY --cli again.\\n"); process.exitCode = 125; });';
  const launcherFail = runWithRejectedModule(
    '/line-reader.mjs',
    ['--input-type=commonjs', '-e', launcherFailScript, '--', pathToFileURL(join(root, 'src/try-doors.mjs')).href, join(scratch, 'missing.door.json')],
  );
  assert.equal(launcherFail.status, 125);
  assert.equal(launcherFail.stderr, 'pdd: The installed adapter could not load. Run pdd simulate STORY --cli again.\n');

  assert.equal(
    runWithRejectedModule('/runtime-output.mjs', ['--input-type=module', '-e', `await import(${JSON.stringify(pathToFileURL(join(root, 'src/svg-layout.mjs')).href)})`]).status,
    0,
  );
});

test('SEAM6: installed @promptdriven/runtime-client modules do not import or address host pdd paths', () => {
  assert.equal(existsSync(join(root, 'src/runtime')), false);
  const pkgRuntimeDir = 'node_modules/@promptdriven/runtime-client/src/runtime';
  const files = walk(pkgRuntimeDir);
  assert.ok(files.length >= 25, `expected full runtime-client file scan, got ${files.length}`);
  const violations = files.flatMap(diskRel => {
    const logicalRel = `src/runtime/${diskRel.slice(pkgRuntimeDir.length + 1)}`;
    const content = readFileSync(join(root, diskRel), 'utf8');
    const lines = content.split('\n');
    return findInwardViolations(logicalRel, content).filter(hit => {
      // runtime-client@2.0.1 reads its own package.json (node_modules/@promptdriven/runtime-client/package.json) via runtimeClientVersion().
      const m = /^src\/runtime\/runtime-client\.mjs:(\d+): '\.\.\/\.\.\/package\.json'$/.exec(hit);
      if (m) {
        const lineText = lines[Number(m[1]) - 1] ?? '';
        if (lineText.includes("new URL('../../package.json', import.meta.url)")) return false;
      }
      return true;
    });
  });
  assert.deepEqual(violations, [], `Files in @promptdriven/runtime-client must not import host pdd paths:\n${violations.join('\n')}`);
});

test('SEAM7: inward detector catches static, dynamic, require, package.json URL, escaped, child-process and string paths outside src/runtime/', () => {
  const cases = [
    ['src/runtime/runtime-slots.mjs', "import { NAMES } from '../command-catalog.mjs';\n"],
    ['src/runtime/index.mjs', "export * from '../runtime-seam.mjs';\n"],
    ['src/runtime/interface-draft.mjs', "const m = await import('../approval-policy.mjs');\n"],
    ['src/runtime/runtime-check-plan.mjs', "const { headerPrompts } = req('../file-owner.mjs');\n"],
    ['src/runtime/runtime-client.mjs', "const pkg = new URL('../../package.json', import.meta.url);\n"],
    ['src/runtime/try-doors.mjs', "const script = `import ${JSON.stringify('../try-doors.mjs')}`;\n"],
    ['src/runtime/runtime-client.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', \"import { NAMES } from '../command-catalog.mjs';\"], {cwd: new URL('.', import.meta.url)});\n"],
    ['src/runtime/runtime-client.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', \"export * from '../product.mjs';\"]);\n"],
    ['src/runtime/runtime-client.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', \"await import('../workflow-runner.mjs');\"]);\n"],
    ['src/runtime/runtime-client.mjs', "execFileSync(process.execPath, ['--input-type=module', '-e', \"new URL('../../package.json', import.meta.url);\"]);\n"],
    ['src/runtime/runtime-slots.mjs', "import { NAMES } from '../\\x63ommand-catalog.mjs';\n"],
    ['src/runtime/runtime-slots.mjs', "import { NAMES } from '\\u002e\\u002e/command-catalog.mjs';\n"],
    ['src/runtime/runtime-client.mjs', "const u = new URL(`..\\u{2f}..\\u{2f}package.json`, import.meta.url);\n"],
    ['src/runtime/runtime-client.mjs', "import '\\x2e\\x2e';\n"],
    ['src/runtime/runtime-client.mjs', "const p = 'src/workflow-runner.mjs';\n"],
    ['src/runtime/runtime-client.mjs', "import '..';\n"],
    ['src/runtime/runtime-client.mjs', "const p = join(dirname(dirname(fileURLToPath(import.meta.url))), 'workflow-runner.mjs');\n"],
    ['src/runtime/runtime-client.mjs', "const p = join(here, '..', 'x.mjs');\n"],
    ['src/runtime/runtime-client.mjs', "const p = '.' + './x.mjs';\n"],
    ['src/runtime/runtime-client.mjs', "const p = '\\x2e./x.mjs';\n"],
    ['src/runtime/runtime-client.mjs', "const child = \"import {allRuns} from '../workflow-runs.mjs'\";\n"],
  ];
  for (const [file, code] of cases) {
    assert.ok(findInwardViolations(file, code).length > 0, `expected inward violation for ${file}: ${code.trim()}`);
  }
  assert.deepEqual(
    findInwardViolations(
      'src/runtime/runtime-preflight.mjs',
      "// Generated from prompts/cli/runtime-preflight.prompt.md\nimport { cleanText } from './runtime-output.mjs';\nconst ok = !word.startsWith('../') && word !== '..';\nconst pkg = `${head}:package.json`;\n",
    ),
    [],
  );
});

test('SEAM8 (R2-1): host and Runtime share one secret-redaction registry through the seam without touching fallback copy', async t => {
  const { mkdtempSync, rmSync } = await import('node:fs');
  const { tmpdir } = await import('node:os');
  const hostRedaction = await import('../src/secret-redaction.mjs');
  const packageFallback = await import('@promptdriven/runtime-client/secret-redaction.mjs');
  const { createTryGuide: createStandaloneGuide } = await import('@promptdriven/runtime-client/agent-guide.mjs');
  const seam = await import('../src/runtime-seam.mjs');

  const dir = mkdtempSync(join(tmpdir(), 'pdd-r2-1-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));

  const markerBefore = 'zzOpaqueHostBefore987654321';
  const markerAfter = 'zzOpaqueHostAfter987654321';
  const markerFromRuntime = 'zzOpaqueRuntimeToken987654321';
  const markerStandalone = 'zzOpaqueStandalone987654321';

  hostRedaction.rememberSecrets(markerBefore);
  const guide = seam.createTryGuide({
    root: dir,
    env: {},
    model: { entries: [], stories: [] },
    test: {},
    features: [],
    secrets: [],
    ports: {
      readAgentScenarios: () => [],
      buildProjectCard: () => ({ fingerprint: 'fp', sourceFingerprint: 'fp', text: 'Card', productRules: [] }),
    },
  });
  assert.equal(guide.wire({ say: `the agent said ${markerBefore}`, fill: null }).say, 'the agent said [redacted]');

  // Values remembered on the host after guide creation are immediately redacted too.
  hostRedaction.rememberSecrets(markerAfter);
  assert.equal(guide.wire({ say: `later ${markerAfter}`, fill: null }).say, 'later [redacted]');

  // Values remembered by Runtime through the seam reach the host registry.
  await seam.checkRuntimeHealth(
    { env: { PDD_RUNTIME_URL: 'https://runtime.example.test' } },
    {
      gh: () => ({ status: 0, stdout: `${markerFromRuntime}\n`, stderr: '' }),
      fetch: async () => { throw new Error('network disabled'); },
      timeoutMs: 50,
    },
  );
  assert.ok(hostRedaction.knownSecretValues({}).includes(markerFromRuntime));
  assert.equal(hostRedaction.redactSecrets(`echo ${markerFromRuntime}`), 'echo [redacted]');
  assert.equal(guide.wire({ say: `runtime ${markerFromRuntime}`, fill: null }).say, 'runtime [redacted]');

  // Seam calls never populate the standalone fallback Set in src/runtime/secret-redaction.mjs.
  const fallbackKnown = packageFallback.knownSecretValues({});
  assert.ok(!fallbackKnown.includes(markerBefore));
  assert.ok(!fallbackKnown.includes(markerAfter));
  assert.ok(!fallbackKnown.includes(markerFromRuntime));

  // Direct standalone callers without ports.redaction still get the package fallback copy.
  packageFallback.rememberSecrets(markerStandalone);
  const standaloneGuide = createStandaloneGuide({
    root: dir,
    env: {},
    model: { entries: [], stories: [] },
    test: {},
    features: [],
    secrets: [],
    ports: {
      readAgentScenarios: () => [],
      buildProjectCard: () => ({ fingerprint: 'fp', sourceFingerprint: 'fp', text: 'Card', productRules: [] }),
    },
  });
  assert.equal(standaloneGuide.wire({ say: `standalone ${markerStandalone}`, fill: null }).say, 'standalone [redacted]');
});

test('SEAM9 (R2-2): seam preserves legacy port overrides and ignores own undefined port values across added ports', async t => {
  const { execFileSync } = await import('node:child_process');
  const { mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } = await import('node:fs');
  const { tmpdir } = await import('node:os');
  const hostRedaction = await import('../src/secret-redaction.mjs');
  const seam = await import('../src/runtime-seam.mjs');

  const tmp = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-r2-2-')));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));

  // 1. Legacy readEvidenceEligibility override wins on buildProjectCard.
  const dstRoot = join(tmp, 'dst');
  mkdirSync(join(dstRoot, 'prompts'), { recursive: true });
  mkdirSync(join(dstRoot, 'user_stories'), { recursive: true });
  mkdirSync(join(dstRoot, 'tests'), { recursive: true });
  execFileSync('git', ['init', '-q'], { cwd: dstRoot });
  const iface = {
    status: 'draft',
    prose_sha256: '',
    entries: [{
      operation: 'main',
      input_schema: { type: 'object', properties: { argv: { type: 'array', items: { type: 'string' } } }, required: ['argv'], additionalProperties: false },
      result_schema: { type: 'object', properties: { stdout: { type: 'string' } }, required: ['stdout'], additionalProperties: false },
      errors: [],
    }],
    calls: [],
    resources: [],
    limits: { max_steps: 1, max_model_calls: 1 },
  };
  const promptBody = () => `# Tool\n\nEcho.\n\n## Dependencies\n\nNone.\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${JSON.stringify(iface)}\n\`\`\`\n</details>\n`;
  iface.prose_sha256 = seam.proseSha256(promptBody());
  writeFileSync(join(dstRoot, 'prompts/tool.prompt.md'), promptBody());
  writeFileSync(join(dstRoot, 'user_stories/tool.md'), '# Tool\n\nI can echo.\n\n## Acceptance criteria\n\n1. Echo works.\n');
  writeFileSync(
    join(dstRoot, 'tests/tool.json'),
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/tool.md',
      criteria: [{ id: 'AC1', text: 'Echo works.' }],
      initial_world: {},
      steps: [{ step_id: 's1', entry_path: 'prompts/tool.prompt.md', operation: 'main', input: { argv: [] }, checks: [{ criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'ok' }] }],
    }, null, 2) + '\n',
  );
  execFileSync('git', ['add', '.'], { cwd: dstRoot });
  const stateDir = join(tmp, 'state');
  const batchDir = join(stateDir, 'batches', '20261201-080000-abcd');
  mkdirSync(batchDir, { recursive: true });
  writeFileSync(join(batchDir, 'summary.json'), JSON.stringify({ repo: realpathSync(dstRoot), summary_line: '1 passed', rows: [{ story: 'user_stories/tool.md', state: 'passed' }] }));
  writeFileSync(join(batchDir, 'batch.json'), JSON.stringify({ rows: [{ test: 'tests/tool.json' }], source_sha256: 'a'.repeat(64), created_at: new Date().toISOString() }));
  let legacyEligibilityCalls = 0;
  const card = seam.buildProjectCard({
    root: dstRoot,
    env: { PDD_STATE_DIR: stateDir },
    evidenceEligibility: undefined,
    readEvidenceEligibility: () => {
      legacyEligibilityCalls += 1;
      return { state: 'eligible', reason: null };
    },
  });
  assert.equal(legacyEligibilityCalls, 1);
  assert.equal(typeof card.text, 'string');

  // 2. Legacy readEvidenceEligibility & redactSecrets overrides win on createTryGuide.
  let guideLegacyCalls = 0;
  const customGuide = seam.createTryGuide({
    root: dstRoot,
    env: {},
    model: { entries: [], stories: [] },
    test: { path: 'tests/tool.json' },
    features: [],
    secrets: [],
    ports: {
      evidenceEligibility: undefined,
      readEvidenceEligibility: () => {
        guideLegacyCalls += 1;
        return { state: 'eligible', reason: null };
      },
      redaction: undefined,
      redactSecrets: text => String(text).replaceAll('CUSTOM_SECRET_TOKEN', '[custom-redacted]'),
    },
  });
  assert.equal(customGuide.wire({ say: 'hi CUSTOM_SECRET_TOKEN', fill: null }).say, 'hi [custom-redacted]');

  // 3. Own undefined port values never erase seam defaults (SVG --lint --local --json warning + headerPrompts + product + jobs + redaction).
  const svgRepo = join(tmp, 'svg-repo');
  mkdirSync(join(svgRepo, 'prompts/views'), { recursive: true });
  mkdirSync(join(svgRepo, 'user_stories'), { recursive: true });
  mkdirSync(join(svgRepo, 'tests'), { recursive: true });
  mkdirSync(join(svgRepo, 'src'), { recursive: true });
  execFileSync('git', ['init', '-q'], { cwd: svgRepo });
  writeFileSync(join(svgRepo, 'prompts/views/card.ui.svg'), '<svg viewBox="0 0 0 40"><text>Visible</text></svg>\n');
  writeFileSync(join(svgRepo, 'prompts/card.prompt.md'), '# Card\n\n![Card](views/card.ui.svg)\n\nRender the card.\n\n## Dependencies\n\nNone.\n');
  writeFileSync(join(svgRepo, 'src/card.mjs'), '// Generated from prompts/card.prompt.md\nexport const card = 1;\n');
  writeFileSync(join(svgRepo, 'user_stories/card.md'), '# Card\n\nI can view card.\n\n## Acceptance criteria\n\n1. Card renders.\n');
  writeFileSync(
    join(svgRepo, 'tests/card.json'),
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/card.md',
      criteria: [{ id: 'AC1', text: 'Card renders.' }],
      initial_world: {},
      steps: [{ step_id: 's1', entry_path: 'prompts/card.prompt.md', operation: 'render', input: {}, checks: [{ criterion_id: 'AC1', target: 'result', path: '/ok', op: 'equals', value: true }] }],
    }, null, 2) + '\n',
  );
  execFileSync('git', ['add', '.'], { cwd: svgRepo });
  execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', 'commit', '-q', '-m', 'init'], { cwd: svgRepo });
  writeFileSync(join(svgRepo, 'src/card.mjs'), '// Generated from prompts/card.prompt.md\nexport const card = 2;\n');

  let outJson = '';
  let errText = '';
  const checkCode = await seam.runCheck(
    { cwd: svgRepo, words: [], options: { '--lint': true, '--local': true, '--json': true }, client: { version: undefined } },
    {
      stdout: { write: chunk => { outJson += chunk; } },
      stderr: { write: chunk => { errText += chunk; } },
      gh: () => { throw new Error('gh forbidden in --local'); },
      fetch: async () => { throw new Error('fetch forbidden in --local'); },
      lintSvgLayouts: undefined,
      headerPrompts: undefined,
      evidenceEligibility: undefined,
      readEvidenceEligibility: undefined,
      allRuns: undefined,
      assessNativeEvidence: undefined,
      usableResult: undefined,
      resultLines: undefined,
      compareScreen: undefined,
      formatScreenComparison: undefined,
      redaction: undefined,
      rememberSecrets: undefined,
      redactSecrets: undefined,
    },
  );
  assert.equal(checkCode, 0, errText);
  const parsedCheck = JSON.parse(outJson);
  assert.ok(
    Array.isArray(parsedCheck.warnings) && parsedCheck.warnings.some(w => w.includes('viewBox')),
    `expected SVG Visible warning with lintSvgLayouts: undefined, got: ${JSON.stringify(parsedCheck.warnings)}`,
  );

  // buildCheckPlan with { headerPrompts: undefined } still classifies changed code via Generated-from header (not conservative fallback).
  const foundSvg = seam.findTests({ root: svgRepo });
  const plan = seam.buildCheckPlan(
    {
      root: svgRepo,
      found: foundSvg,
      selected: foundSvg.tests,
      rows: [{ test: 'tests/card.json', state: 'refused', steps: [] }],
      full: true,
      base: 'HEAD',
    },
    { headerPrompts: undefined },
  );
  assert.equal(plan.stories[0]?.role, 'target');
  assert.deepEqual(plan.stories[0]?.affected_paths, ['src/card.mjs']);

  // runJobs with { client: { commands: undefined } } keeps default command catalog names.
  let jobsOut = '';
  const jobsCode = await seam.runJobs(
    { cwd: svgRepo, words: [], options: {}, client: { commands: undefined } },
    { env: { HOME: tmp, PDD_STATE_DIR: join(tmp, 'state') }, stdout: { write: c => { jobsOut += c; } }, stderr: { write() {} } },
  );
  assert.equal(jobsCode, 0);
  assert.ok(jobsOut.trim().length > 0);

  // composeProductTry with own undefined product parser ports keeps host product.mjs defaults.
  assert.throws(
    () => seam.composeProductTry(
      { root: svgRepo, found: foundSvg, words: [], options: { '--product': true } },
      { parseProductDocuments: undefined, parseProductWorldWriters: undefined },
    ),
    error => !(error instanceof TypeError),
  );

  // createAgentBridge honors nested agents.{loadDefinitions,list,ask} alias and ignores undefined seamPorts.
  let nestedLoadCalled = 0;
  await assert.rejects(
    () => seam.createAgentBridge(
      {
        root: dstRoot,
        ports: {
          env: {},
          stderr: { write() {} },
          agents: {
            loadDefinitions: () => {
              nestedLoadCalled += 1;
              return [];
            },
          },
        },
      },
      { path: 'tests/tool.json' },
      'try-1',
      {},
      'https://runtime.example.test/s/abc/',
      {
        loadAgentDefinitions: undefined,
        discoverAgents: undefined,
        askAgent: undefined,
        evidenceEligibility: undefined,
        readEvidenceEligibility: undefined,
        redaction: undefined,
      },
    ),
    /No agents are configured/,
  );
  assert.equal(nestedLoadCalled, 1);

  // createTryGuide with own undefined redaction still redacts host-remembered secrets.
  const undefMarker = 'zzOpaqueUndefPort987654321';
  hostRedaction.rememberSecrets(undefMarker);
  const undefGuide = seam.createTryGuide({
    root: dstRoot,
    env: {},
    model: { entries: [], stories: [] },
    test: {},
    features: [],
    secrets: [],
    ports: {
      redaction: undefined,
      redactSecrets: undefined,
      evidenceEligibility: undefined,
      readEvidenceEligibility: undefined,
      readAgentScenarios: () => [],
      buildProjectCard: () => ({ fingerprint: 'fp', sourceFingerprint: 'fp', text: 'Card', productRules: [] }),
    },
  });
  assert.equal(undefGuide.wire({ say: `v=${undefMarker}`, fill: null }).say, 'v=[redacted]');
});

test('SEAM10 (R2-4): workflow base SHA is observed inside runBatch after discovery/cache/preflight and honors explicit workflow or workflowBaseSha', async t => {
  const { execFileSync } = await import('node:child_process');
  const { mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } = await import('node:fs');
  const { tmpdir } = await import('node:os');
  const seam = await import('../src/runtime-seam.mjs');

  const tmp = mkdtempSync(join(tmpdir(), 'pdd-r2-4-'));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));

  const repo = join(tmp, 'repo');
  const home = join(tmp, 'home');
  const stateDir = join(home, '.local/state/pdd');
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });
  mkdirSync(stateDir, { recursive: true });
  execFileSync('git', ['init', '-q'], { cwd: repo });

  const makePrompt = (title, bodyText) => {
    const input = { type: 'object', properties: { argv: { type: 'array', items: { type: 'string' } } }, required: ['argv'], additionalProperties: false };
    const result = { type: 'object', properties: { stdout: { type: 'string' }, stderr: { type: 'string' }, exit_code: { type: 'integer' } }, required: ['stdout', 'stderr', 'exit_code'], additionalProperties: false };
    const iface = {
      status: 'draft',
      prose_sha256: '',
      entries: [{
        operation: 'main',
        input_schema: input,
        result_schema: result,
        errors: [],
      }],
      calls: [],
      resources: [],
      limits: { max_steps: 1, max_model_calls: 1 },
      conventions: ['input_schema', 'result_schema'].map(key => ({ path: `/entries/0/${key}`, convention: 'cli' })),
    };
    const render = () => `# ${title}\n\n${bodyText}\n\n## Dependencies\n\nNone.\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${JSON.stringify(iface)}\n\`\`\`\n</details>\n`;
    iface.prose_sha256 = seam.proseSha256(render());
    return render();
  };

  for (const name of ['one', 'two']) {
    writeFileSync(join(repo, `prompts/${name}.prompt.md`), makePrompt(name, `Behavior v1 for ${name}.`));
    writeFileSync(join(repo, `user_stories/${name}.md`), `# ${name}\n\nI can run ${name}.\n\n## Acceptance criteria\n\n1. ${name} works.\n`);
    writeFileSync(
      join(repo, `tests/${name}.json`),
      JSON.stringify({
        schema_version: 'prompt-runtime.program-scenario.v1',
        story_path: `user_stories/${name}.md`,
        criteria: [{ id: 'AC1', text: `${name} works.` }],
        initial_world: {},
        simulation: {},
        context: [],
        steps: [{ step_id: 's1', entry_path: `prompts/${name}.prompt.md`, operation: 'main', input: { argv: ['hi'] }, checks: [{ criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'hi\n' }] }],
      }, null, 2) + '\n',
    );
  }
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', 'commit', '-q', '-m', 'commit A'], { cwd: repo });
  const shaA = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: repo, encoding: 'utf8' }).trim();

  // Commit B modifies two.prompt.md; uncommitted edit modifies one.prompt.md after B.
  writeFileSync(join(repo, 'prompts/two.prompt.md'), makePrompt('two', 'Behavior v2 for two.'));
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', 'commit', '-q', '-m', 'commit B'], { cwd: repo });
  const shaB = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: repo, encoding: 'utf8' }).trim();
  writeFileSync(join(repo, 'prompts/one.prompt.md'), makePrompt('one', 'Behavior v2 uncommitted for one.'));

  const realRepo = realpathSync(repo);
  const commonDir = realpathSync(execFileSync('git', ['rev-parse', '--path-format=absolute', '--git-common-dir'], { cwd: repo, encoding: 'utf8' }).trim());
  const runDir = join(commonDir, 'pdd/runs/1');
  mkdirSync(runDir, { recursive: true });
  const writeRunBase = baseSha => {
    writeFileSync(
      join(runDir, 'status.json'),
      JSON.stringify({
        v: 1,
        number: 1,
        runId: 'run-r2-4',
        repo: 'example/repo',
        workflow: 'feature',
        state: 'active',
        root: realRepo,
        commonDir,
        runDir,
        baseSha,
        startedAt: '2026-11-11T00:00:00Z',
        updatedAt: '2026-11-11T00:00:00Z',
      }, null, 2) + '\n',
    );
  };
  writeFileSync(
    join(stateDir, 'runs.json'),
    JSON.stringify({
      version: 1,
      runs: [{ repo: 'example/repo', number: 1, workflow: 'feature', state: 'active', runDir, root: realRepo, updatedAt: '2026-11-11T00:00:00Z' }],
    }, null, 2) + '\n',
  );

  // 1. Race check: status.json starts at shaA before runCheck entry, and updates to shaB after discovery/cache-open (before preflight and buildCheckPlan).
  writeRunBase(shaA);
  let mutatedDuringStartup = false;
  let stderrRace = '';
  const raceCode = await seam.runCheck(
    { cwd: repo, words: [], options: { '--cache-clear': true, '--verbose': true }, cache: true },
    {
      env: { HOME: home, PDD_STATE_DIR: stateDir, PDD_RUNTIME_URL: 'https://runtime.example.test' },
      stdout: { write() {} },
      stderr: {
        write: c => {
          stderrRace += c;
          if (!mutatedDuringStartup && String(c).includes('pdd: test cache')) {
            mutatedDuringStartup = true;
            writeRunBase(shaB);
          }
        },
      },
      gh: () => ({ status: 1, stdout: '', stderr: '' }),
      fetch: async () => { throw new Error('network disabled'); },
    },
  );
  assert.equal(raceCode, 5, stderrRace);
  assert.equal(mutatedDuringStartup, true);
  assert.match(stderrRace, /target: user_stories\/one\.md/);
  assert.match(stderrRace, /baseline: user_stories\/two\.md/);

  // 2. Explicit input.workflow snapshot wins even when on-disk run points to shaB.
  let stderrExplicitWorkflow = '';
  const explicitWorkflowCode = await seam.runCheck(
    { cwd: repo, words: [], options: { '--verbose': true }, workflow: { base_sha: shaA } },
    {
      env: { HOME: home, PDD_STATE_DIR: stateDir, PDD_RUNTIME_URL: 'https://runtime.example.test' },
      stdout: { write() {} },
      stderr: { write: c => { stderrExplicitWorkflow += c; } },
      gh: () => ({ status: 1, stdout: '', stderr: '' }),
      fetch: async () => { throw new Error('network disabled'); },
    },
  );
  assert.equal(explicitWorkflowCode, 5);
  assert.match(stderrExplicitWorkflow, /target: user_stories\/one\.md/);
  assert.match(stderrExplicitWorkflow, /target: user_stories\/two\.md/);

  // 3. Explicit ports.workflowBaseSha (string and function) overrides default lookup.
  let stderrPortString = '';
  await seam.runCheck(
    { cwd: repo, words: [], options: { '--verbose': true } },
    {
      env: { HOME: home, PDD_STATE_DIR: stateDir, PDD_RUNTIME_URL: 'https://runtime.example.test' },
      stdout: { write() {} },
      stderr: { write: c => { stderrPortString += c; } },
      workflowBaseSha: shaA,
      gh: () => ({ status: 1, stdout: '', stderr: '' }),
      fetch: async () => { throw new Error('network disabled'); },
    },
  );
  assert.match(stderrPortString, /target: user_stories\/two\.md/);

  // 4. Conflicting-mode usage error (--read + --retry) and --local do not invoke workflowBaseSha / allRuns.
  let earlyReads = 0;
  const bogusCode = await seam.runCheck(
    { cwd: repo, words: ['batch-1'], options: { '--read': true, '--retry': true } },
    {
      env: { HOME: home, PDD_STATE_DIR: stateDir },
      stdout: { write() {} },
      stderr: { write() {} },
      allRuns: () => { earlyReads += 1; return []; },
    },
  );
  assert.equal(bogusCode, 2);
  assert.equal(earlyReads, 0);

  await seam.runCheck(
    { cwd: repo, words: [], options: { '--local': true } },
    {
      env: { HOME: home, PDD_STATE_DIR: stateDir },
      stdout: { write() {} },
      stderr: { write() {} },
      allRuns: () => { earlyReads += 1; return []; },
    },
  );
  assert.equal(earlyReads, 0);
});

test('SEAM11 (M2-2): @promptdriven/runtime-client has no hardcoded client version literal; seam supplies package.json version and direct callers get null', async t => {
  const seam = await import('../src/runtime-seam.mjs');
  const directClient = await import('@promptdriven/runtime-client/runtime-client.mjs');
  const { harbor, fakeRuntime, portsFor } = await import('./helpers/runtime-fake.mjs');

  for (const rel of walk('node_modules/@promptdriven/runtime-client/src/runtime')) {
    const src = readFileSync(join(root, rel), 'utf8');
    assert.ok(!src.includes('DEFAULT_CLIENT_VERSION'), `${rel} must not define DEFAULT_CLIENT_VERSION`);
    if (!rel.endsWith('/try-mcp.mjs')) {
      assert.ok(!/['"`]0\.1\.\d+['"`]/.test(src), `${rel} must not contain a hardcoded 0.1.x version literal`);
    }
  }

  const pkgVersion = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8')).version;
  const setup = harbor(t);
  const fake = await fakeRuntime(t, (entry, f) => f.normal(entry));

  const seenSeam = [];
  const seamPorts = portsFor(
    { HOME: setup.home, PDD_STATE_DIR: setup.state, PDD_RUNTIME_URL: fake.origin },
    {
      cacheHash: bytes => {
        try {
          const parsed = JSON.parse(Buffer.from(bytes).toString('utf8'));
          if (Object.hasOwn(parsed, 'pdd_version')) seenSeam.push(parsed.pdd_version);
        } catch { /* non-fingerprint hash */ }
        return seam.sha256(bytes);
      },
    },
  ).ports;
  const seamCode = await seam.runCheck({ cwd: setup.repo, words: ['place-order'], options: {}, cache: true }, seamPorts);
  assert.equal(seamCode, 0, seamPorts.stderr.text);
  assert.ok(seenSeam.length > 0 && seenSeam.every(v => v === pkgVersion), `expected seam pdd_version=${pkgVersion}, got ${JSON.stringify(seenSeam)}`);

  const seenDirect = [];
  const hostSelection = await import('../src/test-selection.mjs');
  const hostExit = await import('../src/runtime-exit.mjs');
  const directPorts = portsFor(
    { HOME: setup.home, PDD_STATE_DIR: setup.state, PDD_RUNTIME_URL: fake.origin },
    {
      ...hostSelection,
      noTestsMessage: hostSelection.NO_TESTS,
      exitFor: hostExit.exitFor,
      exitCodeFor: hostExit.exitCodeFor,
      cacheHash: bytes => {
        try {
          const parsed = JSON.parse(Buffer.from(bytes).toString('utf8'));
          if (Object.hasOwn(parsed, 'pdd_version')) seenDirect.push(parsed.pdd_version);
        } catch { /* non-fingerprint hash */ }
        return seam.sha256(bytes);
      },
    },
  ).ports;
  const directCode = await directClient.runCheck({ cwd: setup.repo, words: ['place-order'], options: {}, cache: true }, directPorts);
  assert.equal(directCode, 0, directPorts.stderr.text);
  assert.ok(seenDirect.length > 0 && seenDirect.every(v => v === null), `expected direct pdd_version=null, got ${JSON.stringify(seenDirect)}`);
});

test('SEAM12 (MERGE-1): runtime-seam prompt keeps current prose hash and direct buildCheckPlan parses Generated-from headers without ports.headerPrompts', async t => {
  const { execFileSync } = await import('node:child_process');
  const { mkdirSync, mkdtempSync, rmSync, unlinkSync, writeFileSync } = await import('node:fs');
  const { tmpdir } = await import('node:os');
  const { buildCheckPlan } = await import('@promptdriven/runtime-client/runtime-check-plan.mjs');
  const { findTests: rawFindTests, interfaceBlocks, proseSha256 } = await import('@promptdriven/runtime-client/runtime-preflight.mjs');
  const selectionPorts = await import('../src/test-selection.mjs');

  assert.equal(existsSync(join(root, 'prompts/cli/runtime-check-plan.prompt.md')), false);
  const promptText = readFileSync(join(root, 'prompts/cli/runtime-seam.prompt.md'), 'utf8');
  const blocks = interfaceBlocks(promptText);
  assert.equal(blocks.length, 1);
  const iface = JSON.parse(blocks[0][1]);
  assert.ok(['draft', 'approved'].includes(iface.status));
  assert.equal(iface.prose_sha256, proseSha256(promptText));

  const tmp = mkdtempSync(join(tmpdir(), 'pdd-merge1-'));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));
  const repo = join(tmp, 'repo');
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });
  mkdirSync(join(repo, 'src'), { recursive: true });
  execFileSync('git', ['init', '-q'], { cwd: repo });

  for (const name of ['alpha', 'beta']) {
    const entryIface = {
      status: 'draft',
      prose_sha256: '',
      entries: [{
        operation: 'run',
        input_schema: { type: 'object', properties: { x: { type: 'number' } }, required: ['x'], additionalProperties: false },
        result_schema: { type: 'object', properties: { y: { type: 'number' } }, required: ['y'], additionalProperties: false },
        errors: [],
      }],
      calls: [],
      resources: [],
      limits: { max_steps: 1, max_model_calls: 1 },
    };
    const body = () => `# ${name}\n\nCompute ${name}.\n\n## Dependencies\n\nNone.\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${JSON.stringify(entryIface)}\n\`\`\`\n</details>\n`;
    entryIface.prose_sha256 = proseSha256(body());
    writeFileSync(join(repo, `prompts/${name}.prompt.md`), body());
    writeFileSync(join(repo, `src/${name}.mjs`), `// Generated from prompts/${name}.prompt.md\nexport const ${name} = x => ({ y: x });\n`);
    writeFileSync(join(repo, `user_stories/${name}.md`), `# ${name}\n\nI can run ${name}.\n\n## Acceptance criteria\n\n1. ${name} works.\n`);
    writeFileSync(
      join(repo, `tests/${name}.json`),
      JSON.stringify({
        schema_version: 'prompt-runtime.program-scenario.v1',
        story_path: `user_stories/${name}.md`,
        criteria: [{ id: 'AC1', text: `${name} works.` }],
        initial_world: {},
        steps: [{ step_id: 's1', entry_path: `prompts/${name}.prompt.md`, operation: 'run', input: { x: 1 }, checks: [{ criterion_id: 'AC1', target: 'result', path: '/y', op: 'equals', value: 1 }] }],
      }, null, 2) + '\n',
    );
  }
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', 'commit', '-q', '-m', 'base'], { cwd: repo });

  // Modify only src/alpha.mjs and call buildCheckPlan directly WITHOUT ports.headerPrompts.
  writeFileSync(join(repo, 'src/alpha.mjs'), '// Generated from prompts/alpha.prompt.md\nexport const alpha = x => ({ y: x + 1 });\n');
  const found = rawFindTests({ root: repo }, selectionPorts);
  const rows = found.tests.map(test => ({ test: test.path, state: 'passed', steps: [] }));
  const planEdited = buildCheckPlan({ root: repo, found, selected: found.tests, rows, full: true, base: 'HEAD' }, selectionPorts);
  const alphaStory = planEdited.stories.find(s => s.story_path === 'user_stories/alpha.md');
  const betaStory = planEdited.stories.find(s => s.story_path === 'user_stories/beta.md');
  assert.equal(alphaStory?.role, 'target');
  assert.deepEqual(alphaStory?.affected_paths, ['src/alpha.mjs']);
  assert.equal(betaStory?.role, 'baseline');

  // Delete src/beta.mjs while src/alpha.mjs is edited: deleted implementation reads base Generated-from header.
  unlinkSync(join(repo, 'src/beta.mjs'));
  const planDeleted = buildCheckPlan({ root: repo, found, selected: found.tests, rows, full: true, base: 'HEAD' }, selectionPorts);
  const betaDeleted = planDeleted.stories.find(s => s.story_path === 'user_stories/beta.md');
  assert.equal(betaDeleted?.role, 'target');
  assert.deepEqual(betaDeleted?.affected_paths, ['src/beta.mjs']);
});

test('SEAM13 (WEAKER DEFAULTS): agent-project has no localEvidenceEligibility fallback, and unbound host ports fail loudly', async t => {
  const { execFileSync } = await import('node:child_process');
  const { mkdirSync, mkdtempSync, rmSync, writeFileSync } = await import('node:fs');
  const { tmpdir } = await import('node:os');
  const seam = await import('../src/runtime-seam.mjs');
  const directProject = await import('@promptdriven/runtime-client/agent-project.mjs');
  const directComposition = await import('@promptdriven/runtime-client/product-composition.mjs');
  const directClient = await import('@promptdriven/runtime-client/runtime-client.mjs');
  const directPreflight = await import('@promptdriven/runtime-client/runtime-preflight.mjs');
  const hostSelection = await import('../src/test-selection.mjs');
  const hostExit = await import('../src/runtime-exit.mjs');
  const baseCutPorts = {
    ...hostSelection,
    noTestsMessage: hostSelection.NO_TESTS,
    exitFor: hostExit.exitFor,
    exitCodeFor: hostExit.exitCodeFor,
  };
  const { harbor, fakeRuntime, portsFor } = await import('./helpers/runtime-fake.mjs');

  const agentProjectSrc = readFileSync(join(root, 'node_modules/@promptdriven/runtime-client/src/runtime/agent-project.mjs'), 'utf8');
  assert.ok(!agentProjectSrc.includes('localEvidenceEligibility'), 'agent-project.mjs must not keep localEvidenceEligibility');

  const setup = harbor(t);
  const fake = await fakeRuntime(t, (entry, f) => f.normal(entry));
  const env = { HOME: setup.home, PDD_STATE_DIR: setup.state, PDD_RUNTIME_URL: fake.origin };
  const checkCode = await seam.runCheck({ cwd: setup.repo, words: ['place-order'], options: {} }, portsFor(env).ports);
  assert.equal(checkCode, 0);

  // Direct buildProjectCard without evidenceEligibility reports unavailable (latestCheck: null), while seam binds workflow eligibility.
  const directCard = directProject.buildProjectCard({ root: setup.repo, env, story: 'place-order' });
  assert.equal(directCard.latestCheck, null);
  const seamCard = seam.buildProjectCard({ root: setup.repo, env, story: 'place-order' });
  assert.notEqual(seamCard.latestCheck, null);

  // Direct preflight/client calls without M3 selection or exit ports fail loudly with unbound-port Errors.
  assert.throws(
    () => directPreflight.findTests({ root: setup.repo }),
    err => hasControlledDiagnostic(err),
  );
  await assert.rejects(
    () => directClient.runCheck({ cwd: setup.repo, words: ['place-order'], options: {} }, portsFor(env).ports),
    err => hasControlledDiagnostic(err),
  );
  await assert.rejects(
    () => directClient.runCheck({ cwd: setup.repo, words: ['place-order'], options: {} }, { ...portsFor(env).ports, ...hostSelection, noTestsMessage: hostSelection.NO_TESTS }),
    err => hasControlledDiagnostic(err),
  );

  // Direct composeProductTry without product parser ports throws an unbound-port Error, not invalid-product-map or TypeError.
  assert.throws(
    () => directComposition.composeProductTry({ root: '/project' }, {}),
    err => hasControlledDiagnostic(err) && err.code !== 'invalid-product-map',
  );

  // Direct runCheck --screen without compareScreen throws an unbound-port Error instead of masking as browser failure.
  await assert.rejects(
    () => directClient.runCheck(
      { cwd: setup.repo, words: [], options: { '--screen': 'https://example.test', '--drawing': 'prompts/x.ui.svg' } },
      { env, stdout: { write() {} }, stderr: { write() {} } },
    ),
    err => hasControlledDiagnostic(err),
  );

  // Direct runCheck --lint on a native-only Story without native assessment ports throws an unbound-port Error.
  const tmp = mkdtempSync(join(tmpdir(), 'pdd-native-unbound-'));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));
  const nativeRepo = join(tmp, 'repo');
  mkdirSync(join(nativeRepo, 'prompts'), { recursive: true });
  mkdirSync(join(nativeRepo, 'user_stories'), { recursive: true });
  execFileSync('git', ['init', '-q'], { cwd: nativeRepo });
  const nativeIface = { kind: 'native-only', status: 'draft', prose_sha256: '', reason: 'Native process boundary.' };
  const nativeBody = () => `# Native\n\nRun natively.\n\n## Dependencies\n\nNone.\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${JSON.stringify(nativeIface)}\n\`\`\`\n</details>\n`;
  nativeIface.prose_sha256 = seam.proseSha256(nativeBody());
  writeFileSync(join(nativeRepo, 'prompts/native.prompt.md'), nativeBody());
  writeFileSync(
    join(nativeRepo, 'user_stories/native-story.md'),
    '# Native Story\n\nI can run natively.\n\n## Acceptance criteria\n\n1. Works.\n\n## Native validation\n\n[Native profile](../prompts/native.prompt.md#native-validation-profile-native-prof)\n',
  );
  execFileSync('git', ['add', '.'], { cwd: nativeRepo });

  await assert.rejects(
    () => directClient.runCheck(
      { cwd: nativeRepo, words: ['native-story'], options: { '--lint': true } },
      { ...baseCutPorts, env: { HOME: join(tmp, 'home'), PDD_STATE_DIR: join(tmp, 'state') }, stdout: { write() {} }, stderr: { write() {} } },
    ),
    err => hasControlledDiagnostic(err),
  );
  // Even if assessNativeEvidence/usableResult/resultLines are supplied, missing allRuns also throws loudly instead of silently using [].
  await assert.rejects(
    () => directClient.runCheck(
      { cwd: nativeRepo, words: ['native-story'], options: { '--lint': true } },
      {
        ...baseCutPorts,
        env: { HOME: join(tmp, 'home'), PDD_STATE_DIR: join(tmp, 'state') },
        stdout: { write() {} },
        stderr: { write() {} },
        assessNativeEvidence: async () => ({ criteria: [], sourceState: 'current', identity: { stage: 'pr2' }, limits: [] }),
        usableResult: () => true,
        resultLines: () => [],
      },
    ),
    err => hasControlledDiagnostic(err),
  );

  // S1: Direct --lint and --lint --local without lintSvgLayouts throw an unbound-port Error instead of silently returning [].
  await assert.rejects(
    () => directClient.runCheck(
      { cwd: setup.repo, words: ['place-order'], options: { '--lint': true } },
      { ...portsFor(env).ports, ...baseCutPorts },
    ),
    err => hasControlledDiagnostic(err),
  );
  await assert.rejects(
    () => directClient.runCheck(
      { cwd: setup.repo, words: ['place-order'], options: { '--lint': true, '--local': true } },
      { ...portsFor(env).ports, ...baseCutPorts },
    ),
    err => hasControlledDiagnostic(err),
  );

  // S1: Direct connected runTry without loadAgentDefinitions throws an unbound-port Error instead of claiming no agents are configured.
  await assert.rejects(
    () => directClient.runTry(
      { cwd: setup.repo, words: ['place-order'], options: { '--agent': 'codex' } },
      { ...portsFor(env).ports, ...baseCutPorts, agentBridge: undefined },
    ),
    err => hasControlledDiagnostic(err),
  );

  // S1: Direct createAgentBridge without loadAgentDefinitions, discoverAgents or askAgent throws an unbound-port Error before network.
  const directAgentChat = await import('@promptdriven/runtime-client/agent-chat.mjs');
  const directAgentAsk = await import('@promptdriven/runtime-client/agent-ask.mjs');
  await assert.rejects(
    () => directAgentAsk.askAgent({ agent: 'codex', entries: [] }),
    err => hasControlledDiagnostic(err) && err.unboundPort === true,
  );
  let chatNetworkCalls = 0;
  const makeChatContext = (extraPorts = {}, preDefinitions = undefined) => ({
    root: setup.repo,
    origin: 'https://runtime.example',
    identity: { token: 'gho_test' },
    secrets: ['gho_test'],
    agentDefinitions: preDefinitions,
    store: { repo: () => ({}), saveRepo() {} },
    ports: { env, now: Date.now, randomUUID: () => '11111111-1111-4111-8111-111111111111', sleep: async () => {}, stdout: { write() {} }, stderr: { write() {} }, ...extraPorts },
    runtime: { send: async () => { chatNetworkCalls += 1; return { status: 404, json: {} }; } },
  });
  await assert.rejects(
    () => directAgentChat.createAgentBridge(makeChatContext(), { path: 'tests/place-order.json' }, '11111111-1111-4111-8111-111111111111', {}, 'https://runtime.example/s/abc/'),
    err => hasControlledDiagnostic(err),
  );
  await assert.rejects(
    () => directAgentChat.createAgentBridge(
      makeChatContext({}, [{ id: 'codex', name: 'Codex', kind: 'codex', command: 'codex', env: {} }]),
      { path: 'tests/place-order.json' },
      '11111111-1111-4111-8111-111111111111',
      {},
      'https://runtime.example/s/abc/',
    ),
    err => hasControlledDiagnostic(err),
  );
  assert.equal(chatNetworkCalls, 0, 'unbound agent chat ports must fail before network access');
  // Section 4.2 agents.{list,run} port binds askAgent cleanly without askAgent override.
  const bridgeFromRunPort = await directAgentChat.createAgentBridge(
    makeChatContext(
      { agents: { list: async () => [], run: async () => ({ code: 0, stdout: '{}', stderr: '' }) } },
      [{ id: 'codex', name: 'Codex', kind: 'codex', command: 'codex', env: {} }],
    ),
    { path: 'tests/place-order.json' },
    '11111111-1111-4111-8111-111111111111',
    {},
    'https://runtime.example/s/abc/',
  );
  assert.equal(bridgeFromRunPort, null);
  assert.equal(chatNetworkCalls, 1);

  // S1 (critical): Direct interactive runTry receiving a pending Try-page approval without promptPath/askApproval
  // throws an unbound-port Error and NEVER records or posts a fake 'declined' decision to the Runtime.
  const { Readable } = await import('node:stream');
  const { existsSync } = await import('node:fs');
  const approvalTrySetup = harbor(t);
  const approvalPosts = [];
  const approvalFake = await fakeRuntime(t, (entry, f) => {
    if (entry.command === 'lint') return { status: 200, json: f.lint(entry.request.requestId) };
    if (entry.command === 'try') return { status: 200, json: f.tryJob(entry.request.requestId) };
    if (entry.method === 'GET' && entry.url.endsWith('/tests')) return { status: 200, json: { tests: [] } };
    if (entry.method === 'GET' && entry.url.endsWith('/approvals')) {
      return {
        status: 200,
        json: {
          approvals: [{
            id: 'req-pending-1',
            prompt_path: 'prompts/place_order.prompt.md',
            prose_sha256: 'a'.repeat(64),
            requested_at: '2026-11-11T00:00:00Z',
            state: 'pending',
          }],
        },
      };
    }
    if (entry.method === 'POST' && entry.url.includes('/approvals/')) {
      approvalPosts.push(entry);
      return { status: 200, json: { ok: true } };
    }
    return { status: 404, json: {} };
  });
  const approvalPorts = portsFor(
    { HOME: approvalTrySetup.home, PDD_STATE_DIR: approvalTrySetup.state, PDD_RUNTIME_URL: approvalFake.origin },
    {
      ...baseCutPorts,
      interactive: true,
      agentBridge: false,
      openUrl: async () => true,
      stdin: Readable.from(['y\n']),
      lintSvgLayouts: () => [],
    },
  ).ports;
  await assert.rejects(
    () => directClient.runTry({ cwd: approvalTrySetup.repo, words: ['place-order'], options: { '--no-open': true } }, approvalPorts),
    err => hasControlledDiagnostic(err),
  );
  assert.equal(approvalPosts.length, 0, 'unbound Try approval ports must never POST a fake decline to the Runtime');
  const triesDir = join(approvalTrySetup.state, 'tries');
  if (existsSync(triesDir)) {
    const { readdirSync } = await import('node:fs');
    const approvalFiles = readdirSync(triesDir).filter(f => f.endsWith('.approvals.json'));
    assert.deepEqual(approvalFiles, [], 'unbound Try approval ports must not write declined state to .approvals.json');
  }
});

test('SEAM13b (#3537): seam.runTry binds compatibility promptPath/askApproval stubs so bundled runtime-client@1.1.1 never throws unboundPortError', async t => {
  const { Readable } = await import('node:stream');
  const { harbor, fakeRuntime, portsFor } = await import('./helpers/runtime-fake.mjs');
  const seam = await import('../src/runtime-seam.mjs');
  const setup = harbor(t);
  const promptFile = join(setup.repo, 'prompts/place_order.prompt.md');
  const promptBefore = readFileSync(promptFile, 'utf8');
  const approvalPosts = [];
  let pollCount = 0;
  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.command === 'lint') return { status: 200, json: f.lint(entry.request.requestId) };
    if (entry.command === 'try') return { status: 200, json: f.tryJob(entry.request.requestId) };
    if (entry.method === 'GET' && entry.url.endsWith('/tests')) return { status: 200, json: { tests: [] } };
    if (entry.method === 'GET' && entry.url.endsWith('/approvals')) {
      pollCount += 1;
      if (pollCount > 1) return { status: 410, json: { error: { code: 'ended', message: 'Try ended' } } };
      return {
        status: 200,
        json: {
          approvals: [
            {
              id: 'req-compat-1',
              prompt_path: 'prompts/place_order.prompt.md',
              prose_sha256: 'a'.repeat(64),
              requested_at: '2026-11-23T00:00:00Z',
              state: 'pending',
            },
            {
              id: 'req-compat-escape',
              prompt_path: '../etc/passwd',
              prose_sha256: 'b'.repeat(64),
              requested_at: '2026-11-23T00:00:00Z',
              state: 'pending',
            },
            {
              id: 'req-compat-drive',
              prompt_path: 'C:/Windows/evil.prompt.md',
              prose_sha256: 'c'.repeat(64),
              requested_at: '2026-11-23T00:00:00Z',
              state: 'pending',
            },
          ],
        },
      };
    }
    if (entry.method === 'POST' && entry.url.includes('/approvals/')) {
      approvalPosts.push({ url: entry.url, json: entry.json });
      return { status: 200, json: { ok: true } };
    }
    return { status: 404, json: {} };
  });

  const { ports } = portsFor(
    { HOME: setup.home, PDD_STATE_DIR: setup.state, PDD_RUNTIME_URL: fake.origin },
    {
      interactive: true,
      agentBridge: false,
      openUrl: async () => true,
      stdin: Readable.from(['y\n']),
      watchMs: 1,
      sleep: async () => {},
    },
  );
  const code = await seam.runTry(
    { cwd: setup.repo, words: ['place-order'], options: { '--no-open': true } },
    ports,
  );
  assert.equal(code, 0, `seam.runTry should exit 0 cleanly, stderr=${ports.stderr.text}`);
  assert.ok(pollCount >= 1, 'expected runtime-client to poll /approvals');
  assert.equal(approvalPosts.length, 3, `expected all pending approvals declined via compat stub, got ${JSON.stringify(approvalPosts)}`);
  for (const post of approvalPosts) {
    assert.deepEqual(post.json, { state: 'declined' });
  }
  assert.match(ports.stdout.text, /not approved: prompts\/place_order\.prompt\.md \(approve prompt changes in chat or GitHub PR review\)/);
  assert.equal(readFileSync(promptFile, 'utf8'), promptBefore, 'compat approval stub must never mutate prompt files on disk');

  // Caller-supplied port overrides win over compatibility stubs.
  const overrideSetup = harbor(t);
  pollCount = 0;
  approvalPosts.length = 0;
  const customCalls = [];
  const { ports: overridePorts } = portsFor(
    { HOME: overrideSetup.home, PDD_STATE_DIR: overrideSetup.state, PDD_RUNTIME_URL: fake.origin },
    {
      interactive: true,
      agentBridge: false,
      openUrl: async () => true,
      stdin: Readable.from([]),
      watchMs: 1,
      sleep: async () => {},
      promptPath: (_root, _cwd, word) => (word === 'prompts/place_order.prompt.md' ? word : null),
      askApproval: async ({ path }) => {
        customCalls.push(path);
        return { state: 'declined', message: `custom override declined ${path}` };
      },
    },
  );
  const overrideCode = await seam.runTry(
    { cwd: overrideSetup.repo, words: ['place-order'], options: { '--no-open': true } },
    overridePorts,
  );
  assert.equal(overrideCode, 0, `override seam.runTry should exit 0 cleanly, stderr=${overridePorts.stderr.text}`);
  assert.deepEqual(customCalls, ['prompts/place_order.prompt.md']);
  assert.match(overridePorts.stdout.text, /custom override declined prompts\/place_order\.prompt\.md/);
});

test('SEAM14 (Should-fix 1 & 5): single shared defaultLineReader in src/runtime and base load order for shared/agent-process in Try', async t => {
  const { spawnSync } = await import('node:child_process');
  const { pathToFileURL } = await import('node:url');
  const { Readable } = await import('node:stream');
  const directClient = await import('@promptdriven/runtime-client/runtime-client.mjs');
  const tryDoorsSrc = readFileSync(join(root, 'node_modules/@promptdriven/runtime-client/src/runtime/try-doors.mjs'), 'utf8');

  // (1) One shared defaultLineReader in src/runtime/runtime-client.mjs, imported by src/runtime/try-doors.mjs.
  assert.equal(typeof directClient.defaultLineReader, 'function');
  assert.ok(!/function\s+defaultLineReader\b/.test(tryDoorsSrc), 'try-doors.mjs must not define a second defaultLineReader');
  const reader = directClient.defaultLineReader(Readable.from(['yes\n']));
  assert.equal(await reader.ask(), 'yes');
  reader.close();

  // (5) createAgentBridge loads src/shared/agent-process.mjs before "Connecting your agent..." and GET /model.
  const loader = "export async function resolve(s, c, n) { const r = await n(s, c); if (r.url.endsWith('/agent-process.mjs')) throw new Error('ADAPTERS_LOAD_FAILURE'); return r; }";
  const reg = `import { register } from 'node:module'; register(${JSON.stringify(`data:text/javascript,${encodeURIComponent(loader)}`)});`;
  const script = `
    const seam = await import(${JSON.stringify(pathToFileURL(join(root, 'src/runtime-seam.mjs')).href)});
    let stderr = '';
    let modelCalls = 0;
    const context = {
      root: process.cwd(),
      secrets: [],
      agentDefinitions: [{ id: 'codex', name: 'codex' }],
      ports: { stderr: { write(s) { stderr += s; } }, randomUUID: () => '00000000-0000-4000-8000-000000000001', env: {} },
      store: { repo: () => ({}), saveRepo() {} },
      runtime: { async send() { modelCalls++; return { status: 200, json: { entries: [] } }; } },
    };
    try {
      await seam.createAgentBridge(context, { path: 'tests/a.json' }, 'try-1', {}, 'https://runtime.example/try/1', {});
      process.exit(2);
    } catch (err) {
      process.stdout.write(JSON.stringify({ message: err.message, stderr, modelCalls }));
    }
  `;
  const res = spawnSync(
    process.execPath,
    ['--import', `data:text/javascript,${encodeURIComponent(reg)}`, '--input-type=module', '-e', script],
    { cwd: root, encoding: 'utf8' },
  );
  assert.equal(res.status, 0, res.stderr);
  const parsed = JSON.parse(res.stdout);
  assert.equal(parsed.message, 'ADAPTERS_LOAD_FAILURE');
  assert.equal(parsed.stderr, '');
  assert.equal(parsed.modelCalls, 0);
});

test('SEAM15 (R2b-2): src/runtime-seam.mjs supports base standalone call forms with host defaults bound', async t => {
  const { mkdirSync, mkdtempSync, rmSync, writeFileSync } = await import('node:fs');
  const { tmpdir } = await import('node:os');
  const seam = await import('../src/runtime-seam.mjs');

  // 1. composeProductTry with only { statFile, readFile } snapshot ports.
  const emptySchema = { type: 'object', properties: {}, required: [], additionalProperties: false };
  const files = new Map();
  const put = (path, value) => files.set(`/project/${path}`, typeof value === 'string' ? value : JSON.stringify(value));
  put('product/map.md', '# Shop: map\nSize: medium\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| server | prompts/server | Processing |\n| phone | prompts/phone | Ordering |\n| barista | prompts/barista | Preparation |\n## Stories\n| Id | Part | Story | Tag |\n|---|---|---|---|\n| P01 | phone | Order | CORE |\n');
  put('product/plan.md', '# Plan\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| phone-1 | phone | core | P01 | |\n## After every tap\n1. prompts/server/server.prompt.md#forward\n');
  put('contracts/world.md', '# World\n| Key | Writer | Readers |\n|---|---|---|\n| orders | phone | server |\n| tickets | server | barista |\n');
  put('contracts/seed-world.json', { base: true });
  put('prompts/server/seed.json', { tickets: ['retained'] });
  put('prompts/phone/seed.json', { orders: [] });
  put('prompts/server/server.prompt.md', `<details><summary>Runtime interface</summary>\n\`\`\`json\n${JSON.stringify({ entries: [{ operation: 'forward', result_schema: emptySchema }] })}\n\`\`\`\n</details>`);
  for (const part of ['phone', 'barista']) {
    put(`app/maps/${part}.json`, {
      schema_version: 'prompt-runtime.app-map.v1',
      name: part,
      initial_screen: 'home',
      initial_route: null,
      initial_state: { selected: part },
      state_schema: { type: 'object', properties: { selected: { type: 'string' } }, required: ['selected'], additionalProperties: false },
      synthetic: false,
      screens: [{ id: 'home', prompt_path: `prompts/${part}/view.prompt.md`, operation: 'render', source: 'operation', format: 'html', input: {}, result_pointer: '/html' }],
      router: null,
      routes: [],
      stylesheets: [],
      handlers: [{ screen: 'home', kind: 'click', match: {}, handler: { prompt_path: `prompts/${part}/view.prompt.md`, operation: 'tap' }, input: {}, next: { kind: 'screen', screen: 'home', route_pointer: null }, state: { selected: part } }],
    });
  }
  const composed = seam.composeProductTry(
    { root: '/project' },
    {
      statFile: path => ({ exists: files.has(path), is_symlink: false }),
      readFile: path => {
        if (!files.has(path)) throw new Error(`Unexpected read ${path}`);
        return files.get(path);
      },
    },
  );
  assert.deepEqual(composed.parts, ['server', 'phone', 'barista']);
  assert.equal(composed.files.length, 2);

  // 2. runCheck with --screen, --drawing, --json and only { screenBrowser, env, stdout, stderr }.
  const dir = mkdtempSync(join(tmpdir(), 'pdd-r2b-2-screen-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  mkdirSync(join(dir, 'prompts'), { recursive: true });
  writeFileSync(
    join(dir, 'prompts/ready.ui.svg'),
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 300"><title>Ready</title><desc>Ready screen</desc><text id="status" x="20" y="40">READY</text></svg>\n',
  );
  let browserCalls = 0;
  let stdout = '';
  let stderr = '';
  const code = await seam.runCheck(
    {
      cwd: dir,
      words: [],
      options: { '--screen': 'https://example.test/app', '--drawing': 'prompts/ready.ui.svg', '--json': true },
    },
    {
      screenBrowser: async () => {
        browserCalls++;
        return {
          viewport: { width: 400, height: 300 },
          reference: [{ kind: 'text', value: 'READY', node: 1, visible: true, box: { x: 20, y: 20, width: 80, height: 24 }, ancestors: [], region: null, tokens: ['tok-1'] }],
          actual: [{ kind: 'text', value: 'READY', node: 'tok-1', visible: true, box: { x: 20, y: 20, width: 80, height: 24 }, ancestors: [], region: null, tokens: ['tok-1'] }],
        };
      },
      gh: () => assert.fail('unexpected auth'),
      fetch: async () => assert.fail('unexpected network'),
      env: {},
      stdout: { write(chunk) { stdout += chunk; } },
      stderr: { write(chunk) { stderr += chunk; } },
    },
  );
  assert.equal(code, 0, stderr);
  assert.equal(browserCalls, 1);
  assert.equal(stderr, '');
  const report = JSON.parse(stdout);
  assert.equal(report.passed, true);
});

test('SEAM16 (S2): no createRequire graph reaches top-level await', async () => {
  const { spawnSync } = await import('node:child_process');
  const { dirname, resolve } = await import('node:path');

  // Every module that uses createRequire in src/ has zero top-level await anywhere in its reachable require() graphs.
  const requireHosts = walk('src').filter(rel => readFileSync(join(root, rel), 'utf8').includes('createRequire'));
  assert.ok(requireHosts.length > 0, 'expected at least one createRequire host in src/');

  const targets = [];
  for (const hostRel of requireHosts) {
    const hostAbs = join(root, hostRel);
    const src = readFileSync(hostAbs, 'utf8');
    for (const m of src.matchAll(/\breq\(\s*(['"`])([^'"`]+)\1\s*\)/g)) {
      const spec = m[2];
      if (spec.startsWith('.')) {
        targets.push({ hostRel, targetAbs: resolve(dirname(hostAbs), spec) });
      }
    }
  }
  assert.ok(targets.length > 0, 'expected static req(...) targets to inspect');

  // Walk transitive static ESM imports from every req(...) target and verify createRequire succeeds on every reachable module in a fresh process.
  const reachable = new Set();
  const queue = targets.map(item => item.targetAbs);
  while (queue.length) {
    const abs = queue.pop();
    if (reachable.has(abs)) continue;
    reachable.add(abs);
    if (!abs.endsWith('.mjs')) continue;
    const clean = stripCommentsPreservingLines(readFileSync(abs, 'utf8'));
    const staticRe = /\b(?:import|export)\s+(?:[^'"]*?\bfrom\s*)?(['"])([^'"]+)\1/g;
    let m;
    while ((m = staticRe.exec(clean)) !== null) {
      const spec = decodeJsEscapes(m[2]);
      if (spec.startsWith('.')) {
        const nextAbs = resolve(dirname(abs), spec);
        if (!reachable.has(nextAbs)) queue.push(nextAbs);
      }
    }
  }

  const probe = spawnSync(
    process.execPath,
    [
      '-e',
      "const { createRequire } = require('node:module');\n" +
        "const req = createRequire(process.argv[1]);\n" +
        "for (const target of JSON.parse(process.argv[2])) req(target);\n",
      join(root, 'src/runtime-seam.mjs'),
      JSON.stringify([...reachable]),
    ],
    { cwd: root, encoding: 'utf8', timeout: 8000 },
  );
  assert.equal(
    probe.status,
    0,
    `a module reachable from createRequire has top-level await or failed synchronous load:\n${probe.stderr}`,
  );
});

test('SEAM17 (S3): stateless header reader in runtime-check-plan matches file-owner headerPrompts across corpus, and index constants match canonical owners', async () => {
  const { defaultHeaderPrompts } = await import('@promptdriven/runtime-client/runtime-check-plan.mjs');
  const { headerPrompts } = await import('../src/file-owner.mjs');
  const index = await import('@promptdriven/runtime-client');
  const seam = await import('../src/runtime-seam.mjs');
  const hostSelection = await import('../src/test-selection.mjs');
  const hostExit = await import('../src/runtime-exit.mjs');
  const hostPromptWords = await import('../src/prompt-tests-words.mjs');

  assert.deepEqual(index.LIMITS, index.runtimePreflightSlice().LIMITS);
  assert.deepEqual(index.TEST_SCHEMA, index.runtimePreflightSlice().TEST_SCHEMA);
  assert.deepEqual(index.DRAFT_SERVER_TEXT, index.runtimePreflightSlice().DRAFT_SERVER_TEXT);
  assert.deepEqual(index.STALE_HINT, index.runtimePreflightSlice().STALE_HINT);
  assert.deepEqual(index.staleHint, index.runtimePreflightSlice().staleHint);
  assert.deepEqual(index.PROVIDER_TEXT, index.runtimeOutcomeSlice().PROVIDER_TEXT);
  assert.deepEqual(index.CHECK_STATES, index.runtimeOutcomeSlice().CHECK_STATES);
  assert.deepEqual(index.OPEN_STATES, index.runtimeOutputSlice().OPEN_STATES);
  assert.deepEqual(seam.NO_TESTS, hostSelection.NO_TESTS);
  assert.deepEqual(seam.STATE_EXIT_CODES, hostExit.STATE_EXIT_CODES);
  assert.deepEqual(seam.COMMAND_EXIT_CODE, hostExit.COMMAND_EXIT_CODE);
  assert.deepEqual(seam.PROMPT_TESTS_LABEL, hostPromptWords.PROMPT_TESTS_LABEL);
  assert.deepEqual(seam.PROMPT_TESTS_WORDS, hostPromptWords.PROMPT_TESTS_WORDS);
  const clientSource = readFileSync(join(root, 'node_modules/@promptdriven/runtime-client/src/runtime/runtime-client.mjs'), 'utf8');
  const engineShaMatch = /\bconst ENGINE_SHA = '([0-9a-f]{40})';/.exec(clientSource);
  assert.ok(engineShaMatch, 'expected ENGINE_SHA in @promptdriven/runtime-client runtime-client.mjs');
  assert.equal(index.version().engine_sha, engineShaMatch[1]);
  assert.equal(seam.version().engine_sha, engineShaMatch[1]);

  const prefixes = ['', '//', '///', '  // ', '\t#', '##', '--', ';', ';;', '/*', '/**', ' *', '<!--', '"""', "'''", 'rem ', '% ', '// prefix '];
  const suffixes = ['', '.', ' */', '. */', ' -->', '. -->', ' """', " '''", '   ', ' */ trailing'];
  const goodHash = 'a'.repeat(64);
  const hashes = [
    '',
    ` (sha256: ${goodHash})`,
    ` (sha256: ${'0123456789abcdef'.repeat(4)})`,
    ` (sha256: ${'a'.repeat(63)})`,
    ` (sha256: ${'a'.repeat(65)})`,
    ` (sha256: ${'A'.repeat(64)})`,
    ` (sha256: ${'g'.repeat(64)})`,
  ];
  const paths = [
    'prompts/a.prompt.md',
    'a.prompt.md',
    'prompts/cli/runtime-check-plan.prompt.md',
    '/abs/a.prompt.md',
    './a.prompt.md',
    '../a.prompt.md',
    'prompts//a.prompt.md',
    'prompts/.git/a.prompt.md',
    'prompts/.Git/a.prompt.md',
    'prompts\\a.prompt.md',
    'prompts/a.md',
    'prompts/a\x00.prompt.md',
    'prompts/a\x7f.prompt.md',
    `${'p'.repeat(990)}.prompt.md`,
    `${'p'.repeat(991)}.prompt.md`,
  ];

  let checked = 0;
  for (const sample of [null, undefined, false, '', Buffer.alloc(0), '\uFEFF// Generated from prompts/a.prompt.md\n']) {
    assert.deepEqual(defaultHeaderPrompts(sample), headerPrompts(sample));
    checked += 1;
  }

  for (const pre of prefixes) {
    for (const p of paths) {
      for (const h of hashes) {
        const sfx = suffixes[(checked + p.length) % suffixes.length];
        const line = `${pre}${pre && !pre.endsWith(' ') ? ' ' : ''}Generated from ${p}${h}${sfx}`;
        for (const eol of ['\n', '\r\n']) {
          const doc = `${line}${eol}export const x = 1;${eol}`;
          assert.deepEqual(defaultHeaderPrompts(doc), headerPrompts(doc), `mismatch on: ${JSON.stringify(doc)}`);
          checked += 1;
        }
      }
    }
  }

  // Line-length edges around LINE = 1100 and byte-window edges around HEAD = 4096 (including multi-byte UTF-8 and Buffers).
  const targetHeader = '// Generated from prompts/edge.prompt.md';
  for (const padLen of [1050, 1058, 1059, 1060, 1061, 1062, 1100, 1101]) {
    const padded = `${' '.repeat(Math.max(0, padLen - targetHeader.length))}${targetHeader}\n`;
    assert.deepEqual(defaultHeaderPrompts(padded), headerPrompts(padded));
    checked += 1;
  }
  for (const totalBeforeEnd of [4090, 4094, 4095, 4096, 4097, 4098, 4100]) {
    const fillerLen = Math.max(0, totalBeforeEnd - Buffer.byteLength(targetHeader) - 1);
    const asciiDoc = `${'// ' + 'x'.repeat(Math.max(0, fillerLen - 3))}\n${targetHeader}\n// after\n`;
    const utf8Doc = `${'// ' + 'é'.repeat(Math.max(0, Math.floor((fillerLen - 3) / 2)))}\n${targetHeader}\n`;
    const dupDoc = `// Generated from prompts/first.prompt.md\r\n// Generated from prompts/second.prompt.md\r\n// Generated from prompts/first.prompt.md\r\n${asciiDoc}`;
    for (const candidate of [asciiDoc, Buffer.from(asciiDoc, 'utf8'), utf8Doc, Buffer.from(utf8Doc, 'utf8'), dupDoc]) {
      assert.deepEqual(defaultHeaderPrompts(candidate), headerPrompts(candidate));
      checked += 1;
    }
  }
  assert.ok(checked > 3500, `expected >3500 corpus checks, ran ${checked}`);
});

test('SEAM18 (M3-1, M3-2, M3-3): section 4.1 API keeps zero-static-import lazy loading and binds all host ports on runtime-seam', async t => {
  const { execFileSync, spawnSync } = await import('node:child_process');
  const { mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } = await import('node:fs');
  const { createHash } = await import('node:crypto');
  const { tmpdir } = await import('node:os');
  const { pathToFileURL } = await import('node:url');

  const pkgRoot = realpathSync(join(root, 'node_modules/@promptdriven/runtime-client'));
  const indexSource = readFileSync(join(pkgRoot, 'src/runtime/index.mjs'), 'utf8');
  const staticImports = [...indexSource.matchAll(/^\s*(?:import|export)\s+(?:[^'"]*?\s+from\s+)?['"]([^'"]+)['"]/gm)].map(m => m[1]);
  assert.ok(staticImports.length > 0);
  for (const spec of staticImports) {
    assert.ok(spec.startsWith('node:'), `runtime/index.mjs must have zero relative static imports, found: ${spec}`);
  }

  const loadedSrcInFreshChild = expr => {
    const hookDataUrl = `data:text/javascript,${encodeURIComponent(
      `const srcPrefix = ${JSON.stringify(pathToFileURL(join(root, 'src/')).href)};
       const pkgEntryUrl = ${JSON.stringify(pathToFileURL(join(pkgRoot, 'src/index.mjs')).href)};
       const pkgRuntimePrefix = ${JSON.stringify(pathToFileURL(join(pkgRoot, 'src/runtime/')).href)};
       const base = ${JSON.stringify(pathToFileURL(root + '/').href)};
       export async function resolve(s, c, next) {
         const r = await next(s, c);
         if (r.url === pkgEntryUrl) process.stderr.write('MOD:@promptdriven/runtime-client/index.mjs\\n');
         else if (r.url.startsWith(pkgRuntimePrefix)) process.stderr.write('MOD:@promptdriven/runtime-client/' + r.url.slice(pkgRuntimePrefix.length) + '\\n');
         else if (r.url.startsWith(srcPrefix)) process.stderr.write('MOD:' + r.url.slice(base.length) + '\\n');
         return r;
       }`,
    )}`;
    const registerHook = `data:text/javascript,${encodeURIComponent(
      `import { register } from 'node:module'; register(${JSON.stringify(hookDataUrl)});`,
    )}`;
    const child = spawnSync(
      process.execPath,
      ['--import', registerHook, '--input-type=module', '-e', expr],
      { cwd: root, encoding: 'utf8', timeout: 8000 },
    );
    assert.equal(child.status, 0, `child failed:\n${child.stderr}`);
    const mods = [...new Set(
      child.stderr
        .split('\n')
        .filter(l => l.startsWith('MOD:'))
        .map(l => l.slice(4)),
    )];
    return { mods, stdout: child.stdout.trim() };
  };

  const entryUrl = JSON.stringify(pathToFileURL(join(pkgRoot, 'src/runtime/index.mjs')).href);
  const seamUrl = JSON.stringify(pathToFileURL(join(root, 'src/runtime-seam.mjs')).href);

  assert.deepEqual(loadedSrcInFreshChild(`await import('@promptdriven/runtime-client');`).mods, ['@promptdriven/runtime-client/index.mjs']);
  assert.deepEqual(loadedSrcInFreshChild(`await import(${seamUrl});`).mods, [
    'src/runtime-seam.mjs',
    '@promptdriven/runtime-client/index.mjs',
  ]);
  const verChild = loadedSrcInFreshChild(`const s = await import(${seamUrl}); process.stdout.write(JSON.stringify(s.version()));`);
  assert.deepEqual(verChild.mods, ['src/runtime-seam.mjs', '@promptdriven/runtime-client/index.mjs']);
  const ver = JSON.parse(verChild.stdout);
  assert.equal(ver.package, '@promptdriven/runtime-client');
  assert.equal(ver.api_version, 1);
  assert.deepEqual(ver.formats, {
    scenario: 'prompt-runtime.program-scenario.v1',
    app_map: 'prompt-runtime.app-map.v1',
  });
  assert.deepEqual(ver.limits, { bytes: 10_485_760, files: 10_000 });

  // CJS createRequire loads do not pass through ESM resolve, so verify CJS require.cache + ESM mods together:
  const pkgRuntimePrefix = join(pkgRoot, 'src/runtime/').replaceAll('\\', '/');
  const sliceProbe = callExpr => {
    const script = `
      import { createRequire } from 'node:module';
      const req = createRequire(${entryUrl});
      const s = await import(${seamUrl});
      ${callExpr};
      const cjs = Object.keys(req.cache)
        .map(p => p.replaceAll('\\\\', '/'))
        .filter(p => p.startsWith(${JSON.stringify(pkgRuntimePrefix)}))
        .map(p => 'src/runtime/' + p.slice(${JSON.stringify(pkgRuntimePrefix)}.length))
        .sort();
      process.stdout.write(JSON.stringify(cjs));
    `;
    const res = loadedSrcInFreshChild(script);
    return JSON.parse(res.stdout);
  };
  assert.deepEqual(sliceProbe('s.version()'), []);
  assert.deepEqual(sliceProbe('s.format.parseScenario(\'{"a":1}\')'), ['src/runtime/scenario-json.mjs']);
  assert.deepEqual(sliceProbe('s.format.interfaceBlocks("# hi\\n")'), ['src/runtime/runtime-preflight.mjs']);
  assert.deepEqual(sliceProbe(`s.workspace.policy({ root: ${JSON.stringify(root)} })`), [
    'src/runtime/runtime-workspace.mjs',
  ]);

  const index = await import('@promptdriven/runtime-client');
  const seam = await import('../src/runtime-seam.mjs');
  const { redactSecrets } = await import('../src/secret-redaction.mjs');

  for (const name of ['lint', 'check', 'read', 'retry', 'local', 'simulate', 'jobs', 'health', 'mcp', 'render']) {
    assert.equal(typeof seam[name], 'function', `seam.${name} must be a function`);
    assert.notEqual(seam[name], index[name], `seam.${name} must wrap host ports, not re-export index.${name}`);
  }
  assert.notEqual(seam.source.identity, index.source.identity);
  assert.notEqual(seam.saved.results, index.saved.results);
  assert.equal(seam.format, index.format);
  assert.equal(seam.workspace, index.workspace);
  assert.equal(seam.version, index.version);
  assert.equal(seam.exactValue, index.exactValue);
  for (const name of ['evaluateCheckBudget', 'failedCheckCount', 'providerText']) {
    assert.equal(seam[name], index[name], `seam.${name} must directly expose the pure Runtime binding`);
  }
  assert.notEqual(seam.observeTryCall, index.observeTryCall, 'seam.observeTryCall must bind host selection ports');

  // Reproduce Claude M3-3 probe: seam.health must register gh token into host secret-redaction registry.
  const markerToken = `ghp_seam18HealthSecretMarker${Date.now()}xyz987654321`;
  await seam.health(
    { env: { ...process.env, PDD_RUNTIME_URL: 'https://example.invalid' } },
    {
      gh: () => ({ status: 0, stdout: `${markerToken}\n` }),
      fetch: async () => {
        throw new Error('offline');
      },
    },
  );
  assert.equal(redactSecrets(`token=${markerToken}`), 'token=[redacted]');

  // A saved Try observation signs in too, so its synthetic token must reach the
  // same host registry as every other seam Runtime entry point.
  const observeState = mkdtempSync(join(tmpdir(), 'pdd-seam18-observe-'));
  t.after(() => rmSync(observeState, { recursive: true, force: true }));
  const observeRoot = realpathSync(root);
  const observeTryId = '11111111-1111-4111-8111-111111111111';
  const observeRunId = '22222222-2222-4222-8222-222222222222';
  const observeOrigin = 'http://127.0.0.1:45678';
  const observeToken = 'synthetic-observer-token-unique-20261115';
  const observeRepoKey = createHash('sha256').update(observeRoot).digest('hex').slice(0, 16);
  mkdirSync(join(observeState, 'repos'), { recursive: true });
  writeFileSync(
    join(observeState, 'repos', `${observeRepoKey}.json`),
    JSON.stringify({
      root: observeRoot,
      last_batch: null,
      tries: {
        'tests/__stopped__.json': {
          id: observeTryId,
          origin: observeOrigin,
          login: 'fixture',
          story: 'stopped',
          storyPath: '',
        },
      },
    }),
  );
  const observation = await seam.observeTryCall(
    { cwd: observeRoot, tryId: observeTryId, runId: observeRunId },
    {
      env: { ...process.env, PDD_STATE_DIR: observeState, PDD_RUNTIME_URL: observeOrigin },
      gh: args => (args[0] === 'auth'
        ? { status: 0, stdout: observeToken }
        : { status: 0, stdout: 'fixture 1' }),
      fetch: async (url, init) => {
        assert.equal(String(url), `${observeOrigin}/v1/try/${observeTryId}/calls/${observeRunId}/observation`);
        assert.equal(init.method, 'GET');
        assert.equal(init.headers.Authorization, `Bearer ${observeToken}`);
        return new Response(
          JSON.stringify({
            session_id: observeTryId,
            request_id: observeRunId,
            action_id: 'act',
            state: 'passed',
            session_state: 'running',
            source_sha256: null,
            server_commit: null,
            engine_sha: null,
          }),
          { status: 200, headers: { 'content-type': 'application/json' } },
        );
      },
    },
  );
  assert.equal(observation.state, 'passed');
  assert.equal(redactSecrets(`marker:${observeToken}`), 'marker:[redacted]');

  // seam.lint({ root, local: true }) binds lintSvgLayouts and selection ports (whereas index.lint throws unboundPort).
  const tmp = mkdtempSync(join(tmpdir(), 'pdd-seam18-'));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));
  const cardRepo = join(tmp, 'repo'), cardHome = join(tmp, 'home'), cardState = join(tmp, 'state');
  mkdirSync(cardHome, { recursive: true });
  mkdirSync(join(cardRepo, 'prompts/ui/views'), { recursive: true });
  mkdirSync(join(cardRepo, 'user_stories'), { recursive: true });
  mkdirSync(join(cardRepo, 'tests'), { recursive: true });
  writeFileSync(
    join(cardRepo, 'prompts/ui/views/card__stacked.ui.svg'),
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 0 40"><title>Card</title><desc>Card</desc><g id="card-box"><text x="10" y="20">Hello</text></g></svg>\n',
  );
  const rawPrompt = [
    '# Card view',
    '',
    '## Appearance',
    '',
    '![Card](views/card__stacked.ui.svg)',
    '',
    'Shows Hello.',
    '',
    '<details><summary>Runtime interface</summary>',
    '',
    '```json',
    '{"status":"draft","prose_sha256":"","entries":[{"operation":"render","input_schema":{"type":"object","additionalProperties":false},"result_schema":{"type":"object","properties":{"ok":{"type":"boolean"}},"required":["ok"],"additionalProperties":false}}],"limits":{"max_steps":10,"max_model_calls":4}}',
    '```',
    '</details>',
    '',
  ].join('\n');
  const filledPrompt = seam.format.setInterfaceStatus(rawPrompt, {
    status: 'approved',
    prose_sha256: seam.format.proseSha256(rawPrompt),
  });
  assert.ok(filledPrompt);
  writeFileSync(join(cardRepo, 'prompts/ui/card.prompt.md'), filledPrompt);
  writeFileSync(join(cardRepo, 'user_stories/card.md'), '# Card\n\n## Acceptance criteria\n\n1. Shows Hello.\n');
  writeFileSync(
    join(cardRepo, 'tests/card.json'),
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/card.md',
      criteria: [{ id: 'AC1', text: 'Shows Hello.' }],
      initial_world: {},
      steps: [
        {
          step_id: 's1',
          entry_path: 'prompts/ui/card.prompt.md',
          operation: 'render',
          input: {},
          checks: [{ criterion_id: 'AC1', target: 'result', path: '/ok', op: 'equals', value: true }],
        },
      ],
    }) + '\n',
  );
  execFileSync('git', ['init', '-q'], { cwd: cardRepo });
  execFileSync('git', ['add', '.'], { cwd: cardRepo });

  await assert.rejects(() => index.lint({ root: cardRepo, local: true }), err => hasControlledDiagnostic(err));
  let lintOut = '';
  const lintErr = { write() {} };
  const lintCode = await seam.lint(
    { root: cardRepo, local: true, options: { '--json': true } },
    { stdout: { write: s => { lintOut += s; } }, stderr: lintErr, env: { ...process.env, HOME: cardHome, PDD_STATE_DIR: cardState } },
  );
  assert.equal(lintCode, 0);
  const lintReport = JSON.parse(lintOut);
  assert.ok(
    lintReport.warnings.some(w => String(w).includes('viewBox')),
    `expected SVG layout warning from seam.lint, got: ${JSON.stringify(lintReport.warnings)}`,
  );

  let filesOut = '';
  const filesCode = await seam.local(
    { root: cardRepo, what: 'files' },
    { stdout: { write: s => { filesOut += s; } }, stderr: lintErr, env: { ...process.env, HOME: cardHome, PDD_STATE_DIR: cardState } },
  );
  assert.equal(filesCode, 0);
  assert.ok(filesOut.includes('prompts/ui/card.prompt.md'));

  let jobsOut = '';
  const jobsCode = await seam.jobs(
    { env: { HOME: cardHome, PDD_STATE_DIR: cardState } },
    { stdout: { write: s => { jobsOut += s; } }, stderr: lintErr },
  );
  assert.equal(jobsCode, 0);
  assert.ok(jobsOut.length > 0);

  const snap = seam.source.identity({ root: cardRepo, tests: [{ path: 'tests/card.json' }] });
  assert.equal(snap.stories.length, 1);
  assert.equal(snap.stories[0].story_path, 'user_stories/card.md');

  const savedRes = await seam.saved.results({ root: cardRepo }, { env: { ...process.env, HOME: cardHome, PDD_STATE_DIR: cardState } });
  assert.ok(Array.isArray(savedRes.stories));

  const sampleRows = [{ story: 'card', state: 'passed' }];
  assert.equal(seam.render(sampleRows, { as: 'summary' }), seam.summaryLine(sampleRows));
  const defaultSummary = seam.render(sampleRows, { as: 'summary' });
  assert.ok(defaultSummary.startsWith(`${seam.PROMPT_TESTS_LABEL}:`));
  const customLabel = 'Custom check';
  const customSummary = seam.render(sampleRows, { as: 'summary' }, { promptTestsLabel: customLabel });
  assert.ok(customSummary.startsWith(`${customLabel}:`));
  assert.deepEqual(seam.render(sampleRows, { as: 'story-lines' }), seam.storyLines(sampleRows));
  assert.equal(seam.render({ rows: sampleRows, exitCode: 0 }, { as: 'json' }).exit_code, 0);

  // format.setInterfaceStatus updates single-key prompts and rejects duplicate keys / fence injection.
  for (const body of [
    '{"status":"draft","prose_sha256":"0000"}',
    '{\n  "kind": "partial",\n  "status": "draft",\n  "prose_sha256": "",\n  "entries": [{"operation": "op", "nested": {"status": "keep"}}]\n}',
    '{"prose_sha256": "abcd", "status": "approved", "reason": "x", "kind": "native-only"}',
  ]) {
    const doc = `# Title\n\nBody text.\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${body}\n\`\`\`\n</details>\n`;
    const digest = seam.format.proseSha256(doc);
    const updated = seam.format.setInterfaceStatus(doc, { status: 'approved', prose_sha256: digest });
    assert.ok(typeof updated === 'string');
    assert.equal(seam.format.proseSha256(updated), digest);
    const parsedBlock = JSON.parse(seam.interfaceBlocks(updated)[0][1]);
    assert.equal(parsedBlock.status, 'approved');
    assert.equal(parsedBlock.prose_sha256, digest);
  }
  const dupStatusDoc =
    '# Title\n\nBody.\n\n<details><summary>Runtime interface</summary>\n\n```json\n{"status":"draft","status":"draft","prose_sha256":""}\n```\n</details>\n';
  assert.equal(seam.format.setInterfaceStatus(dupStatusDoc, { status: 'approved', prose_sha256: 'a'.repeat(64) }), null);
  const dupDigestDoc =
    '# Title\n\nBody.\n\n<details><summary>Runtime interface</summary>\n\n```json\n{"status":"draft","prose_sha256":"","prose_sha256":""}\n```\n</details>\n';
  assert.equal(seam.format.setInterfaceStatus(dupDigestDoc, { status: 'approved', prose_sha256: 'a'.repeat(64) }), null);
  assert.equal(seam.format.setInterfaceStatus(filledPrompt, { status: 'x```</details>' }), null);
  assert.equal(seam.format.setInterfaceStatus('# No block\n', { status: 'approved' }), null);
  assert.equal(seam.format.setInterfaceStatus(filledPrompt, { status: 123 }), null);
});

test('SEAM19: selectTests rethrows numeric source-boundary exit codes', async () => {
  const seam = await import('../src/runtime-seam.mjs');
  const boundary = Object.assign(new Error('workspace boundary'), { exitCode: 4, code: 'workspace-config-unsafe' });
  const found = {
    root: '/repo',
    tests: [],
    nativeSelections: [{
      storyPath: 'user_stories/order.md',
      story: 'order',
      section: '[Owner](../prompts/order.prompt.md#native-validation-profile-order)',
    }],
    untested: [],
  };

  assert.throws(
    () => seam.selectTests(found, ['order'], { native: true, captureSource: () => { throw boundary; } }),
    error => error === boundary,
  );
});

test('SEAM20: whyNoTests preserves workspace preflight errors through the compatibility seam', async t => {
  const { writeFileSync } = await import('node:fs');
  const { join } = await import('node:path');
  const { harbor } = await import('./helpers/runtime-fake.mjs');
  const seam = await import('../src/runtime-seam.mjs');
  const setup = harbor(t, repo => writeFileSync(join(repo, 'pdd-workspace.json'), '{invalid json'));

  assert.throws(
    () => seam.whyNoTests(setup.repo, ['prompts/place_order.prompt.md'], { untested: [], orphans: [] }),
    error => error instanceof seam.PreflightError && error.exitCode === 4 && error.code === 'workspace-config-invalid',
  );
});

test('SEAM21: repo prompt dependency graph has zero cycles, pure-Runtime prompts are removed, and staying prompts have zero broken prompt links', async () => {
  const seam = await import('../src/runtime-seam.mjs');
  const { promptMarkdownTargets } = seam.runtimePreflightSlice();
  const prompts = [...seam.discoveryVisibleFiles({ root, excludeFixtureProjects: true })].filter(p => p.endsWith('.prompt.md')).sort();
  const promptSet = new Set(prompts);
  const edges = new Map(prompts.map(p => [
    p,
    promptMarkdownTargets(readFileSync(join(root, p), 'utf8'), p).filter(target => promptSet.has(target)),
  ]));
  const cycles = [];
  for (const start of prompts) {
    const stack = new Set([start]);
    const visit = current => {
      for (const next of edges.get(current) ?? []) {
        if (stack.has(next)) {
          cycles.push(`${start}: cycle to ${next}`);
          return;
        }
        stack.add(next);
        visit(next);
        stack.delete(next);
      }
    };
    visit(start);
  }
  assert.deepEqual(cycles, []);

  const removedRuntimePrompts = [
    'prompts/cli/agent-ask.prompt.md',
    'prompts/cli/agent-chat.prompt.md',
    'prompts/cli/agent-coverage.prompt.md',
    'prompts/cli/agent-guide.prompt.md',
    'prompts/cli/agent-judge.prompt.md',
    'prompts/cli/agent-packet.prompt.md',
    'prompts/cli/agent-project.prompt.md',
    'prompts/cli/contract-refs.prompt.md',
    'prompts/cli/contracts.prompt.md',
    'prompts/cli/interface-draft.prompt.md',
    'prompts/cli/lint-call-preflight.prompt.md',
    'prompts/cli/product-composition.prompt.md',
    'prompts/cli/runtime-binding-plan.prompt.md',
    'prompts/cli/runtime-bindings.prompt.md',
    'prompts/cli/runtime-check-plan.prompt.md',
    'prompts/cli/runtime-client.prompt.md',
    'prompts/cli/runtime-entry.prompt.md',
    'prompts/cli/runtime-lint-receipt.prompt.md',
    'prompts/cli/runtime-markdown.prompt.md',
    'prompts/cli/runtime-outcome.prompt.md',
    'prompts/cli/runtime-output.prompt.md',
    'prompts/cli/runtime-preflight.prompt.md',
    'prompts/cli/runtime-slots.prompt.md',
    'prompts/cli/runtime-workspace-migration.prompt.md',
    'prompts/cli/runtime-workspace.prompt.md',
    'prompts/cli/scenario-json.prompt.md',
    'prompts/cli/try-doors.prompt.md',
    'prompts/cli/try-http.prompt.md',
    'prompts/cli/try-mcp.prompt.md',
  ];
  for (const promptPath of removedRuntimePrompts) {
    assert.equal(existsSync(join(root, promptPath)), false, `${promptPath} must be removed from pdd`);
  }

  const brokenLinks = [];
  for (const promptPath of prompts) {
    const text = readFileSync(join(root, promptPath), 'utf8');
    for (const match of text.matchAll(/\[[^\]]*\]\(([^)\s]+\.prompt\.md[^)\s]*)\)/g)) {
      const raw = match[1];
      if (/^https?:\/\//i.test(raw)) continue;
      const target = raw.split('#')[0];
      const resolved = posix.normalize(posix.join(posix.dirname(promptPath), target));
      if (!promptSet.has(resolved)) brokenLinks.push(`${promptPath} -> ${resolved}`);
    }
  }
  assert.deepEqual(brokenLinks, []);
});

test('SEAM23: unbound-port errors propagate with unboundPort: true across product composition and screen check', async () => {
  const runtime = await import('@promptdriven/runtime-client');
  const { composeProductTry } = await import('@promptdriven/runtime-client/product-composition.mjs');

  assert.throws(
    () => composeProductTry({ root: '/repo' }, {}),
    error => hasControlledDiagnostic(error) && error.unboundPort === true,
  );

  assert.throws(
    () => composeProductTry(
      { root: '/repo', parts: ['shop'], journey: 'user_stories/journeys/j1.md' },
      {
        parseProductDocuments: () => {
          throw Object.assign(new Error('inner unbound port'), { unboundPort: true });
        },
        parseProductWorldWriters: () => [],
        statFile: () => ({ exists: true, is_symlink: false, size: 10 }),
        readFile: () => '',
      },
    ),
    error => hasControlledDiagnostic(error) && error.unboundPort === true && !error.code,
  );

  await assert.rejects(
    () => runtime.runCheck(
      { cwd: root, words: [], options: { '--screen': 'http://127.0.0.1:9', '--drawing': 'drawing.svg' } },
      { stdout: { write: () => {} }, stderr: { write: () => {} } },
    ),
    error => hasControlledDiagnostic(error) && error.unboundPort === true,
  );
});

test('SEAM24: no file under test/ outside test/runtime-seam.test.mjs imports or addresses @promptdriven/runtime-client or src/runtime/', () => {
  assert.equal(existsSync(join(root, 'test/runtime-package')), false);
  const files = walk('test').filter(rel => rel !== 'test/runtime-seam.test.mjs');
  assert.ok(files.length >= 200, `expected full staying test/ file scan, got ${files.length}`);
  const violations = files.flatMap(rel => findSeamViolations(rel, readFileSync(join(root, rel), 'utf8')));
  assert.deepEqual(violations, [], `Staying test/ files must route through src/runtime-seam.mjs instead of @promptdriven/runtime-client or src/runtime/:\n${violations.join('\n')}`);
  assert.ok(findSeamViolations('test/example.test.mjs', "import { runCheck } from '../src/runtime/runtime-client.mjs';\n").length > 0);
  assert.ok(findSeamViolations('test/helpers/example.mjs', "const m = await import('../../src/runtime/index.mjs');\n").length > 0);
  assert.ok(findSeamViolations('test/example.test.mjs', "import { runCheck } from '@promptdriven/runtime-client';\n").length > 0);
});

function compareExactSemver(a, b) {
  const pa = a.split('.').map(Number);
  const pb = b.split('.').map(Number);
  for (let i = 0; i < 3; i++) {
    if (pa[i] !== pb[i]) return pa[i] - pb[i];
  }
  return 0;
}

test('SEAM25: runtime client uses exact or same-major caret public npm release with verified lockfile', () => {
  const manifest = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'));
  const lockfile = JSON.parse(readFileSync(join(root, 'package-lock.json'), 'utf8'));
  const name = '@promptdriven/runtime-client';
  const pinned = manifest.devDependencies[name];
  const locked = lockfile.packages[`node_modules/${name}`];
  assert.equal(typeof pinned, 'string');
  assert.match(pinned, /^\^?\d+\.\d+\.\d+$/, `expected exact or same-major caret semver for ${name}, got ${JSON.stringify(pinned)}`);
  const floor = pinned.replace(/^\^/, '');
  assert.ok(compareExactSemver(floor, '1.1.1') >= 0, `expected ${name} >= 1.1.1, got ${pinned}`);
  assert.equal(lockfile.packages[''].devDependencies[name], pinned);
  assert.match(locked.version, /^\d+\.\d+\.\d+$/);
  if (pinned.startsWith('^')) {
    assert.equal(locked.version.split('.')[0], floor.split('.')[0], `caret lockfile must stay on same major for ${name}`);
    assert.ok(compareExactSemver(locked.version, floor) >= 0, `locked ${locked.version} must satisfy ${pinned}`);
  } else {
    assert.equal(locked.version, floor);
  }
  assert.equal(locked.resolved, `https://registry.npmjs.org/${name}/-/runtime-client-${locked.version}.tgz`);
  assert.match(locked.integrity, /^sha512-/);
  assert.doesNotMatch(locked.resolved, /^(?:github:|git\+)/);
});

function skipBalanced(text, start, openChar, closeChar) {
  let depth = 0;
  let i = start;
  const tplBraceDepths = [];
  const skipTemplateText = () => {
    while (i < text.length) {
      const ch = text[i];
      if (ch === '\\') { i += 2; continue; }
      if (ch === '`') { i++; return; }
      if (ch === '$' && text[i + 1] === '{') {
        i += 2;
        tplBraceDepths.push(0);
        return;
      }
      i++;
    }
  };
  while (i < text.length) {
    const c = text[i];
    if (c === '/' && text[i + 1] === '/') {
      i += 2;
      while (i < text.length && text[i] !== '\n') i++;
      continue;
    }
    if (c === '/' && text[i + 1] === '*') {
      i += 2;
      while (i < text.length && !(text[i] === '*' && text[i + 1] === '/')) i++;
      i += 2;
      continue;
    }
    if (c === '/' && canStartRegexBefore(text, i)) {
      i++;
      let inClass = false;
      while (i < text.length && text[i] !== '\n') {
        if (text[i] === '\\') { i += 2; continue; }
        if (text[i] === '[') { inClass = true; i++; continue; }
        if (text[i] === ']') { inClass = false; i++; continue; }
        if (text[i] === '/' && !inClass) { i++; break; }
        i++;
      }
      while (i < text.length && /[a-z]/i.test(text[i])) i++;
      continue;
    }
    if (c === "'" || c === '"') {
      i++;
      while (i < text.length && text[i] !== c) {
        if (text[i] === '\\') i += 2;
        else i++;
      }
      i++;
      continue;
    }
    if (c === '`') {
      i++;
      skipTemplateText();
      continue;
    }
    if (tplBraceDepths.length > 0) {
      if (c === '{') {
        tplBraceDepths[tplBraceDepths.length - 1]++;
        i++;
        continue;
      }
      if (c === '}') {
        const top = tplBraceDepths[tplBraceDepths.length - 1];
        if (top === 0) {
          tplBraceDepths.pop();
          i++;
          skipTemplateText();
          continue;
        }
        tplBraceDepths[tplBraceDepths.length - 1] = top - 1;
        i++;
        continue;
      }
    }
    if (c === openChar) depth++;
    else if (c === closeChar) {
      depth--;
      if (depth === 0) return i + 1;
    }
    i++;
  }
  return text.length;
}

function splitTopLevelCommas(text) {
  const parts = [];
  let depthParen = 0;
  let depthBrace = 0;
  let depthBracket = 0;
  let start = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (c === "'" || c === '"' || c === '`') {
      i++;
      while (i < text.length && text[i] !== c) {
        if (text[i] === '\\') i += 2;
        else i++;
      }
      continue;
    }
    if (c === '(') depthParen++;
    else if (c === ')') depthParen = Math.max(0, depthParen - 1);
    else if (c === '{') depthBrace++;
    else if (c === '}') depthBrace = Math.max(0, depthBrace - 1);
    else if (c === '[') depthBracket++;
    else if (c === ']') depthBracket = Math.max(0, depthBracket - 1);
    else if (c === ',' && depthParen === 0 && depthBrace === 0 && depthBracket === 0) {
      parts.push(text.slice(start, i).trim());
      start = i + 1;
    }
  }
  const tail = text.slice(start).trim();
  if (tail) parts.push(tail);
  return parts;
}

function escapeRe(value) {
  return value.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

function maskStringsPreservingOffsets(text) {
  const chars = text.split('');
  for (const lit of stringLiterals(text)) {
    for (let i = lit.start; i < lit.end && i < chars.length; i++) {
      if (chars[i] !== '\n') chars[i] = ' ';
    }
  }
  return chars.join('');
}

function unquoteModuleExportName(token) {
  const trimmed = token?.trim() ?? '';
  const quoted = trimmed.match(/^(['"])([\s\S]*)\1$/);
  return quoted ? decodeJsEscapes(quoted[2]) : trimmed;
}

function parseImportExportSpecifiers(braceInner) {
  const items = [];
  for (const raw of splitTopLevelCommas(braceInner)) {
    const item = raw.trim();
    if (!item) continue;
    const asMatch = item.match(/^([\s\S]+?)\s+as\s+([\s\S]+)$/);
    const imported = unquoteModuleExportName(asMatch ? asMatch[1] : item);
    const local = unquoteModuleExportName(asMatch ? asMatch[2] : item);
    if (imported && local) items.push({ imported, local });
  }
  return items;
}

function parseDestructureEntries(braceInner) {
  const entries = [];
  for (const raw of splitTopLevelCommas(braceInner)) {
    const item = raw.trim();
    if (!item) continue;
    if (item.startsWith('...')) {
      const rest = item.slice(3).trim();
      if (/^[A-Za-z0-9_$]+$/.test(rest)) entries.push({ rest });
      continue;
    }
    const colonIdx = item.indexOf(':');
    const eqIdx = item.indexOf('=');
    if (colonIdx > 0 && (eqIdx < 0 || colonIdx < eqIdx)) {
      const imported = unquoteModuleExportName(item.slice(0, colonIdx));
      const local = item.slice(colonIdx + 1).split('=')[0].trim();
      if (imported && /^[A-Za-z0-9_$]+$/.test(local)) entries.push({ imported, local });
    } else {
      const local = item.split('=')[0].trim();
      if (/^[A-Za-z0-9_$]+$/.test(local)) entries.push({ imported: local, local });
    }
  }
  return entries;
}

function resolveRelModule(fromMod, spec) {
  if (!spec.startsWith('.')) return null;
  return posix.normalize(posix.join(posix.dirname(fromMod), spec));
}

function extractFlagLiterals(text) {
  const out = [];
  for (const m of text.matchAll(/(['"`])([^'"`\r\n\\]*(?:\\.[^'"`\r\n\\]*)*)\1/g)) {
    if (m[1] === '`' && m[2].includes('${')) continue;
    const decoded = decodeJsEscapes(m[2]);
    if (/^--[a-z0-9-]+$/.test(decoded)) out.push(decoded);
  }
  return out;
}

function collectFlagBindings(text, inherited = new Map()) {
  const map = new Map(inherited);
  for (const m of text.matchAll(/\b(?:const|let|var)\s+([A-Za-z0-9_$]+)\s*=\s*(['"`])([^'"`\r\n\\]*(?:\\.[^'"`\r\n\\]*)*)\2/g)) {
    const decoded = decodeJsEscapes(m[3]);
    if (/^--[a-z0-9-]+$/.test(decoded)) map.set(m[1], [decoded]);
  }
  const initPattern = /\b(?:const|let|var)\s+([A-Za-z0-9_$]+)\s*=\s*(?:new\s+(?:Set|Map)\s*\(\s*)?(?:Object\.freeze\s*\(\s*)?([\[{])/g;
  let m;
  while ((m = initPattern.exec(text)) !== null) {
    const open = m.index + m[0].length - 1;
    const close = skipBalanced(text, open, m[2], m[2] === '[' ? ']' : '}');
    const flags = extractFlagLiterals(text.slice(open + 1, close - 1));
    if (flags.length > 0) map.set(m[1], flags);
  }
  let changed = true;
  while (changed) {
    changed = false;
    for (const aliasMatch of text.matchAll(/\b(?:const|let|var)\s+([A-Za-z0-9_$]+)\s*=\s*([A-Za-z0-9_$]+(?:\.[A-Za-z0-9_$]+)?)\s*(?:\[|;|\n|$)/g)) {
      if (!map.has(aliasMatch[1]) && map.has(aliasMatch[2])) {
        map.set(aliasMatch[1], map.get(aliasMatch[2]));
        changed = true;
      }
    }
  }
  return map;
}

function expandScopeModuleBindings(text, modPath, initialNs, initialFn, localFunctions = new Map(), sliceNs = new Map()) {
  const nsMap = new Map(initialNs);
  const fnMap = new Map(initialFn);
  const handledImportOffsets = new Set();

  for (const m of text.matchAll(/(?:(?:const|let|var)\s+)?([A-Za-z0-9_$]+)\s*=\s*(?:await\s+)?(import|req|require)\s*\(\s*['"]([^'"]+)['"]\s*\)/g)) {
    handledImportOffsets.add(m.index + m[0].indexOf(m[2]));
    const target = resolveRelModule(modPath, m[3]);
    if (target) nsMap.set(m[1], target);
  }
  for (const m of text.matchAll(/(?:(?:const|let|var)\s+)?\{([^{}]*)\}\s*=\s*(?:await\s+)?(import|req|require)\s*\(\s*['"]([^'"]+)['"]\s*\)/g)) {
    handledImportOffsets.add(m.index + m[0].indexOf(m[2]));
    const target = resolveRelModule(modPath, m[3]);
    if (!target) continue;
    for (const entry of parseDestructureEntries(m[1])) {
      if (entry.rest) nsMap.set(entry.rest, target);
      else fnMap.set(entry.local, { mod: target, fn: entry.imported });
    }
  }
  for (const m of text.matchAll(/\b(import|req|require)\s*\(\s*['"]([^'"]+)['"]\s*\)\s*\.\s*then\s*\(\s*(?:async\s+)?(?:\(\s*\{([^{}]*)\}\s*\)|(?:\(\s*)?([A-Za-z0-9_$]+)\s*\)?)\s*=>/g)) {
    handledImportOffsets.add(m.index + m[0].indexOf(m[1]));
    const target = resolveRelModule(modPath, m[2]);
    if (!target) continue;
    if (m[3] !== undefined) {
      for (const entry of parseDestructureEntries(m[3])) {
        if (entry.rest) nsMap.set(entry.rest, target);
        else fnMap.set(entry.local, { mod: target, fn: entry.imported });
      }
    } else if (m[4]) {
      nsMap.set(m[4], target);
    }
  }
  for (const [sliceFnName, target] of sliceNs) {
    const escapedSlice = escapeRe(sliceFnName);
    for (const m of text.matchAll(new RegExp(`(?:(?:const|let|var)\\s+)?([A-Za-z0-9_$]+)\\s*=\\s*(?:await\\s+)?${escapedSlice}\\s*\\(\\s*\\)`, 'g'))) {
      nsMap.set(m[1], target);
    }
    for (const m of text.matchAll(new RegExp(`(?:(?:const|let|var)\\s+)?\\{([^{}]*)\\}\\s*=\\s*(?:await\\s+)?${escapedSlice}\\s*\\(\\s*\\)`, 'g'))) {
      for (const entry of parseDestructureEntries(m[1])) {
        if (entry.rest) nsMap.set(entry.rest, target);
        else fnMap.set(entry.local, { mod: target, fn: entry.imported });
      }
    }
  }

  let changed = true;
  while (changed) {
    changed = false;
    for (const m of text.matchAll(/\b(?:(?:const|let|var)\s+)?([A-Za-z0-9_$]+)\s*=\s*([A-Za-z0-9_$]+)(?=\s*[;,\n)])/g)) {
      const [, lhs, rhs] = m;
      if (nsMap.has(rhs) && !nsMap.has(lhs)) {
        nsMap.set(lhs, nsMap.get(rhs));
        changed = true;
      } else if (!fnMap.has(lhs) && !localFunctions.has(lhs)) {
        if (localFunctions.has(rhs)) {
          fnMap.set(lhs, { mod: modPath, fn: rhs });
          changed = true;
        } else if (fnMap.has(rhs)) {
          fnMap.set(lhs, fnMap.get(rhs));
          changed = true;
        }
      }
    }
    for (const [nsVar, target] of [...nsMap.entries()]) {
      const escNs = escapeRe(nsVar);
      for (const m of text.matchAll(new RegExp(`\\{([^{}]*)\\}\\s*=\\s*${escNs}\\b`, 'g'))) {
        for (const entry of parseDestructureEntries(m[1])) {
          if (entry.rest && !nsMap.has(entry.rest)) {
            nsMap.set(entry.rest, target);
            changed = true;
          } else if (entry.local && !fnMap.has(entry.local)) {
            fnMap.set(entry.local, { mod: target, fn: entry.imported });
            changed = true;
          }
        }
      }
      for (const m of text.matchAll(new RegExp(`\\b(?:(?:const|let|var)\\s+)?([A-Za-z0-9_$]+)\\s*=\\s*${escNs}\\s*(?:\\?\\.)?(?:\\.\\s*([A-Za-z0-9_$]+)|\\s*\\[\\s*(['"\`])([^'"\`\\r\\n\\\\]+)\\3\\s*\\])`, 'g'))) {
        const prop = m[2] ?? decodeJsEscapes(m[4]);
        if (prop && !fnMap.has(m[1])) {
          fnMap.set(m[1], { mod: target, fn: prop });
          changed = true;
        }
      }
    }
  }
  return { nsMap, fnMap, handledImportOffsets };
}

function parseRuntimeModuleInfo(modPath, rawSource) {
  const source = stripCommentsPreservingLines(rawSource);
  const masked = maskStringsPreservingOffsets(source);
  const importedFn = new Map();
  const importedNs = new Map();
  const reExportStars = [];
  const reExportNs = new Map();
  const handledStaticImportOffsets = new Set();
  const handledReExportOffsets = new Set();

  // Side-effect static imports: import './setup.mjs'
  for (const m of source.matchAll(/(?<![.\w$])import\s*['"]([^'"]+)['"]/g)) {
    handledStaticImportOffsets.add(m.index);
  }
  // Combined default + named static imports: import fallback, { a, b as c } from './mod.mjs'
  for (const m of source.matchAll(/(?<![.\w$])import\s+([A-Za-z0-9_$]+)\s*,\s*\{([^{}]*)\}\s*from\s*['"]([^'"]+)['"]/g)) {
    handledStaticImportOffsets.add(m.index);
    const target = resolveRelModule(modPath, m[3]);
    if (!target) continue;
    importedFn.set(m[1], { mod: target, fn: 'default' });
    for (const spec of parseImportExportSpecifiers(m[2])) {
      importedFn.set(spec.local, { mod: target, fn: spec.imported });
    }
  }
  // Combined default + namespace static imports: import fallback, * as ns from './mod.mjs'
  for (const m of source.matchAll(/(?<![.\w$])import\s+([A-Za-z0-9_$]+)\s*,\s*\*\s*as\s+([A-Za-z0-9_$]+)\s+from\s*['"]([^'"]+)['"]/g)) {
    handledStaticImportOffsets.add(m.index);
    const target = resolveRelModule(modPath, m[3]);
    if (!target) continue;
    importedFn.set(m[1], { mod: target, fn: 'default' });
    importedNs.set(m[2], target);
  }
  // Default-only static imports: import fallback from './mod.mjs'
  for (const m of source.matchAll(/(?<![.\w$])import\s+([A-Za-z0-9_$]+)\s+from\s*['"]([^'"]+)['"]/g)) {
    handledStaticImportOffsets.add(m.index);
    const target = resolveRelModule(modPath, m[2]);
    if (target) importedFn.set(m[1], { mod: target, fn: 'default' });
  }
  // Namespace-only static imports: import * as ns from './mod.mjs'
  for (const m of source.matchAll(/(?<![.\w$])import\s*\*\s*as\s+([A-Za-z0-9_$]+)\s+from\s*['"]([^'"]+)['"]/g)) {
    handledStaticImportOffsets.add(m.index);
    const target = resolveRelModule(modPath, m[2]);
    if (target) importedNs.set(m[1], target);
  }
  // Named-only static imports: import { a, b as c } from './mod.mjs'
  for (const m of source.matchAll(/(?<![.\w$])import\s*\{([^{}]*)\}\s*from\s*['"]([^'"]+)['"]/g)) {
    handledStaticImportOffsets.add(m.index);
    const target = resolveRelModule(modPath, m[2]);
    if (!target) continue;
    for (const spec of parseImportExportSpecifiers(m[1])) {
      importedFn.set(spec.local, { mod: target, fn: spec.imported });
    }
  }

  // Fail closed on any unrecognized static import syntax anywhere in the module.
  for (const hit of masked.matchAll(/(?<![.\w$])import\b/g)) {
    const tail = masked.slice(hit.index + 6);
    if (/^\s*(?:\.\s*meta\b|\(|:)/.test(tail)) continue;
    if (!handledStaticImportOffsets.has(hit.index)) {
      assert.fail(`SEAM26 encountered unrecognized static import syntax in ${modPath}`);
    }
  }

  // Re-export forms: export * from, export * as ns from, export { ... } from
  for (const m of source.matchAll(/(?<![.\w$])export\s*\*\s*from\s*['"]([^'"]+)['"]/g)) {
    handledReExportOffsets.add(m.index);
    const target = resolveRelModule(modPath, m[1]);
    if (target) reExportStars.push(target);
  }
  for (const m of source.matchAll(/(?<![.\w$])export\s*\*\s*as\s+([A-Za-z0-9_$]+)\s+from\s*['"]([^'"]+)['"]/g)) {
    handledReExportOffsets.add(m.index);
    const target = resolveRelModule(modPath, m[2]);
    if (target) reExportNs.set(m[1], target);
  }
  for (const m of source.matchAll(/(?<![.\w$])export\s*\{([^{}]*)\}\s*from\s*['"]([^'"]+)['"]/g)) {
    handledReExportOffsets.add(m.index);
    const target = resolveRelModule(modPath, m[2]);
    if (!target) continue;
    for (const spec of parseImportExportSpecifiers(m[1])) {
      importedFn.set(spec.local, { mod: target, fn: spec.imported });
    }
  }
  for (const hit of masked.matchAll(/(?<![.\w$])export\s+(?:\*(?:\s+as\s+[A-Za-z0-9_$]+)?|\{[^{}]*\})\s+from\b/g)) {
    if (!handledReExportOffsets.has(hit.index)) {
      assert.fail(`SEAM26 encountered unrecognized re-export syntax in ${modPath}`);
    }
  }

  const defaultConstMatch = source.match(/\bexport\s+default\s+([A-Za-z0-9_$]+)\s*;?/);
  const defaultExportBinding = defaultConstMatch ? defaultConstMatch[1] : null;

  const functions = new Map();
  const sliceNs = new Map();
  const fnDecl = /^\s*(?:export\s+(?:default\s+)?)?(?:async\s+)?function(?:\s*\*)?(?:\s+([A-Za-z0-9_$]+))?\s*\(/gm;
  let match;
  while ((match = fnDecl.exec(source)) !== null) {
    const isDefault = /\bexport\s+default\b/.test(match[0]);
    const name = match[1] ?? (isDefault ? 'default' : null);
    if (!name) continue;
    const openParen = source.indexOf('(', match.index);
    const closeParen = skipBalanced(source, openParen, '(', ')');
    const paramsText = source.slice(openParen + 1, closeParen - 1);
    const rest = source.slice(closeParen);
    const braceOffset = rest.search(/\{/);
    if (braceOffset < 0) continue;
    const openBrace = closeParen + braceOffset;
    const closeBrace = skipBalanced(source, openBrace, '{', '}');
    const body = source.slice(openBrace + 1, closeBrace - 1);
    const entry = { name, params: splitTopLevelCommas(paramsText), body };
    functions.set(name, entry);
    if (isDefault) functions.set('default', entry);
    const sliceHit = entry.params.length === 0
      ? body.match(/^\s*return\s+\(?\s*(?:[A-Za-z0-9_$]+\s*\?\?=\s*)?(?:await\s+)?(?:import|req|require)\s*\(\s*['"]([^'"]+)['"]\s*\)\s*\)?\s*;?\s*$/)
      : null;
    if (sliceHit) {
      const target = resolveRelModule(modPath, sliceHit[1]);
      if (target) sliceNs.set(name, target);
    }
  }

  // Function expressions assigned to variables or default export: export const fn = function(...) { ... }
  const fnExprDecl = /^\s*(?:(?:export\s+)?(?:const|let|var)\s+([A-Za-z0-9_$]+)\s*=\s*|export\s+default\s+)(?:async\s+)?function(?:\s*\*)?(?:\s+[A-Za-z0-9_$]+)?\s*\(/gm;
  while ((match = fnExprDecl.exec(source)) !== null) {
    const isDefaultExpr = /\bexport\s+default\b/.test(match[0]);
    const name = match[1] ?? (isDefaultExpr ? 'default' : null);
    if (!name || functions.has(name)) continue;
    const openParen = match.index + match[0].length - 1;
    const closeParen = skipBalanced(source, openParen, '(', ')');
    const paramsText = source.slice(openParen + 1, closeParen - 1);
    const rest = source.slice(closeParen);
    const braceOffset = rest.search(/\{/);
    if (braceOffset < 0) continue;
    const openBrace = closeParen + braceOffset;
    const closeBrace = skipBalanced(source, openBrace, '{', '}');
    const entry = { name, params: splitTopLevelCommas(paramsText), body: source.slice(openBrace + 1, closeBrace - 1) };
    functions.set(name, entry);
    if (isDefaultExpr) functions.set('default', entry);
  }

  const arrowPrefix = /^\s*(?:(?:export\s+)?(?:const|let|var)\s+([A-Za-z0-9_$]+)\s*=\s*|export\s+default\s+)(?:async\s+)?/gm;
  while ((match = arrowPrefix.exec(source)) !== null) {
    const isDefaultArrow = /\bexport\s+default\b/.test(match[0]);
    const name = match[1] ?? (isDefaultArrow ? 'default' : null);
    if (!name || functions.has(name)) continue;
    let cursor = match.index + match[0].length;
    let paramsText = '';
    if (source[cursor] === '(') {
      const closeParen = skipBalanced(source, cursor, '(', ')');
      paramsText = source.slice(cursor + 1, closeParen - 1);
      cursor = closeParen;
    } else {
      const idHit = source.slice(cursor).match(/^([A-Za-z0-9_$]+)/);
      if (!idHit) continue;
      paramsText = idHit[1];
      cursor += idHit[1].length;
    }
    const arrowHit = source.slice(cursor).match(/^\s*=>\s*/);
    if (!arrowHit) continue;
    const bodyStart = cursor + arrowHit[0].length;
    let bodyEnd;
    if (source[bodyStart] === '{') {
      bodyEnd = skipBalanced(source, bodyStart, '{', '}');
    } else {
      const semi = source.indexOf(';', bodyStart);
      const nl = source.indexOf('\n', bodyStart);
      bodyEnd = semi >= 0 ? semi : (nl >= 0 ? nl : source.length);
    }
    const entry = { name, params: splitTopLevelCommas(paramsText), body: source.slice(bodyStart, bodyEnd) };
    functions.set(name, entry);
    if (isDefaultArrow) functions.set('default', entry);
  }

  const classDecl = /^\s*(?:export\s+(?:default\s+)?)?class\s+([A-Za-z0-9_$]+)/gm;
  while ((match = classDecl.exec(source)) !== null) {
    const className = match[1];
    const bracePos = source.indexOf('{', match.index);
    if (bracePos < 0) continue;
    const closeBrace = skipBalanced(source, bracePos, '{', '}');
    const classBody = source.slice(bracePos + 1, closeBrace - 1);
    const ctorHit = classBody.match(/\bconstructor\s*\(/);
    if (ctorHit) {
      const openParen = bracePos + 1 + ctorHit.index + ctorHit[0].length - 1;
      const closeParen = skipBalanced(source, openParen, '(', ')');
      const ctorBrace = source.indexOf('{', closeParen);
      const ctorClose = ctorBrace >= 0 ? skipBalanced(source, ctorBrace, '{', '}') : closeBrace;
      functions.set(className, {
        name: className,
        params: splitTopLevelCommas(source.slice(openParen + 1, closeParen - 1)),
        body: ctorBrace >= 0 ? source.slice(ctorBrace + 1, ctorClose - 1) : classBody,
      });
    } else {
      functions.set(className, { name: className, params: [], body: classBody });
    }
  }

  const expandedModuleScope = expandScopeModuleBindings(source, modPath, importedNs, importedFn, functions, sliceNs);
  for (const [k, v] of expandedModuleScope.nsMap) importedNs.set(k, v);
  for (const [k, v] of expandedModuleScope.fnMap) importedFn.set(k, v);

  const flagBindings = collectFlagBindings(source);
  if (defaultExportBinding) {
    if (functions.has(defaultExportBinding)) functions.set('default', functions.get(defaultExportBinding));
    else if (importedFn.has(defaultExportBinding)) importedFn.set('default', importedFn.get(defaultExportBinding));
    if (flagBindings.has(defaultExportBinding)) flagBindings.set('default', flagBindings.get(defaultExportBinding));
    if (importedNs.has(defaultExportBinding)) reExportNs.set('default', importedNs.get(defaultExportBinding));
  }
  for (const m of source.matchAll(/(?<![.\w$])export\s*\{([^{}]*)\}(?!\s*from\b)/g)) {
    for (const spec of parseImportExportSpecifiers(m[1])) {
      const local = spec.imported;
      const exported = spec.local;
      if (local && exported && local !== exported) {
        if (functions.has(local)) functions.set(exported, functions.get(local));
        else if (importedFn.has(local)) importedFn.set(exported, importedFn.get(local));
        if (flagBindings.has(local)) flagBindings.set(exported, flagBindings.get(local));
        if (importedNs.has(local)) reExportNs.set(exported, importedNs.get(local));
      } else if (local && importedNs.has(local)) {
        reExportNs.set(local, importedNs.get(local));
      }
    }
  }
  return { source, importedFn, importedNs, sliceNs, reExportStars, reExportNs, functions, flagBindings };
}

function mergeContainerMap(target, varName, props) {
  let set = target.get(varName);
  let changed = false;
  if (!set) {
    set = new Set();
    target.set(varName, set);
  }
  for (const p of props) {
    if (!set.has(p)) {
      set.add(p);
      changed = true;
    }
  }
  return changed;
}

function extractOptionsAliasesFromParam(paramSpec, taintKind, propNames = ['options']) {
  const direct = new Set();
  const containers = new Map();
  const paramFlags = new Set();
  if (!paramSpec) return { direct, containers, paramFlags };
  const lhs = paramSpec.trim();
  if (taintKind === 'direct') {
    if (lhs.startsWith('{')) {
      const close = skipBalanced(lhs, 0, '{', '}');
      for (const f of extractFlagLiterals(lhs.slice(1, close - 1))) paramFlags.add(f);
    } else if (/^[A-Za-z0-9_$]+/.test(lhs)) {
      direct.add(lhs.match(/^[A-Za-z0-9_$]+/)[0]);
    }
    return { direct, containers, paramFlags };
  }
  if (lhs.startsWith('{')) {
    const close = skipBalanced(lhs, 0, '{', '}');
    const inner = lhs.slice(1, close - 1);
    for (const part of splitTopLevelCommas(inner)) {
      const colonIdx = part.indexOf(':');
      const eqIdx = part.indexOf('=');
      if (colonIdx > 0 && (eqIdx < 0 || colonIdx < eqIdx)) {
        const key = part.slice(0, colonIdx).trim();
        const rhs = part.slice(colonIdx + 1).trim();
        if (!propNames.includes(key)) continue;
        if (rhs.startsWith('{')) {
          const subClose = skipBalanced(rhs, 0, '{', '}');
          for (const f of extractFlagLiterals(rhs.slice(1, subClose - 1))) paramFlags.add(f);
        } else {
          const local = rhs.split('=')[0].trim();
          if (/^[A-Za-z0-9_$]+$/.test(local)) direct.add(local);
        }
      } else {
        const key = part.split('=')[0].trim();
        if (propNames.includes(key) && /^[A-Za-z0-9_$]+$/.test(key)) direct.add(key);
      }
    }
  } else if (/^[A-Za-z0-9_$]+/.test(lhs)) {
    mergeContainerMap(containers, lhs.match(/^[A-Za-z0-9_$]+/)[0], propNames);
  }
  return { direct, containers, paramFlags };
}

function expandBodyAliases(body, initialDirect, initialContainers) {
  const direct = new Set(initialDirect);
  const containers = new Map();
  for (const [k, props] of initialContainers) mergeContainerMap(containers, k, props);

  let changed = true;
  while (changed) {
    changed = false;
    for (const [c, props] of [...containers.entries()]) {
      const cAliasRe = new RegExp(`\\b(?:(?:const|let|var)\\s+)?([A-Za-z0-9_$]+)\\s*=\\s*(?:\\{[^{}]*\\.\\.\\.${c}\\b[^{}]*\\}|Object\\.assign\\s*\\(\\s*\\{\\s*\\}\\s*,\\s*${c}\\b[^)]*\\)|structuredClone\\s*\\(\\s*${c}\\b\\s*\\)|${c}\\b\\s*(?:\\?\\?\\s*\\{\\s*\\})?(?=\\s*[;,\\n)]))`, 'g');
      for (const m of body.matchAll(cAliasRe)) {
        if (mergeContainerMap(containers, m[1], props)) changed = true;
      }
      for (const prop of props) {
        for (const m of body.matchAll(new RegExp(`\\b(?:(?:const|let|var)\\s+)?([A-Za-z0-9_$]+)\\s*=\\s*(?:\\{[^{}]*\\.\\.\\.\\(?${c}\\s*(?:\\?\\.)?\\.\\s*${prop}\\b[^{}]*\\}|${c}\\s*(?:\\?\\.)?\\.\\s*${prop}\\b)`, 'g'))) {
          if (!direct.has(m[1])) { direct.add(m[1]); changed = true; }
        }
        for (const m of body.matchAll(new RegExp(`\\b(?:(?:const|let|var)\\s+)?([A-Za-z0-9_$]+)\\s*=\\s*${c}\\s*(?:\\?\\.)?\\s*\\[\\s*['"\`]${prop}['"\`]\\s*\\]`, 'g'))) {
          if (!direct.has(m[1])) { direct.add(m[1]); changed = true; }
        }
      }
      for (const m of body.matchAll(new RegExp(`\\{([^{}]*)\\}\\s*=\\s*${c}\\b`, 'g'))) {
        for (const item of splitTopLevelCommas(m[1])) {
          const clean = item.split('=')[0].trim();
          const [key, localRaw] = clean.split(':').map(s => s.trim());
          const local = localRaw ?? key;
          if (props.has(key) && /^[A-Za-z0-9_$]+$/.test(local) && !direct.has(local)) {
            direct.add(local);
            changed = true;
          }
        }
      }
    }
    for (const a of [...direct]) {
      const aliasAssign = new RegExp(`\\b(?:(?:const|let|var)\\s+)?([A-Za-z0-9_$]+)\\s*=\\s*(?:\\{[^{}]*\\.\\.\\.${a}\\b[^{}]*\\}|Object\\.assign\\s*\\(\\s*\\{\\s*\\}\\s*,\\s*${a}\\b[^)]*\\)|structuredClone\\s*\\(\\s*${a}\\b\\s*\\)|${a}\\b\\s*(?:\\?\\?\\s*\\{\\s*\\})?)`, 'g');
      for (const m of body.matchAll(aliasAssign)) {
        if (!direct.has(m[1])) { direct.add(m[1]); changed = true; }
      }
      for (const m of body.matchAll(/\b(?:const|let|var)\s+([A-Za-z0-9_$]+)\s*=\s*\{([^{}]*)\}/g)) {
        for (const item of splitTopLevelCommas(m[2])) {
          const kv = item.split(':').map(s => s.trim());
          if (kv.length === 1 && kv[0] === a) {
            if (mergeContainerMap(containers, m[1], [a])) changed = true;
          } else if (kv.length === 2 && kv[1] === a && /^[A-Za-z0-9_$]+$/.test(kv[0])) {
            if (mergeContainerMap(containers, m[1], [kv[0]])) changed = true;
          }
        }
      }
      for (const m of body.matchAll(new RegExp(`\\b([A-Za-z0-9_$]+)\\s*\\.\\s*([A-Za-z0-9_$]+)\\s*=\\s*${a}\\b`, 'g'))) {
        if (mergeContainerMap(containers, m[1], [m[2]])) changed = true;
      }
    }
  }
  return { direct, containers };
}

function buildIterVarBindings(body, baseBindings) {
  const bindings = collectFlagBindings(body, baseBindings);
  const iterVars = new Map(bindings);
  for (const m of body.matchAll(/\[([\s\S]*?)\]\s*\.\s*(?:some|every|filter|map|find|forEach)\s*\(\s*(?:\(\s*)?([A-Za-z0-9_$]+)/g)) {
    const list = extractFlagLiterals(m[1]);
    if (list.length > 0) iterVars.set(m[2], [...(iterVars.get(m[2]) ?? []), ...list]);
  }
  for (const m of body.matchAll(/\b([A-Za-z0-9_$]+(?:\.[A-Za-z0-9_$]+)?)\s*\.\s*(?:some|every|filter|map|find|forEach)\s*\(\s*(?:\(\s*)?([A-Za-z0-9_$]+)/g)) {
    if (bindings.has(m[1])) iterVars.set(m[2], [...(iterVars.get(m[2]) ?? []), ...bindings.get(m[1])]);
  }
  for (const m of body.matchAll(/\bfor\s*\(\s*(?:const|let|var)\s+([A-Za-z0-9_$]+)\s+of\s+(?:\[([\s\S]*?)\]|([A-Za-z0-9_$]+(?:\.[A-Za-z0-9_$]+)?))\s*\)/g)) {
    const list = m[2] !== undefined ? extractFlagLiterals(m[2]) : (bindings.get(m[3]) ?? []);
    if (list.length > 0) iterVars.set(m[1], [...(iterVars.get(m[1]) ?? []), ...list]);
  }
  return iterVars;
}

function extractFlagsFromBody(body, aliases, containers, baseBindings) {
  const flags = new Set();
  const iterVars = buildIterVarBindings(body, baseBindings);
  const resolveExprFlags = textSlice => {
    for (const f of extractFlagLiterals(textSlice)) flags.add(f);
    for (const id of textSlice.matchAll(/\b([A-Za-z0-9_$]+(?:\.[A-Za-z0-9_$]+)?)\b/g)) {
      for (const f of iterVars.get(id[1]) ?? []) flags.add(f);
    }
  };

  const targetExprs = [...aliases].map(a => `\\b${a}`);
  for (const [c, props] of containers.entries()) {
    for (const prop of props) {
      targetExprs.push(`\\b${c}\\s*(?:\\?\\.)?\\.\\s*${prop}`);
      targetExprs.push(`\\b${c}\\s*(?:\\?\\.)?\\s*\\[\\s*['"\`]${prop}['"\`]\\s*\\]`);
    }
  }

  for (const expr of targetExprs) {
    const bracketRe = new RegExp(`${expr}\\s*(?:\\?\\.)?\\s*\\[`, 'g');
    let m;
    while ((m = bracketRe.exec(body)) !== null) {
      const open = m.index + m[0].length - 1;
      const close = skipBalanced(body, open, '[', ']');
      resolveExprFlags(body.slice(open + 1, close - 1));
    }
    const callKeyRe = new RegExp(`(?:Object\\.hasOwn|Reflect\\.get|(?:Object\\.prototype\\.)?hasOwnProperty\\.call)\\s*\\(\\s*${expr}\\s*,`, 'g');
    while ((m = callKeyRe.exec(body)) !== null) {
      const open = body.lastIndexOf('(', m.index + m[0].length);
      const close = skipBalanced(body, open, '(', ')');
      const args = splitTopLevelCommas(body.slice(open + 1, close - 1));
      if (args[1]) resolveExprFlags(args[1]);
    }
    const methodHasOwnRe = new RegExp(`${expr}\\s*(?:\\?\\.)?\\.\\s*hasOwnProperty\\s*\\(`, 'g');
    while ((m = methodHasOwnRe.exec(body)) !== null) {
      const open = m.index + m[0].length - 1;
      const close = skipBalanced(body, open, '(', ')');
      resolveExprFlags(body.slice(open + 1, close - 1));
    }
    for (const inHit of body.matchAll(new RegExp(`(?:(['"\`])([^'"\`\\r\\n\\\\]*(?:\\\\.[^'"\`\\r\\n\\\\]*)*)\\1|\\b([A-Za-z0-9_$]+(?:\\.[A-Za-z0-9_$]+)?))\\s+in\\s+${expr}\\b`, 'g'))) {
      if (inHit[2] !== undefined) {
        const decoded = decodeJsEscapes(inHit[2]);
        if (/^--[a-z0-9-]+$/.test(decoded)) flags.add(decoded);
      } else if (inHit[3]) {
        resolveExprFlags(inHit[3]);
      }
    }
    for (const dHit of body.matchAll(new RegExp(`\\{([^{}]*)\\}\\s*=\\s*${expr}\\b`, 'g'))) {
      for (const f of extractFlagLiterals(dHit[1])) flags.add(f);
    }
    const keysCbRe = new RegExp(`(?:Object\\.(?:keys|entries)|Reflect\\.ownKeys)\\s*\\(\\s*${expr}\\s*\\)\\s*\\.\\s*(?:some|every|filter|map|find|forEach)\\s*\\(`, 'g');
    while ((m = keysCbRe.exec(body)) !== null) {
      const open = m.index + m[0].length - 1;
      const close = skipBalanced(body, open, '(', ')');
      resolveExprFlags(body.slice(open + 1, close - 1));
    }
    const keysLoopRe = new RegExp(`\\bfor\\s*\\([^)]*(?:\\bin\\s+${expr}\\b|\\bof\\s+(?:Object\\.(?:keys|entries)|Reflect\\.ownKeys)\\s*\\(\\s*${expr}\\s*\\))\\s*\\)\\s*\\{`, 'g');
    while ((m = keysLoopRe.exec(body)) !== null) {
      const open = m.index + m[0].length - 1;
      const close = skipBalanced(body, open, '{', '}');
      resolveExprFlags(body.slice(open + 1, close - 1));
    }
  }
  return { flags, iterVars };
}

function findCallEdges(body, modPath, fnName, modInfo, aliases, containers, iterVars, resolveExportedNamespace) {
  const edges = [];
  const seededNs = new Map(modInfo.importedNs);
  const seededFn = new Map(modInfo.importedFn);
  if (resolveExportedNamespace) {
    for (const [localName, target] of modInfo.importedFn) {
      const nsTarget = resolveExportedNamespace(target.mod, target.fn);
      if (nsTarget) seededNs.set(localName, nsTarget);
    }
  }
  const { nsMap: localNs, fnMap: localImportedFn, handledImportOffsets } = expandScopeModuleBindings(
    body,
    modPath,
    seededNs,
    seededFn,
    modInfo.functions,
    modInfo.sliceNs,
  );
  if (resolveExportedNamespace) {
    let nsChanged = true;
    while (nsChanged) {
      nsChanged = false;
      for (const [localName, target] of [...localImportedFn.entries()]) {
        if (localNs.has(localName)) continue;
        const nsTarget = resolveExportedNamespace(target.mod, target.fn);
        if (nsTarget) {
          localNs.set(localName, nsTarget);
          nsChanged = true;
        }
      }
      if (nsChanged) {
        const reexpanded = expandScopeModuleBindings(body, modPath, localNs, localImportedFn, modInfo.functions, modInfo.sliceNs);
        for (const [k, v] of reexpanded.nsMap) localNs.set(k, v);
        for (const [k, v] of reexpanded.fnMap) localImportedFn.set(k, v);
      }
    }
  }

  const classifyArgs = argsList => {
    const argTaints = [];
    const argFlagValues = [];
    for (let idx = 0; idx < argsList.length; idx++) {
      const arg = argsList[idx];
      const resolvedArgFlags = new Set(extractFlagLiterals(arg));
      if (/^[A-Za-z0-9_$]+(?:\.[A-Za-z0-9_$]+)?$/.test(arg)) {
        for (const f of iterVars.get(arg) ?? []) resolvedArgFlags.add(f);
      }
      if (resolvedArgFlags.size > 0) argFlagValues.push({ index: idx, flags: [...resolvedArgFlags] });

      let isDirect = false;
      for (const a of aliases) {
        if (arg === a || (arg.startsWith('{') && new RegExp(`\\.\\.\\.\\s*${a}\\b`).test(arg)) || (new RegExp(`\\b${a}\\b`).test(arg) && !arg.startsWith('{') && !arg.includes('['))) {
          isDirect = true;
        }
      }
      for (const [c, cProps] of containers.entries()) {
        for (const prop of cProps) {
          const propAccessRe = new RegExp(`^\\s*${c}\\s*(?:\\?\\.)?(?:\\.\\s*${prop}\\b|\\s*\\[\\s*['"\`]${prop}['"\`]\\s*\\])\\s*(?:\\?\\?\\s*\\{\\s*\\})?\\s*$`);
          const propSpreadRe = new RegExp(`\\.\\.\\.\\s*\\(?${c}\\s*(?:\\?\\.)?(?:\\.\\s*${prop}\\b|\\s*\\[\\s*['"\`]${prop}['"\`]\\s*\\])`);
          if (propAccessRe.test(arg) || (arg.startsWith('{') && propSpreadRe.test(arg))) {
            isDirect = true;
          }
        }
        if (arg === c || (arg.startsWith('{') && new RegExp(`\\.\\.\\.\\s*${c}\\b`).test(arg) && !isDirect)) {
          argTaints.push({ index: idx, kind: 'container', props: [...cProps] });
        }
      }
      if (isDirect) {
        argTaints.push({ index: idx, kind: 'direct', props: [] });
        continue;
      }
      if (arg.startsWith('{')) {
        const props = [];
        for (const item of splitTopLevelCommas(arg.slice(1, -1))) {
          const kv = item.split(':').map(s => s.trim());
          if (kv.length === 1 && aliases.has(kv[0])) props.push(kv[0]);
          else if (kv.length === 2 && [...aliases, ...containers.keys()].some(a => new RegExp(`\\b${a}\\b`).test(kv[1]))) props.push(kv[0]);
        }
        if (props.length > 0) argTaints.push({ index: idx, kind: 'container', props });
      }
    }
    return { argTaints, argFlagValues };
  };

  let m;
  const inlineImportCall = /\(\s*(?:await\s+)?(import|req|require)\s*\(\s*['"]([^'"]+)['"]\s*\)\s*\)\s*(?:\?\.)?(?:\.\s*([A-Za-z0-9_$]+)|\s*\[\s*(['"`])([^'"`\r\n\\]+)\4\s*\])\s*\(/g;
  while ((m = inlineImportCall.exec(body)) !== null) {
    handledImportOffsets.add(m.index + m[0].indexOf(m[1]));
    const targetMod = resolveRelModule(modPath, m[2]);
    const prop = m[3] ?? decodeJsEscapes(m[5]);
    if (!targetMod || !prop) continue;
    const open = m.index + m[0].length - 1;
    const close = skipBalanced(body, open, '(', ')');
    edges.push({ mod: targetMod, fn: prop, ...classifyArgs(splitTopLevelCommas(body.slice(open + 1, close - 1))) });
  }

  const masked = maskStringsPreservingOffsets(body);
  if (!modInfo.sliceNs.has(fnName)) {
    for (const dynHit of masked.matchAll(/(?<![.\w$])(import|req|require)\s*\(/g)) {
      const kwOffset = dynHit.index;
      if (handledImportOffsets.has(kwOffset)) continue;
      const open = body.indexOf('(', kwOffset);
      const close = skipBalanced(body, open, '(', ')');
      const rawArg = body.slice(open + 1, close - 1).trim();
      const litSpec = rawArg.match(/^(['"])([^'"]+)\1$/);
      if (litSpec && !litSpec[2].startsWith('.')) continue;
      assert.fail(`SEAM26 encountered unhandled dynamic ${dynHit[1]}(${rawArg}) in ${modPath}`);
    }

    // Fail closed if any module namespace variable is passed around or indexed dynamically outside tracked forms.
    for (const [nsVar, targetMod] of localNs) {
      const escNs = escapeRe(nsVar);
      for (const nsHit of masked.matchAll(new RegExp(`(?<![.\\w$])${escNs}\\b`, 'g'))) {
        const before = masked.slice(Math.max(0, nsHit.index - 40), nsHit.index);
        const after = masked.slice(nsHit.index + nsVar.length, nsHit.index + nsVar.length + 40);
        const rawAfter = body.slice(nsHit.index + nsVar.length, nsHit.index + nsVar.length + 80);
        const isDeclOrParam =
          /\b(?:const|let|var|as)\s+$/.test(before) ||
          /\.\.\.\s*$/.test(before) ||
          /^\s*=(?!=)/.test(after) ||
          /^\s*\)?\s*=>/.test(after);
        const isDestructOrAliasRhs =
          /\}\s*=\s*$/.test(before) ||
          /[A-Za-z0-9_$]\s*=\s*$/.test(before);
        const isDotAccess = /^\s*(?:\?\.)?\.\s*[A-Za-z0-9_$]+/.test(after);
        const isStaticBracketAccess = /^\s*(?:\?\.)?\s*\[\s*(['"`])[^'"`\r\n\\${]+\1\s*\]/.test(rawAfter);
        const isObjPropertyKey = /^\s*:/.test(after) && !/\?\s*[^:]*$/.test(before);
        if (!isDeclOrParam && !isDestructOrAliasRhs && !isDotAccess && !isStaticBracketAccess && !isObjPropertyKey) {
          assert.fail(`SEAM26 encountered unhandled usage of namespace ${nsVar} (${targetMod}) in ${modPath}#${fnName}`);
        }
      }
    }
  }

  const sliceCall = /\b([A-Za-z0-9_$]+)\s*\(\s*\)\s*(?:\?\.)?(?:\.\s*([A-Za-z0-9_$]+)|\s*\[\s*(['"`])([^'"`\r\n\\]+)\3\s*\])\s*\(/g;
  while ((m = sliceCall.exec(body)) !== null) {
    const targetMod = modInfo.sliceNs.get(m[1]);
    const prop = m[2] ?? decodeJsEscapes(m[4]);
    if (!targetMod || !prop) continue;
    const open = m.index + m[0].length - 1;
    const close = skipBalanced(body, open, '(', ')');
    edges.push({ mod: targetMod, fn: prop, ...classifyArgs(splitTopLevelCommas(body.slice(open + 1, close - 1))) });
  }

  const nsCall = /\b([A-Za-z0-9_$]+)\s*(?:\?\.)?(?:\.\s*([A-Za-z0-9_$]+)|\s*\[\s*(['"`])([^'"`\r\n\\]+)\3\s*\])\s*\(/g;
  while ((m = nsCall.exec(body)) !== null) {
    const targetMod = localNs.get(m[1]);
    const prop = m[2] ?? decodeJsEscapes(m[4]);
    if (!targetMod || !prop) continue;
    const open = m.index + m[0].length - 1;
    const close = skipBalanced(body, open, '(', ')');
    edges.push({ mod: targetMod, fn: prop, ...classifyArgs(splitTopLevelCommas(body.slice(open + 1, close - 1))) });
  }

  const bodyShadowedFn = new Map();
  for (const [k, v] of localImportedFn) {
    const prev = seededFn.get(k);
    if (!prev || prev.mod !== v.mod || prev.fn !== v.fn) bodyShadowedFn.set(k, v);
  }

  const directCall = /(?<![.\w$])([A-Za-z0-9_$]+)\s*\(/g;
  while ((m = directCall.exec(body)) !== null) {
    const callee = m[1];
    if (['if', 'for', 'while', 'switch', 'catch', 'function', 'return', 'import', 'require', 'req'].includes(callee)) continue;
    const target = bodyShadowedFn.get(callee)
      ?? (modInfo.functions.has(callee)
        ? { mod: modPath, fn: callee }
        : localImportedFn.get(callee));
    if (!target) continue;
    const open = m.index + m[0].length - 1;
    const close = skipBalanced(body, open, '(', ')');
    edges.push({ mod: target.mod, fn: target.fn, ...classifyArgs(splitTopLevelCommas(body.slice(open + 1, close - 1))) });
  }
  return edges;
}

const parsedRuntimeModuleCache = new Map();

function createModuleGraph(moduleSources) {
  const getMod = modPath => {
    const raw = moduleSources.get(modPath);
    if (raw === undefined) return null;
    const cacheKey = `${modPath}\0${raw}`;
    let parsed = parsedRuntimeModuleCache.get(cacheKey);
    if (!parsed) {
      parsed = parseRuntimeModuleInfo(modPath, raw);
      parsedRuntimeModuleCache.set(cacheKey, parsed);
    }
    return parsed;
  };

  const resolveExportedNamespace = (modPath, exportName, seen = new Set()) => {
    const key = `${modPath}#${exportName}`;
    if (seen.has(key)) return null;
    seen.add(key);
    const info = getMod(modPath);
    if (!info) return null;
    if (info.reExportNs.has(exportName)) return info.reExportNs.get(exportName);
    if (info.importedFn.has(exportName)) {
      const re = info.importedFn.get(exportName);
      return resolveExportedNamespace(re.mod, re.fn, seen);
    }
    for (const star of info.reExportStars) {
      const hit = resolveExportedNamespace(star, exportName, seen);
      if (hit) return hit;
    }
    return null;
  };

  const resolvedBindingsCache = new Map();
  const resolveExportedBinding = (modPath, exportName, seen = new Set()) => {
    const key = `${modPath}#${exportName}`;
    if (seen.has(key)) return null;
    seen.add(key);
    const info = getMod(modPath);
    if (!info) return null;
    if (info.flagBindings.has(exportName)) return info.flagBindings.get(exportName);
    if (info.importedFn.has(exportName)) {
      const re = info.importedFn.get(exportName);
      return resolveExportedBinding(re.mod, re.fn, seen);
    }
    for (const star of info.reExportStars) {
      const hit = resolveExportedBinding(star, exportName, seen);
      if (hit) return hit;
    }
    return null;
  };

  const getModuleBindings = modPath => {
    if (resolvedBindingsCache.has(modPath)) return resolvedBindingsCache.get(modPath);
    const info = getMod(modPath);
    if (!info) return new Map();
    const merged = new Map(info.flagBindings);
    resolvedBindingsCache.set(modPath, merged);
    for (const [localName, target] of info.importedFn) {
      const nsMod = resolveExportedNamespace(target.mod, target.fn);
      if (nsMod) {
        for (const [expName, val] of getModuleBindings(nsMod)) {
          if (!expName.includes('.')) merged.set(`${localName}.${expName}`, val);
        }
        continue;
      }
      const val = resolveExportedBinding(target.mod, target.fn);
      if (val) merged.set(localName, val);
    }
    for (const [nsName, targetMod] of info.importedNs) {
      const nsBindings = getModuleBindings(targetMod);
      for (const [expName, val] of nsBindings) {
        if (!expName.includes('.')) merged.set(`${nsName}.${expName}`, val);
      }
    }
    for (const star of info.reExportStars) {
      for (const [expName, val] of getModuleBindings(star)) {
        if (!expName.includes('.') && !merged.has(expName)) merged.set(expName, val);
      }
    }
    const propagated = collectFlagBindings(info.source, merged);
    resolvedBindingsCache.set(modPath, propagated);
    return propagated;
  };

  const augmentFunctionBodyBindings = (modPath, body, base) => {
    const info = getMod(modPath);
    const out = new Map(base);
    if (!info) return out;
    const { nsMap, fnMap } = expandScopeModuleBindings(body, modPath, info.importedNs, info.importedFn, info.functions, info.sliceNs);
    for (const [nsName, targetMod] of nsMap) {
      for (const [expName, val] of getModuleBindings(targetMod)) {
        if (!expName.includes('.')) out.set(`${nsName}.${expName}`, val);
      }
    }
    for (const [localName, target] of fnMap) {
      const val = resolveExportedBinding(target.mod, target.fn);
      if (val) out.set(localName, val);
    }
    return out;
  };

  const resolveTargetFn = (modPath, fnName, seen = new Set()) => {
    const key = `${modPath}#${fnName}`;
    if (seen.has(key)) return null;
    seen.add(key);
    const info = getMod(modPath);
    if (!info) return null;
    if (info.functions.has(fnName)) return { mod: modPath, fn: fnName, info: info.functions.get(fnName) };
    if (info.importedFn.has(fnName)) {
      const re = info.importedFn.get(fnName);
      return resolveTargetFn(re.mod, re.fn, seen);
    }
    for (const star of info.reExportStars) {
      const hit = resolveTargetFn(star, fnName, seen);
      if (hit) return hit;
    }
    return null;
  };

  return { getMod, getModuleBindings, augmentFunctionBodyBindings, resolveTargetFn, resolveExportedNamespace };
}

function extractRuntimeCommandOptions(moduleSources, entryPoints) {
  const { getMod, getModuleBindings, augmentFunctionBodyBindings, resolveTargetFn, resolveExportedNamespace } = createModuleGraph(moduleSources);

  // Ensure every module in moduleSources satisfies the static import / re-export grammar guard up front.
  for (const modPath of moduleSources.keys()) getMod(modPath);

  const state = new Map();
  const queue = [];
  const flags = new Set();

  const seed = (mod, fn, addDirect, addContainers, addParamFlags = new Map()) => {
    const resolved = resolveTargetFn(mod, fn);
    if (!resolved) return;
    const k = `${resolved.mod}#${resolved.fn}`;
    let cur = state.get(k);
    let changed = false;
    if (!cur) {
      cur = { mod: resolved.mod, fn: resolved.fn, direct: new Set(), containers: new Map(), paramFlags: new Map() };
      state.set(k, cur);
      changed = true;
    }
    for (const d of addDirect) if (!cur.direct.has(d)) { cur.direct.add(d); changed = true; }
    for (const [c, props] of addContainers.entries()) {
      if (mergeContainerMap(cur.containers, c, props)) changed = true;
    }
    for (const [paramName, list] of addParamFlags) {
      const existing = new Set(cur.paramFlags.get(paramName) ?? []);
      for (const f of list) {
        if (!existing.has(f)) {
          existing.add(f);
          changed = true;
        }
      }
      cur.paramFlags.set(paramName, [...existing]);
    }
    if (changed) queue.push(cur);
  };

  for (const [entryMod, entryFn] of entryPoints) {
    const resolved = resolveTargetFn(entryMod, entryFn);
    assert.ok(resolved, `expected ${entryFn} in ${entryMod}`);
    const init = extractOptionsAliasesFromParam(resolved.info.params[0], 'container', ['options']);
    for (const f of init.paramFlags) flags.add(f);
    if (init.direct.size === 0 && init.containers.size === 0) init.direct.add('options');
    seed(resolved.mod, resolved.fn, init.direct, init.containers);
  }

  while (queue.length > 0) {
    const cur = queue.shift();
    const modInfo = getMod(cur.mod);
    const fnInfo = modInfo?.functions.get(cur.fn);
    if (!fnInfo) continue;

    const mergedBindings = augmentFunctionBodyBindings(cur.mod, fnInfo.body, getModuleBindings(cur.mod));
    for (const [paramName, list] of cur.paramFlags) {
      mergedBindings.set(paramName, [...new Set([...(mergedBindings.get(paramName) ?? []), ...list])]);
    }

    const expanded = expandBodyAliases(fnInfo.body, cur.direct, cur.containers);
    const { flags: bodyFlags, iterVars } = extractFlagsFromBody(fnInfo.body, expanded.direct, expanded.containers, mergedBindings);
    for (const f of bodyFlags) flags.add(f);

    for (const edge of findCallEdges(fnInfo.body, cur.mod, cur.fn, modInfo, expanded.direct, expanded.containers, iterVars, resolveExportedNamespace)) {
      const resolved = resolveTargetFn(edge.mod, edge.fn);
      if (!resolved) {
        if (edge.mod !== cur.mod && moduleSources.has(edge.mod)) {
          assert.fail(`SEAM26 could not resolve cross-module call ${edge.mod}#${edge.fn} from ${cur.mod}#${cur.fn}`);
        }
        continue;
      }
      const nextDirect = new Set();
      const nextContainers = new Map();
      const nextParamFlags = new Map();
      for (const t of edge.argTaints) {
        const extracted = extractOptionsAliasesFromParam(resolved.info.params[t.index], t.kind, t.props);
        for (const f of extracted.paramFlags) flags.add(f);
        for (const d of extracted.direct) nextDirect.add(d);
        for (const [c, props] of extracted.containers.entries()) mergeContainerMap(nextContainers, c, props);
      }
      for (const fv of edge.argFlagValues) {
        const rawParam = resolved.info.params[fv.index]?.split('=')[0]?.trim();
        if (rawParam && /^[A-Za-z0-9_$]+$/.test(rawParam)) {
          nextParamFlags.set(rawParam, fv.flags);
        }
      }
      seed(resolved.mod, resolved.fn, nextDirect, nextContainers, nextParamFlags);
    }
  }
  return [...flags].sort();
}

function collectContextualCandidateValues(moduleSources) {
  const { getMod, getModuleBindings } = createModuleGraph(moduleSources);
  const byFlag = new Map();
  const addCandidate = (flag, val) => {
    let set = byFlag.get(flag);
    if (!set) {
      set = new Set([true, 1, 'sample-value', '11111111-1111-4111-8111-111111111111', 'place-order']);
      byFlag.set(flag, set);
    }
    set.add(val);
  };

  for (const modPath of moduleSources.keys()) {
    const info = getMod(modPath);
    if (!info) continue;
    const bindings = getModuleBindings(modPath);
    const tokensForFlag = new Map();
    const recordToken = (flag, token) => {
      if (!tokensForFlag.has(flag)) tokensForFlag.set(flag, new Set([flag]));
      tokensForFlag.get(flag).add(token);
    };
    for (const f of extractFlagLiterals(info.source)) recordToken(f, f);
    for (const [ident, list] of bindings) {
      for (const f of list) recordToken(f, ident);
    }

    for (const [flag, tokens] of tokensForFlag) {
      addCandidate(flag, true);
      for (const token of tokens) {
        const escaped = escapeRe(token);
        for (const hit of info.source.matchAll(new RegExp(escaped, 'g'))) {
          const windowText = info.source.slice(Math.max(0, hit.index - 500), Math.min(info.source.length, hit.index + 500));
          for (const lit of windowText.matchAll(/(['"`])([^'"`\r\n\\]*(?:\\.[^'"`\r\n\\]*)*)\1/g)) {
            if (lit[1] === '`' && lit[2].includes('${')) continue;
            const val = decodeJsEscapes(lit[2]);
            if (val.length > 0 && val.length <= 48 && !val.startsWith('--') && !val.startsWith('./') && !val.startsWith('../') && !val.startsWith('node:')) {
              addCandidate(flag, val);
              addCandidate(flag, [val]);
            }
          }
          for (const num of windowText.matchAll(/\b(\d{1,7})\b/g)) {
            const n = Number(num[1]);
            if (Number.isSafeInteger(n)) {
              addCandidate(flag, n);
              addCandidate(flag, String(n));
            }
          }
        }
      }
    }
  }
  return byFlag;
}

async function observeRuntimeOptionLookups(candidateFlags, baseOptions, runFn) {
  const observed = new Set();
  const installed = [];
  for (const flag of candidateFlags) {
    if (flag in Object.prototype) continue;
    Object.defineProperty(Object.prototype, flag, {
      configurable: true,
      enumerable: false,
      get() {
        observed.add(flag);
        return undefined;
      },
    });
    installed.push(flag);
  }
  const recordKey = prop => {
    if (typeof prop === 'string' && /^--[a-z0-9-]+$/.test(prop) && !Object.hasOwn(baseOptions, prop)) {
      observed.add(prop);
    }
  };
  const proxyOptions = new Proxy({ ...baseOptions }, {
    get(target, prop, receiver) {
      recordKey(prop);
      return Reflect.get(target, prop, receiver);
    },
    has(target, prop) {
      recordKey(prop);
      return Object.hasOwn(target, prop);
    },
    getOwnPropertyDescriptor(target, prop) {
      recordKey(prop);
      return Reflect.getOwnPropertyDescriptor(target, prop);
    },
  });
  try {
    await runFn(proxyOptions);
  } finally {
    for (const flag of installed) {
      delete Object.prototype[flag];
    }
  }
  return observed;
}

function loadRuntimePackageModules() {
  const pkgSrcRel = 'node_modules/@promptdriven/runtime-client/src';
  const map = new Map();
  for (const rel of walk(pkgSrcRel).filter(file => file.endsWith('.mjs'))) {
    const subRel = rel.slice(pkgSrcRel.length + 1);
    map.set(subRel, readFileSync(join(root, rel), 'utf8'));
  }
  return map;
}

test('SEAM26 (#3444): every CLI option accepted by @promptdriven/runtime-client for test, lint and simulate is declared in src/command-catalog.mjs and parses cleanly', async t => {
  const { PUBLIC_COMMAND_ROUTES } = await import('../src/command-catalog.mjs');
  const { parseArgv, CommandInputError } = await import('../src/argument-parser.mjs');
  const { harbor, portsFor, fakeRuntime } = await import('./helpers/runtime-fake.mjs');
  const seam = await import('../src/runtime-seam.mjs');

  const runtimeModules = loadRuntimePackageModules();
  assert.ok(runtimeModules.size >= 25, `expected full runtime-client module scan, got ${runtimeModules.size}`);

  const staticCheckOptions = extractRuntimeCommandOptions(runtimeModules, [
    ['index.mjs', 'runCheck'],
    ['index.mjs', 'check'],
    ['index.mjs', 'read'],
    ['index.mjs', 'retry'],
    ['index.mjs', 'local'],
  ]);
  const staticTryOptions = extractRuntimeCommandOptions(runtimeModules, [
    ['index.mjs', 'runTry'],
    ['index.mjs', 'simulate'],
  ]);
  assert.ok(staticCheckOptions.includes('--max-total-calls'));
  assert.ok(staticCheckOptions.includes('--no-restart-replacement'));
  assert.ok(staticTryOptions.includes('--shell'), 'transitive dynamic import to try-doors.mjs must be discovered automatically');
  assert.ok(staticTryOptions.includes('--serve'), 'transitive dynamic import to try-http.mjs must be discovered automatically');
  assert.ok(staticTryOptions.includes('--agent'), 'transitive dynamic import to agent-chat.mjs must be discovered automatically');

  // Planted-mistake controls: combined default+named imports, destructured dynamic/static namespaces, function expressions,
  // bracket namespace calls, aliased params, container body aliases, imported key constants, helper key forwarding,
  // computed constants, multiline arrays, in/hasOwn/destructuring, and contextual enum values must all surface.
  const plantedModules = new Map(runtimeModules);
  plantedModules.set('runtime/synthetic-keys.mjs', [
    "export const IMPORTED_KEY = '--planted-imported-key';",
    "export const NS_KEY = '--planted-ns-key';",
    "export const DYN_NS_KEY = '--planted-dyn-ns-key';",
  ].join('\n'));
  plantedModules.set('runtime/synthetic-companion.mjs', [
    "import { IMPORTED_KEY } from './synthetic-keys.mjs';",
    "import * as keyNs from './synthetic-keys.mjs';",
    "const COMPUTED_FLAG = '--planted-computed';",
    'const MULTI_FLAGS = [',
    "  '--planted-multi-a',",
    "  '--planted-multi-b',",
    '];',
    'function readOpt(bag, key) { return bag[key]; }',
    'export default function defaultCompanion(cfg) {',
    "  return cfg['--planted-mixed-default'];",
    '}',
    'export const fnExprCompanion = function (cfg) {',
    "  return cfg['--planted-fn-expr'];",
    '};',
    'export const extraCompanion = (ctx, cfg) => {',
    "  if (cfg['--planted-alias']) return 1;",
    '  if (cfg[COMPUTED_FLAG]) return 2;',
    '  if (cfg[IMPORTED_KEY] === "fast") return 21;',
    '  if (cfg[keyNs.NS_KEY]) return 22;',
    '  if (MULTI_FLAGS.some(k => cfg[k] !== undefined)) return 3;',
    "  if (readOpt(cfg, '--planted-forwarded-key')) return 4;",
    "  if (Object.hasOwn(cfg, '--planted-hasown')) return 5;",
    "  if ('--planted-in' in cfg) return 6;",
    "  const { '--planted-destruct': d } = cfg;",
    '  return d;',
    '};',
  ].join('\n'));
  plantedModules.set('runtime/synthetic-then.mjs', [
    'function internalPromiseCompanion(opts) {',
    "  return opts['--planted-then-companion'];",
    '}',
    'function internalBracketCompanion(opts) {',
    "  return opts['--planted-bracket-arg'];",
    '}',
    'export { internalPromiseCompanion as promiseCompanion, internalBracketCompanion as bracketTarget };',
  ].join('\n'));
  plantedModules.set('runtime/synthetic-dyn.mjs', [
    "import { bracketTarget } from './synthetic-then.mjs';",
    'export function dynCheck(input) {',
    '  const containerCopy = input;',
    "  if (containerCopy.options['--planted-container-alias']) return true;",
    "  bracketTarget(containerCopy['options']);",
    '  return [',
    "    '--planted-dyn-companion',",
    '  ].some(flag => containerCopy.options[flag]);',
    '}',
    'export function destructuredDyn(opts) {',
    "  return opts['--planted-ns-destructured'];",
    '}',
    'export function bracketNsTarget(opts) {',
    "  return opts['--planted-ns-bracket'];",
    '}',
  ].join('\n'));
  plantedModules.set('runtime/synthetic-entry.mjs', [
    "import defaultCompanion, { extraCompanion, fnExprCompanion } from './synthetic-companion.mjs';",
    'export async function runSynthetic({ options = {} } = {}) {',
    "  const stripDotSlash = String(options['--planted-alias'] ?? '').replace(/^\\.\\//, '');",
    '  const localCopy = { ...options, stripDotSlash };',
    "  const dyn = await import('./synthetic-dyn.mjs');",
    '  const { destructuredDyn } = dyn;',
    "  const keysMod = await import('./synthetic-keys.mjs');",
    '  const { DYN_NS_KEY } = keysMod;',
    '  if (localCopy[DYN_NS_KEY]) return 99;',
    '  defaultCompanion(localCopy);',
    '  fnExprCompanion(localCopy);',
    '  destructuredDyn(localCopy);',
    "  dyn['bracketNsTarget'](localCopy);",
    '  dyn.dynCheck({ options: localCopy });',
    "  await import('./synthetic-then.mjs').then(mod => mod.promiseCompanion(localCopy));",
    '  return extraCompanion({}, localCopy);',
    '}',
  ].join('\n'));
  assert.deepEqual(
    extractRuntimeCommandOptions(plantedModules, [['runtime/synthetic-entry.mjs', 'runSynthetic']]),
    [
      '--planted-alias',
      '--planted-bracket-arg',
      '--planted-computed',
      '--planted-container-alias',
      '--planted-destruct',
      '--planted-dyn-companion',
      '--planted-dyn-ns-key',
      '--planted-fn-expr',
      '--planted-forwarded-key',
      '--planted-hasown',
      '--planted-imported-key',
      '--planted-in',
      '--planted-mixed-default',
      '--planted-multi-a',
      '--planted-multi-b',
      '--planted-ns-bracket',
      '--planted-ns-destructured',
      '--planted-ns-key',
      '--planted-then-companion',
    ],
  );
  assert.ok(
    collectContextualCandidateValues(plantedModules).get('--planted-imported-key')?.has('fast'),
    'contextual candidate synthesizer must extract enum values like "fast" even when gated via an imported key constant',
  );

  // Fail-closed controls: dynamic variable import() and opaque namespace forwarding must both throw loudly.
  const unhandledImportModules = new Map(runtimeModules);
  unhandledImportModules.set('runtime/unhandled-import.mjs', [
    'export async function runUnhandled({ options = {} } = {}) {',
    "  const spec = './other.mjs';",
    '  return import(spec);',
    '}',
  ].join('\n'));
  assert.throws(
    () => extractRuntimeCommandOptions(unhandledImportModules, [['runtime/unhandled-import.mjs', 'runUnhandled']]),
    /SEAM26 encountered unhandled dynamic import/,
  );

  const unhandledNsModules = new Map(runtimeModules);
  unhandledNsModules.set('runtime/unhandled-ns.mjs', [
    'export async function runUnhandledNs({ options = {} } = {}) {',
    "  const ns = await import('./runtime-preflight.mjs');",
    '  return Object.values(ns)[0](options);',
    '}',
  ].join('\n'));
  assert.throws(
    () => extractRuntimeCommandOptions(unhandledNsModules, [['runtime/unhandled-ns.mjs', 'runUnhandledNs']]),
    /SEAM26 encountered unhandled usage of namespace ns/,
  );

  const contextualCandidatesByFlag = collectContextualCandidateValues(runtimeModules);
  const allPackageDashFlags = new Set([
    ...extractRuntimeCommandOptions(runtimeModules, [['index.mjs', 'lint']]),
    ...contextualCandidatesByFlag.keys(),
  ]);

  // Live behavioral option-lookup spy across seam.check and seam.simulate (catches any runtime option lookup regardless of syntax).
  const setup = harbor(t);
  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.method === 'POST' && entry.command === 'try') return { status: 200, json: f.tryJob(entry.request.requestId) };
    return f.normal(entry);
  });
  const observedCheckFlags = await observeRuntimeOptionLookups(allPackageDashFlags, { '--json': true }, async spyOptions => {
    const { ports } = portsFor({ HOME: setup.home, PDD_RUNTIME_URL: fake.origin, PDD_STATE_DIR: setup.state });
    const code = await seam.check({ words: ['place-order'], options: spyOptions, cwd: setup.repo }, ports);
    assert.equal(code, 0, ports.stderr.text);
  });
  const trySpySetup = harbor(t);
  const observedTryFlags = await observeRuntimeOptionLookups(allPackageDashFlags, { '--no-wait': true }, async spyOptions => {
    const { ports } = portsFor(
      { HOME: trySpySetup.home, PDD_RUNTIME_URL: fake.origin, PDD_STATE_DIR: trySpySetup.state },
      { openUrl: async () => true },
    );
    const code = await seam.simulate({ words: ['place-order'], options: spyOptions, cwd: trySpySetup.repo }, ports);
    assert.equal(code, 0, ports.stderr.text);
  });

  const checkRuntimeOptions = [...new Set([...staticCheckOptions, ...observedCheckFlags])].sort();
  const tryRuntimeOptions = [...new Set([...staticTryOptions, ...observedTryFlags])].sort();

  const checkRoute = PUBLIC_COMMAND_ROUTES.find(route => route.id === 'check');
  const lintRoute = PUBLIC_COMMAND_ROUTES.find(route => route.id === 'lint');
  const tryRoute = PUBLIC_COMMAND_ROUTES.find(route => route.id === 'try');
  const checkCatalogSet = new Set(checkRoute.options.map(option => option.name));
  const lintCatalogSet = new Set(lintRoute.options.map(option => option.name));
  const tryCatalogSet = new Set(tryRoute.options.map(option => option.name));

  // Audited @promptdriven/runtime-client options that are intentionally NOT on the public `pdd test` route:
  // - exclusion-list-only legacy flags (only referenced in --step / --samples incompatibility arrays)
  // - internal/unexposed probe/step and sampling flags
  // - lint-only flags routed through `pdd lint` (verified against `lintCatalogSet` below)
  const EXCLUSION_LIST_STEP_CHECK_OPTIONS = ['--full', '--journey', '--parts'];
  const EXCLUSION_LIST_SAMPLE_CHECK_OPTIONS = ['--live', '--resource-mode'];
  const LINT_ONLY_RUNTIME_CHECK_OPTIONS = ['--lint', '--local', '--write'];
  const NON_PUBLIC_RUNTIME_CHECK_OPTIONS = new Set([
    ...EXCLUSION_LIST_STEP_CHECK_OPTIONS,
    ...EXCLUSION_LIST_SAMPLE_CHECK_OPTIONS,
    ...LINT_ONLY_RUNTIME_CHECK_OPTIONS,
    '--samples', '--step',
  ]);
  const NON_PUBLIC_RUNTIME_TRY_OPTIONS = new Set([]);

  const missingCheck = checkRuntimeOptions.filter(flag => !checkCatalogSet.has(flag) && !NON_PUBLIC_RUNTIME_CHECK_OPTIONS.has(flag));
  const missingTry = tryRuntimeOptions.filter(flag => !tryCatalogSet.has(flag) && !NON_PUBLIC_RUNTIME_TRY_OPTIONS.has(flag));
  assert.deepEqual(missingCheck, [], `src/command-catalog.mjs check route is missing runtime-client test options: ${missingCheck.join(', ')}`);
  assert.deepEqual(missingTry, [], `src/command-catalog.mjs try route is missing runtime-client simulate options: ${missingTry.join(', ')}`);

  // Confirm exclusion-list-only flags fail with exit 2 under --step / --samples in runtime-client 1.1.0.
  for (const excludedFlag of EXCLUSION_LIST_STEP_CHECK_OPTIONS) {
    const { ports: refusedPorts } = portsFor({ HOME: setup.home, PDD_RUNTIME_URL: fake.origin, PDD_STATE_DIR: setup.state });
    const refusedCode = await seam.runCheck(
      { cwd: setup.repo, words: ['place-order'], options: { '--step': 'one', [excludedFlag]: true } },
      refusedPorts,
    );
    assert.equal(refusedCode, 2, `expected --step + ${excludedFlag} to fail with exit 2`);
  }
  for (const excludedFlag of EXCLUSION_LIST_SAMPLE_CHECK_OPTIONS) {
    const { ports: refusedPorts } = portsFor({ HOME: setup.home, PDD_RUNTIME_URL: fake.origin, PDD_STATE_DIR: setup.state });
    const refusedCode = await seam.runCheck(
      { cwd: setup.repo, words: ['place-order'], options: { '--samples': 2, [excludedFlag]: excludedFlag === '--resource-mode' ? 'live' : true } },
      refusedPorts,
    );
    assert.equal(refusedCode, 2, `expected --samples + ${excludedFlag} to fail with exit 2`);
  }

  const sampleArgForOption = option => {
    if (!option || option.kind === 'flag') return { argv: [option.name], value: true };
    if (option.kind === 'optional-integer') return { argv: [option.name, String(option.default ?? option.min ?? 1)], value: option.default ?? option.min ?? 1 };
    if (option.kind === 'integer') return { argv: [option.name, String(option.min ?? 1)], value: option.min ?? 1 };
    if (option.kind === 'uuid' || option.kind === 'uuid-or-batch') return { argv: [option.name, '11111111-1111-4111-8111-111111111111'], value: '11111111-1111-4111-8111-111111111111' };
    if (option.choices?.length) return { argv: [option.name, option.choices[0]], value: option.choices[0] };
    return { argv: [option.name, 'sample-value'], value: 'sample-value' };
  };

  // Whole-package behavioral lint probe: test EVERY --flag literal anywhere in @promptdriven/runtime-client/src
  // (with contextual enum/number/string candidates from the package source) against runCheck({ '--lint': true, [flag]: candidate }).
  const checkOptionByName = new Map(checkRoute.options.map(option => [option.name, option]));
  const lintAcceptedAtRuntime = [];
  for (const flag of [...allPackageDashFlags].sort()) {
    if (flag === '--lint') continue;
    const spec = checkOptionByName.get(flag);
    const contextual = contextualCandidatesByFlag.get(flag) ?? new Set([true, 1, 'sample-value']);
    const candidates = spec
      ? [...new Set([sampleArgForOption(spec).value, ...(spec.choices ?? []), ...contextual])]
      : [...contextual];
    let accepted = false;
    for (const candidate of candidates) {
      const { ports } = portsFor(
        { HOME: setup.home, PDD_STATE_DIR: setup.state, PDD_RUNTIME_URL: 'http://127.0.0.1:9' },
        { gh: () => ({ status: 1, stdout: '', stderr: 'not signed in' }) },
      );
      const exitCode = await seam.runCheck(
        { cwd: setup.repo, words: [], options: { '--lint': true, [flag]: candidate } },
        ports,
      );
      if (exitCode !== 2) {
        accepted = true;
        break;
      }
    }
    if (accepted) lintAcceptedAtRuntime.push(flag);
  }
  const sortedLintAccepted = lintAcceptedAtRuntime.sort();
  assert.ok(
    [
      '--json,--local,--max-calls,--timeout',
      '--json,--local,--max-calls,--timeout,--verbose',
      '--fail-fast,--json,--local,--maintenance-timeout,--max-calls,--timeout',
      '--fail-fast,--json,--local,--maintenance-timeout,--max-calls,--timeout,--verbose',
    ].includes(sortedLintAccepted.join(',')),
    `unexpected runtime-client lint options: ${sortedLintAccepted.join(', ')}`,
  );
  const missingLint = sortedLintAccepted.filter(flag => !lintCatalogSet.has(flag));
  assert.deepEqual(missingLint, [], `src/command-catalog.mjs lint route is missing runtime-client lint options: ${missingLint.join(', ')}`);

  // Verify argument-parser accepts every declared option across test, lint, and direct Prompt Interpreter execution.
  for (const [route, commandPrefix] of [[checkRoute, ['test']], [lintRoute, ['lint']], [tryRoute, []]]) {
    for (const option of route.options) {
      const { argv } = sampleArgForOption(option);
      const plan = parseArgv([...commandPrefix, ...argv]);
      assert.ok(Object.hasOwn(plan.options, option.name), `parseArgv must accept ${[...commandPrefix, option.name].join(' ')}`);
    }
  }

  // Verify #3444 bounds and end-to-end runtime-client acceptance of --max-total-calls and --no-restart-replacement.
  assert.deepEqual(
    parseArgv(['test', '--max-total-calls', '25', '--no-restart-replacement']).options,
    { '--max-total-calls': '25', '--no-restart-replacement': true },
  );
  assert.deepEqual(
    parseArgv(['test', '--affected', '--max-total-calls', '999999', '--no-restart-replacement']).options,
    { '--affected': true, '--max-total-calls': '999999', '--no-restart-replacement': true },
  );
  for (const invalid of [
    ['test', '--max-total-calls', '0'],
    ['test', '--max-total-calls', '1000000'],
    ['test', '--no-restart-replacement=true'],
  ]) {
    assert.throws(() => parseArgv(invalid), CommandInputError, invalid.join(' '));
  }

  const budgetFake = await fakeRuntime(t, (entry, f) => f.normal(entry));
  const planFromCli = parseArgv(['test', 'place-order', '--max-total-calls', '12', '--no-restart-replacement', '--json']);
  const { ports } = portsFor({ HOME: setup.home, PDD_RUNTIME_URL: budgetFake.origin, PDD_STATE_DIR: setup.state });
  const exitCode = await seam.check(
    { words: [...planFromCli.operands], options: { ...planFromCli.options }, cwd: setup.repo },
    ports,
  );
  assert.equal(exitCode, 0, ports.stderr.text);
  const checkRequests = budgetFake.posts.filter(entry => entry.command === 'check');
  assert.equal(checkRequests.length, 1);
  assert.equal(checkRequests[0].request.max_calls, 12, '--max-total-calls must clamp request max_calls when lower than default');

  const restartedSetup = harbor(t);
  const restartedFake = await fakeRuntime(t, (entry, f) => {
    if (entry.method === 'POST' && entry.command === 'lint') return { status: 200, json: f.lint(entry.request.requestId) };
    if (entry.method === 'POST') return { status: 202, json: f.check(entry.request.requestId, 'queued') };
    const id = entry.url.split('/').at(-1);
    return { status: 200, json: f.check(id, 'unknown', [], [{ code: 'service-restarted', message: 'Service restarted' }]) };
  });
  const noRestartPlan = parseArgv(['test', 'place-order', '--no-restart-replacement', '--json']);
  const { ports: noRestartPorts } = portsFor({
    HOME: restartedSetup.home,
    PDD_RUNTIME_URL: restartedFake.origin,
    PDD_STATE_DIR: restartedSetup.state,
  });
  await seam.check(
    { words: [...noRestartPlan.operands], options: { ...noRestartPlan.options }, cwd: restartedSetup.repo },
    noRestartPorts,
  );
  assert.equal(
    restartedFake.posts.filter(entry => entry.command === 'check').length,
    1,
    '--no-restart-replacement must prevent automatic replacement check POST on service-restarted',
  );
});

test('S4 Stage 1: runMcp preserves raw JSON-RPC stdout framing (no hint rewriting) and wires Short JSON saveDoorCase', async () => {
  const { Readable } = await import('node:stream');
  const seam = await import('../src/runtime-seam.mjs');

  const lines = [];
  const rawStdout = {
    write(chunk) {
      lines.push(Buffer.isBuffer(chunk) ? chunk.toString('utf8') : String(chunk));
      return true;
    },
  };
  const initReq = JSON.stringify({
    jsonrpc: '2.0',
    id: 1,
    method: 'initialize',
    params: { protocolVersion: '2025-06-18', capabilities: {}, clientInfo: { name: 'probe', version: '1.0.0' } },
  });
  // Tool failure containing both tokens that normalizeHintStream would otherwise rewrite with unescaped quotes, breaking JSON-RPC!
  const callReq = JSON.stringify({
    jsonrpc: '2.0',
    id: 2,
    method: 'tools/call',
    params: {
      name: 'try_observe',
      arguments: {
        try_id: '11111111-1111-4111-8111-111111111111',
        run_id: '22222222-2222-4222-8222-222222222222',
      },
    },
  });
  const code = await seam.runMcp(
    { cwd: root, words: [] },
    {
      stdin: Readable.from([`${initReq}\n${callReq}\n`]),
      stdout: rawStdout,
      stderr: { write() {} },
      observeTryCall: async () => {
        throw new Error('impossible-result-value-pointer after pdd test --fill-hash');
      },
    },
  );
  assert.equal(code, 0);
  const responses = lines.join('').trim().split('\n').map(l => JSON.parse(l));
  assert.equal(responses.length, 2);
  assert.equal(responses[0].id, 1);
  assert.equal(responses[0].result?.serverInfo?.name, 'pdd-try');
  assert.equal(responses[1].id, 2);
  assert.equal(responses[1].result?.isError, true);
  assert.equal(
    responses[1].result?.content?.[0]?.text,
    'impossible-result-value-pointer after pdd test --fill-hash',
    'MCP stdout must never rewrite JSON-RPC payload bytes via normalizeHintStream',
  );
  assert.equal(rawStdout.__pddHintNormalized, undefined);

  // Verify createTryTools defaults saveDoorCase to seam.saveDoorCase (not raw runtime-client saveDoorCase)
  let saveDoorCaseBound = null;
  const tools = seam.createTryTools(
    { cwd: root, words: [] },
    {
      readTryOwner: async () => {
        saveDoorCaseBound = 'checked';
        throw new Error('stop-after-check');
      },
    },
  );
  await assert.rejects(() => tools.call('try_state', {}), /stop-after-check/);
  assert.equal(saveDoorCaseBound, 'checked');
});

test('#3660: cold runMcp / createTryTools / readTryOwner compile Short JSON via withScenarioOverlay and preserve full-format v1 neighbor', async t => {
  const { Readable } = await import('node:stream');
  const { writeFileSync } = await import('node:fs');
  const { execFileSync } = await import('node:child_process');
  const { harbor, fakeRuntime, portsFor } = await import('./helpers/runtime-fake.mjs');
  const seam = await import('../src/runtime-seam.mjs');

  const shortDoc = {
    entry_path: 'prompts/place_order.prompt.md',
    initial_world: {},
    steps: [
      {
        id: 'sam-orders-espressos-and-a-muffin',
        op: 'place_order',
        input: {
          customerName: 'Sam',
          pickupAt: '08:30',
          items: [
            { itemId: 'espresso', size: 'S', quantity: 2 },
            { itemId: 'muffin', size: 'L', quantity: 1 },
          ],
        },
        checks: {
          '1': [['result', '/totalCents', '=', 900]],
          '2': [['result', '/customerName', '=', 'Sam']],
          '3': [['result', '/items/0/itemId', '=', 'espresso']],
        },
      },
    ],
  };
  const shortRaw = `${JSON.stringify(shortDoc, null, 2)}\n`;
  const h = harbor(t, repo => {
    writeFileSync(join(repo, 'tests/place-order.json'), shortRaw);
  });

  const makeFake = () => fakeRuntime(t, entry => {
    if (entry.method === 'POST' && entry.command === 'lint') return { status: 200, json: fake.lint(entry.request.requestId) };
    if (entry.method === 'POST' && entry.command === 'try') return { status: 200, json: fake.tryJob(entry.request.requestId) };
    if (entry.method === 'GET' && entry.url.endsWith('/model')) {
      return {
        status: 200,
        json: {
          entries: [{ entry_path: 'prompts/place_order.prompt.md', operation: 'place_order', cli: false, errors: [] }],
          calls: { cap: 400, remaining: 400 },
          source_sha256: 'a'.repeat(64),
          engine_sha: 'eae2202a68d00ab762fcbbf1eba0d8607a132a15',
        },
      };
    }
    if (entry.method === 'GET' && entry.url.endsWith('/state')) {
      return { status: 200, json: { world: { orders: [] }, actions: [] } };
    }
    return fake.normal(entry);
  });
  const fake = await makeFake();

  const env = {
    HOME: h.home,
    PDD_STATE_DIR: h.state,
    PDD_RUNTIME_URL: fake.origin,
    PDD_NO_UPDATE_CHECK: '1',
  };
  const { ports } = portsFor(env);
  const lines = [];
  const rawStdout = {
    write(chunk) {
      lines.push(Buffer.isBuffer(chunk) ? chunk.toString('utf8') : String(chunk));
      return true;
    },
  };
  const reqs = [
    { jsonrpc: '2.0', id: 1, method: 'initialize', params: { protocolVersion: '2025-06-18', capabilities: {}, clientInfo: { name: 'mcp-test', version: '1.0' } } },
    { jsonrpc: '2.0', id: 2, method: 'tools/call', params: { name: 'try_open', arguments: { story: 'place-order' } } },
    { jsonrpc: '2.0', id: 3, method: 'tools/call', params: { name: 'try_state', arguments: { story: 'place-order' } } },
  ];
  const code = await seam.runMcp(
    { cwd: h.repo, words: [] },
    { ...ports, stdin: Readable.from([`${reqs.map(r => JSON.stringify(r)).join('\n')}\n`]), stdout: rawStdout },
  );
  assert.equal(code, 0);
  const resps = lines.join('').trim().split('\n').map(l => JSON.parse(l));
  assert.equal(resps.length, 3);
  assert.equal(resps[1].result?.isError ?? false, false, `cold try_open on Short JSON failed: ${JSON.stringify(resps[1])}`);
  const opened = resps[1].result.structuredContent;
  assert.ok(opened?.try_id, 'try_open must return a try_id');
  assert.ok(Array.isArray(opened?.criteria) && opened.criteria.length > 0, 'try_open must return nonempty compiled criteria');
  assert.equal(resps[2].result?.isError ?? false, false, `cold try_state on Short JSON failed: ${JSON.stringify(resps[2])}`);
  assert.equal(resps[2].result.structuredContent?.try_id, opened.try_id);
  assert.equal(resps[2].result.structuredContent?.criteria?.length, opened.criteria.length);
  assert.equal(readFileSync(join(h.repo, 'tests/place-order.json'), 'utf8'), shortRaw, 'source Short JSON on disk must remain untouched');

  // Direct createTryTools on a fresh cold state dir also succeeds on Short JSON.
  const coldToolsEnv = { ...env, PDD_STATE_DIR: join(h.sandbox, 'state-tools') };
  const tools = seam.createTryTools({ cwd: h.repo, words: [], env: coldToolsEnv }, portsFor(coldToolsEnv).ports);
  const directOpen = await tools.call('try_open', { story: 'place-order' });
  assert.ok(directOpen.try_id);
  assert.ok(directOpen.criteria.length > 0);

  // Neighbor control: full-format v1 Story still opens cleanly and stays untouched on disk.
  const hFull = harbor(t);
  const fullBefore = readFileSync(join(hFull.repo, 'tests/place-order.json'), 'utf8');
  const fullEnv = { HOME: hFull.home, PDD_STATE_DIR: hFull.state, PDD_RUNTIME_URL: fake.origin, PDD_NO_UPDATE_CHECK: '1' };
  const fullTools = seam.createTryTools({ cwd: hFull.repo, words: [], env: fullEnv }, portsFor(fullEnv).ports);
  const fullOpen = await fullTools.call('try_open', { story: 'place-order' });
  assert.ok(fullOpen.try_id);
  assert.ok(fullOpen.criteria.length > 0);
  assert.equal(readFileSync(join(hFull.repo, 'tests/place-order.json'), 'utf8'), fullBefore, 'full-format v1 JSON must remain untouched');
  void execFileSync;
});

test('#3733: 6-step 10-port plain-prose scenario leaves --max-calls undefined unless explicitly passed', async t => {
  const { writeFileSync } = await import('node:fs');
  const { harbor, fakeRuntime, portsFor } = await import('./helpers/runtime-fake.mjs');
  const { criterionContentId } = await import('../src/scenario-compile.mjs');
  const seam = await import('../src/runtime-seam.mjs');

  const storyLine = 'Each approved remote MCP chat turn succeeds across all ten simulated ports.';
  const acId = criterionContentId(storyLine, 'user_stories/remote-mcp.md');
  const simulation = Object.fromEntries(
    Array.from({ length: 10 }, (_, idx) => [
      `connector.port${idx + 1}`,
      {
        action: 'key-value.put',
        world_pointer: '/kv',
        key_argument_pointer: '/k',
        value_argument_pointer: '/v',
        result_template: { ok: true },
        result_value_pointer: '/ok',
      },
    ]),
  );
  const steps = Array.from({ length: 6 }, (_, idx) => ({
    id: `turn-${idx + 1}`,
    op: 'approved_chat',
    input: { turn: idx + 1 },
    checks: { '1': [['result', '/ok', '=', true]] },
  }));
  const scenarioDoc = {
    entry_path: 'prompts/remote_mcp.prompt.md',
    initial_world: { kv: {} },
    simulation,
    steps,
  };
  const setup = harbor(t, repo => {
    writeFileSync(
      join(repo, 'prompts/remote_mcp.prompt.md'),
      '# Remote MCP Connector\n\nHandle an approved chat turn by coordinating connector.port1 through connector.port10 and returning `{ "ok": true }`.\n\n## Dependencies\n\nNone.\n',
    );
    writeFileSync(
      join(repo, 'user_stories/remote-mcp.md'),
      `# Approved remote MCP chat\n\nAs a workspace operator, I want six multi-port chat turns to run without a 36-call clamp, so that port-heavy plain-prose scenarios finish cleanly.\n\n## Acceptance criteria\n\n1. ${storyLine}\n`,
    );
    writeFileSync(join(repo, 'tests/remote-mcp.json'), `${JSON.stringify(scenarioDoc, null, 2)}\n`);
  });

  const posted = [];
  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.method === 'POST' && entry.command === 'lint') {
      return {
        status: 200,
        json: f.lint(entry.request.requestId, [
          { path: 'prompts/remote_mcp.prompt.md', state: 'approved', admission_state: 'approved', interface: { calls: [] } },
        ]),
      };
    }
    if (entry.method === 'POST' && entry.command === 'check') {
      posted.push(entry.request);
      return { status: 202, json: f.check(entry.request.requestId, 'queued') };
    }
    if (entry.method === 'GET') {
      return {
        status: 200,
        json: f.check(entry.url.split('/').at(-1), 'passed', [
          { criterion_id: acId, target: 'result', path: '/ok', op: 'equals', expected: true, actual: true, passed: true },
        ]),
      };
    }
    return f.normal(entry);
  });
  fake.capacity = () => ({ status: 200, json: { features: ['lazy-interfaces'] } });

  // 1. Omitting --max-calls must leave --max-calls undefined (no client-side 36-call shrink-clamp).
  const runDefault = portsFor({ HOME: setup.home, PDD_RUNTIME_URL: fake.origin, PDD_STATE_DIR: setup.state });
  const defaultCode = await seam.check(
    { cwd: setup.repo, words: ['remote-mcp'], options: { '--json': true } },
    runDefault.ports,
  );
  assert.equal(defaultCode, 0, runDefault.ports.stderr.text);
  assert.equal(posted.length, 1);
  const defaultSummary = JSON.parse(runDefault.ports.stdout.text);
  assert.equal(
    defaultSummary.check_plan?.call_policy?.max_calls_override ?? null,
    null,
    'pdd must leave --max-calls undefined when omitted (no client-side 36-call shrink-clamp)',
  );
  const defaultSentCap = posted[0].max_calls;
  assert.notEqual(defaultSentCap, 36, 'pdd must not clamp a 6-step 10-port scenario to 36 calls');
  assert.ok(
    defaultSentCap === undefined || defaultSentCap === seam.defaultMaxCalls(scenarioDoc),
    `expected max_calls to be undefined or runtime-client default (${seam.defaultMaxCalls(scenarioDoc)}), got ${defaultSentCap}`,
  );

  // 2. Explicitly passing --max-calls forwards that exact ceiling.
  const runExplicit = portsFor({
    HOME: setup.home,
    PDD_RUNTIME_URL: fake.origin,
    PDD_STATE_DIR: join(setup.sandbox, 'state-explicit'),
  });
  const explicitCode = await seam.check(
    { cwd: setup.repo, words: ['remote-mcp'], options: { '--json': true, '--max-calls': 80 } },
    runExplicit.ports,
  );
  assert.equal(explicitCode, 0, runExplicit.ports.stderr.text);
  assert.equal(posted.length, 2);
  const explicitSummary = JSON.parse(runExplicit.ports.stdout.text);
  assert.equal(explicitSummary.check_plan?.call_policy?.max_calls_override, 80);
  assert.equal(posted[1].max_calls, 80, 'explicit --max-calls must be forwarded verbatim');
});
