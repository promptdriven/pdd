// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

// Pure structural & graph rules for prompts and Stories:
// # Title, exact-case relative CommonMark links (with NFC + <...> spaces), dependency cycles (inDependencies only),
// deduplicated transitive inverted-native-only-dependency, truncated fences/tables, and complete conflict-marker blocks.
import { appearanceTarget } from '../ui/svg-layout.mjs';
import { createHash } from 'node:crypto';
import { readdirSync } from 'node:fs';
import { join } from 'node:path';
import { formatTeachingDetail } from './diagnostics.mjs';
import {
  extractRelativeMarkdownLinks,
  isMarkdownTableSeparator,
  isNativeOnlyPrompt,
  scanMarkdownLinesAndFences,
  splitMarkdownTableRow,
  stripFrontmatterPreservingLines,
  stripPromptMetadataPreservingLines,
} from './prompt-metadata.mjs';
import { findConflictMarkers } from './test-inventory.mjs';

const GITHUB_SHORTHAND_LINK_RE = /^(?:\.\.\/)+(?:pull|issues)(?:\/|$)/i;

function findExactCaseOnDisk(realRoot, relPath, dirCache) {
  if (!realRoot || !relPath) return { existsExact: false, actualCase: null };
  const parts = relPath.split('/');
  let cur = realRoot;
  const resolvedParts = [];
  let hadCaseMismatch = false;
  for (const part of parts) {
    let entries = dirCache.get(cur);
    if (!entries) {
      try { entries = readdirSync(cur); } catch { return { existsExact: false, actualCase: null }; }
      dirCache.set(cur, entries);
    }
    const partNfc = part.normalize('NFC');
    const exactMatch = entries.find(e => e.normalize('NFC') === partNfc);
    if (exactMatch) {
      resolvedParts.push(exactMatch.normalize('NFC'));
      cur = join(cur, exactMatch);
    } else {
      const lower = partNfc.toLowerCase();
      const ci = entries.find(e => e.normalize('NFC').toLowerCase() === lower);
      if (!ci) return { existsExact: false, actualCase: null };
      hadCaseMismatch = true;
      resolvedParts.push(ci.normalize('NFC'));
      cur = join(cur, ci);
    }
  }
  return { existsExact: !hadCaseMismatch, actualCase: hadCaseMismatch ? resolvedParts.join('/') : relPath.normalize('NFC') };
}

/**
 * Detect truncated Markdown structures:
 * - `truncated-markdown-fence` (error): unclosed fenced code block.
 * - `truncated-markdown-table` (warn): fires ONLY when the last non-blank line of the file is an unclosed pipe-table row.
 */
export function collectMarkdownIntegrityFindings(text, { path = 'prompts/module.prompt.md' } = {}) {
  const raw = String(text ?? '');
  const cleaned = stripFrontmatterPreservingLines(raw);
  const { fences, proseLines } = scanMarkdownLinesAndFences(cleaned);
  const findings = [];

  for (const fence of fences) {
    if (fence.closed === false) {
      const closer = fence.char.repeat(fence.len);
      const detail = `Unclosed fenced code block opened at line ${fence.openLine} (missing closing ${closer} before end of file; file may be truncated)`;
      findings.push({
        filePath: path,
        line: fence.openLine,
        order: 0,
        code: 'truncated-markdown-fence',
        category: 'markdown integrity',
        defaultSeverity: 'error',
        detail,
        fix: `Add a matching closing ${closer} fence or restore the truncated content in ${path}`,
      });
    }
  }

  const allLines = cleaned.split(/\r?\n/);
  let lastNonBlankLineNo = 0;
  for (let idx = allLines.length - 1; idx >= 0; idx--) {
    if (allLines[idx].trim().length > 0) {
      lastNonBlankLineNo = idx + 1;
      break;
    }
  }

  if (lastNonBlankLineNo > 0) {
    for (let i = 0; i < proseLines.length - 1; i++) {
      const headerRow = proseLines[i];
      const sepRow = proseLines[i + 1];
      if (sepRow.lineNo !== headerRow.lineNo + 1) continue;
      if (!headerRow.text.includes('|') || !isMarkdownTableSeparator(sepRow.text)) continue;
      const sepCols = splitMarkdownTableRow(sepRow.text);
      if (!sepCols || sepCols.length < 2) continue;
      const headerTrimmed = headerRow.text.trim();
      const headerHasOuterPipes = headerTrimmed.startsWith('|') && headerTrimmed.endsWith('|') && !headerTrimmed.endsWith('\\|');
      let j = i + 2;
      let prevLine = sepRow.lineNo;
      while (j < proseLines.length) {
        const row = proseLines[j];
        const trimmed = row.text.trim();
        if (row.lineNo !== prevLine + 1 || !trimmed || /^#{1,6}[ \t]+/.test(trimmed) || !trimmed.startsWith('|')) break;
        const endsWithPipe = trimmed.endsWith('|') && !trimmed.endsWith('\\|');
        if (headerHasOuterPipes && !endsWithPipe && row.lineNo === lastNonBlankLineNo) {
          const excerpt = trimmed.length <= 80 ? trimmed : `${trimmed.slice(0, 79)}…`;
          const detail = `Truncated Markdown pipe table row at end of file (line ${row.lineNo}: "${excerpt}") is missing its closing "|"`;
          findings.push({
            filePath: path,
            line: row.lineNo,
            order: 1,
            code: 'truncated-markdown-table',
            category: 'markdown integrity',
            defaultSeverity: 'warn',
            detail,
            fix: `Complete or restore the truncated table row at ${path}:${row.lineNo} and close it with "|"`,
          });
        }
        prevLine = row.lineNo;
        j++;
      }
      i = j - 1;
    }
  }

  findings.sort((a, b) => a.line - b.line || a.order - b.order);
  return findings;
}

export function collectConflictMarkerFindings(text, { path = 'prompts/module.prompt.md' } = {}) {
  return findConflictMarkers(text, path).map(hit => ({
    filePath: path,
    line: hit.line,
    order: 0,
    code: 'conflict-marker',
    category: 'markdown integrity',
    defaultSeverity: 'error',
    detail: formatTeachingDetail({
      invariant: `Unresolved merge conflict marker block at ${path}:${hit.line}`,
      fix: `Resolve the conflict block at ${path}:${hit.line} and remove conflict markers`,
      rerun: 'pdd lint',
    }),
  }));
}

export function collectPromptStructureFindings(text, { path = 'prompts/module.prompt.md' } = {}) {
  const raw = String(text ?? '');
  const cleaned = stripPromptMetadataPreservingLines(raw);
  const { proseLines } = scanMarkdownLinesAndFences(cleaned);

  let hasTitle = false;
  for (const { text: line } of proseLines) {
    if (!line.trim()) continue;
    if (/^ {0,3}#\s+\S/.test(line)) { hasTitle = true; break; }
  }

  const findings = [];
  if (!hasTitle) {
    const detail = 'Prompt has no top-level "# <Title>" heading. Start every prompt with "# <Title>" and a plain-English opening sentence.';
    findings.push({
      filePath: path,
      line: 1,
      order: 0,
      code: 'prompt-missing-title',
      category: 'prompt structure',
      defaultSeverity: 'warn',
      detail,
      fix: `Add a top-level "# <Title>" heading to line 1 of ${path}`,
      warning: `Warning: prompt structure: ${path}:1 [prompt-missing-title] ${detail}`,
    });
  }
  return findings;
}

const RUNTIME_INTERFACE_BLOCK_RE = /<details\b[^>]*>\s*<summary\b[^>]*>\s*(?:<strong\b[^>]*>\s*)?Runtime\s+interface(?:\s*:\s*[^<]+?)?\s*(?:<\/strong\s*>\s*)?(?:\s*:\s*[^<]+?)?\s*<\/summary\s*>\s*```json\b\s*([\s\S]*?)\s*```\s*<\/details\s*>/gi;

export function collectInterfaceStalenessFindings(text, { path = 'prompts/module.prompt.md' } = {}) {
  const raw = String(text ?? '');
  if (!/<details\b/i.test(raw) || !/Runtime\s+interface/i.test(raw)) return [];
  const matches = [...raw.matchAll(RUNTIME_INTERFACE_BLOCK_RE)];
  if (!matches.length) return [];
  const expectedDigest = createHash('sha256')
    .update(Buffer.from(raw.replace(RUNTIME_INTERFACE_BLOCK_RE, ''), 'utf8'))
    .digest('hex');
  const findings = [];
  for (const m of matches) {
    let parsed;
    try {
      parsed = JSON.parse(m[1]);
    } catch {
      continue;
    }
    if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) continue;
    if (typeof parsed.prose_sha256 !== 'string') continue;
    if (parsed.prose_sha256 !== expectedDigest) {
      const idx = m.index ?? 0;
      const line = raw.slice(0, idx).split('\n').length;
      findings.push({
        filePath: path,
        line,
        order: 1,
        code: 'interface-stale',
        category: 'runtime interface',
        defaultSeverity: 'error',
        detail: formatTeachingDetail({
          invariant: `${path} has an embedded Runtime interface block with stale prose_sha256 ("${parsed.prose_sha256}" !== "${expectedDigest}")`,
          fix: `Refresh prose_sha256 in ${path} to "${expectedDigest}" or remove the legacy embedded Runtime interface block to use plain-prose mode`,
          rerun: 'pdd lint',
        }),
      });
    }
  }
  return findings;
}

export const lintPromptStructure = (text, opts = {}) => collectPromptStructureFindings(text, opts).map(r => r.warning);

export function collectPromptDependencyFindings({ targetPrompts, allVisibleFiles, getPromptText, realRoot = null, appearanceCheckedSeparately = false }) {
  const fileSet = new Set();
  const lowerFileMap = new Map();
  const dirSet = new Set();
  const lowerDirMap = new Map();
  for (const file of allVisibleFiles) {
    const nfc = file.normalize('NFC');
    fileSet.add(nfc);
    const lf = nfc.toLowerCase();
    if (!lowerFileMap.has(lf)) lowerFileMap.set(lf, nfc);
    let idx = nfc.indexOf('/');
    while (idx > 0) {
      const dir = nfc.slice(0, idx);
      dirSet.add(dir);
      const ld = dir.toLowerCase();
      if (!lowerDirMap.has(ld)) lowerDirMap.set(ld, dir);
      idx = nfc.indexOf('/', idx + 1);
    }
  }
  const dirCache = new Map();

  const findings = [];
  const adj = new Map();
  const edgeLine = new Map();
  const targetSet = new Set(targetPrompts);
  const nativeOnlyCache = new Map();
  const isPromptNativeOnly = p => {
    if (nativeOnlyCache.has(p)) return nativeOnlyCache.get(p);
    const raw = getPromptText(p);
    const res = typeof raw === 'string' ? isNativeOnlyPrompt(raw) : false;
    nativeOnlyCache.set(p, res);
    return res;
  };

  for (const promptPath of targetPrompts) {
    const content = getPromptText(promptPath);
    if (typeof content !== 'string') continue;
    const links = extractRelativeMarkdownLinks(content, promptPath);
    const depPromptNeighbors = [];
    for (const link of links) {
      if (appearanceCheckedSeparately && appearanceTarget(link.rawTarget)) continue;
      const targetClean = link.target.replace(/\/+$/, '');
      const targetNfc = targetClean.normalize('NFC');
      if (!link.inDependencies && GITHUB_SHORTHAND_LINK_RE.test(link.rawTarget)) {
        continue;
      }
      const inIndex = link.canonical && (fileSet.has(targetNfc) || dirSet.has(targetNfc));
      let diskCheck = null;
      if (inIndex && realRoot) {
        diskCheck = findExactCaseOnDisk(realRoot, targetClean, dirCache);
      }
      const exactOk = inIndex && (!diskCheck || diskCheck.existsExact);
      if (!exactOk) {
        const ciMatch = diskCheck?.actualCase
          ?? (link.canonical ? (lowerFileMap.get(targetNfc.toLowerCase()) ?? lowerDirMap.get(targetNfc.toLowerCase()) ?? null) : null)
          ?? (link.canonical && realRoot ? findExactCaseOnDisk(realRoot, targetClean, dirCache).actualCase : null);
        const isDep = link.inDependencies;
        const code = isDep ? 'broken-dependency-link' : 'broken-relative-link';
        const category = isDep ? 'prompt dependency' : 'prompt link';
        const invariant = ciMatch && ciMatch !== targetNfc
          ? `${isDep ? 'Dependency' : 'Relative'} link "${link.rawTarget}" resolves to "${targetClean}", which has wrong letter case (actual path on disk is "${ciMatch}"; fails on case-sensitive Linux CI)`
          : `${isDep ? 'Dependency' : 'Relative'} link "${link.rawTarget}" resolves to "${targetClean}", which is not a Git-visible file or directory in this repository`;
        const fix = ciMatch && ciMatch !== targetNfc
          ? `Fix the letter case of "${link.rawTarget}" in ${promptPath}:${link.line} to match "${ciMatch}"`
          : `Update or remove the broken link "${link.rawTarget}" in ${promptPath}:${link.line}`;
        findings.push({
          filePath: promptPath,
          line: link.line,
          order: 2,
          code,
          category,
          defaultSeverity: 'error',
          detail: formatTeachingDetail({ invariant, fix, rerun: 'pdd lint' }),
        });
      } else if (link.inDependencies && targetClean.endsWith('.prompt.md') && targetClean !== promptPath) {
        depPromptNeighbors.push(targetClean);
        const key = `${promptPath}->${targetClean}`;
        if (!edgeLine.has(key)) edgeLine.set(key, link.line);
      }
    }
    adj.set(promptPath, [...new Set(depPromptNeighbors)].sort());
  }

  // Walk `link.inDependencies` edges ONLY (prevents prose "see also" links from creating false cycles).
  const getAdj = u => {
    if (adj.has(u)) return adj.get(u);
    const content = getPromptText(u);
    if (typeof content !== 'string') { adj.set(u, []); return []; }
    const next = [];
    for (const link of extractRelativeMarkdownLinks(content, u)) {
      if (!link.inDependencies || !link.canonical) continue;
      const targetClean = link.target.replace(/\/+$/, '');
      if (!targetClean.endsWith('.prompt.md') || targetClean === u || !fileSet.has(targetClean.normalize('NFC'))) continue;
      next.push(targetClean);
      const key = `${u}->${targetClean}`;
      if (!edgeLine.has(key)) edgeLine.set(key, link.line);
    }
    const deduped = [...new Set(next)].sort();
    adj.set(u, deduped);
    return deduped;
  };

  // Single deduplicated `inverted-native-only-dependency` check with transitive DFS over `## Dependencies`.
  for (const promptPath of targetPrompts) {
    if (isPromptNativeOnly(promptPath)) continue;
    const seen = new Set([promptPath]);
    const queue = [];
    for (const firstDep of getAdj(promptPath)) {
      queue.push({ node: firstDep, firstHop: firstDep, chain: [promptPath, firstDep] });
      seen.add(firstDep);
    }
    const reportedNative = new Set();
    while (queue.length > 0) {
      const { node, firstHop, chain } = queue.shift();
      if (isPromptNativeOnly(node)) {
        if (!reportedNative.has(node)) {
          reportedNative.add(node);
          const viaNote = chain.length > 2 ? ` transitively via ${chain.slice(1, -1).join(' -> ')}` : '';
          findings.push({
            filePath: promptPath,
            line: edgeLine.get(`${promptPath}->${firstHop}`) ?? 1,
            order: 3,
            code: 'inverted-native-only-dependency',
            category: 'prompt dependency',
            defaultSeverity: 'warn',
            detail: formatTeachingDetail({
              invariant: `Checkable prompt "${promptPath}" depends${viaNote} on native-only prompt "${node}" (layering inversion: pure/checkable domain prompts must not import native-only host/IO adapters)`,
              fix: `Invert the dependency by declaring an injected port in ${promptPath} and having ${node} depend on ${promptPath} instead, or mark ${promptPath} with \`kind: native-only\` if it genuinely owns host IO`,
              rerun: 'pdd lint',
            }),
          });
        }
        continue;
      }
      for (const nextDep of getAdj(node)) {
        if (!seen.has(nextDep)) {
          seen.add(nextDep);
          queue.push({ node: nextDep, firstHop, chain: [...chain, nextDep] });
        }
      }
    }
  }

  // `prompt-dependency-cycle` over `## Dependencies` edges only.
  const state = new Map();
  const stack = [];
  const reported = new Set();
  const dfs = u => {
    state.set(u, 1);
    stack.push(u);
    for (const v of getAdj(u)) {
      if (state.get(v) === 1) {
        const cyclePath = [...stack.slice(stack.indexOf(v)), v];
        if (!cyclePath.some(node => targetSet.has(node))) continue;
        let reportFrom = u;
        let reportTo = v;
        if (!targetSet.has(reportFrom)) {
          const idx = cyclePath.findIndex(node => targetSet.has(node));
          reportFrom = cyclePath[idx];
          reportTo = cyclePath[idx + 1] ?? v;
        }
        const key = `${reportFrom}->${reportTo}`;
        if (!reported.has(key)) {
          reported.add(key);
          findings.push({
            filePath: reportFrom,
            line: edgeLine.get(key) ?? 1,
            order: 4,
            code: 'prompt-dependency-cycle',
            category: 'prompt dependency',
            defaultSeverity: 'warn',
            detail: `Prompt dependency cycle detected (${cyclePath.join(' -> ')}). Break the cycle by extracting a shared contract or inverting the dependency over an injected port.`,
            fix: `Break the dependency cycle "${reportFrom} -> ${reportTo}" by extracting a shared contract or injecting a <port>.<op> interface`,
          });
        }
      } else if (!state.get(v)) dfs(v);
    }
    stack.pop();
    state.set(u, 2);
  };
  for (const promptPath of targetPrompts) if (!state.get(promptPath)) dfs(promptPath);
  return findings;
}
