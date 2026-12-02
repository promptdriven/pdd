// Generated from prompts/cli/svg-layout.prompt.md.
// Structural .ui.svg link/XML/viewBox validator emitting coded findings (zero app-map/scenario or prose-regex policing).
import { dirname, relative, resolve, sep } from 'node:path';
import { workspace } from '../../shared/workspace-policy.mjs';
import {
  scanMarkdownLinesAndFences,
  stripInlineCodeSpansPreservingLines,
  stripPromptMetadataPreservingLines,
} from '../lint/prompt-metadata.mjs';
import { safeRead, validateSvgXml } from './svg-xml.mjs';

const normalizeKey = text => String(text ?? '').trim().replace(/\s+/g, ' ').toLowerCase();
const REF_DEF_RE = /^[ \t]*\[([^\]\r\n]+)\]:[ \t]*(?:<([^>#\r\n]+)(?:#[^>\r\n]*)?>|([^\s>#\r\n]+)(?:#[^\s>\r\n]*)?)(?:[ \t]+(?:"[^"\n]*"|'[^'\n]*'|\([^)\n]*\)))?[ \t]*$/;

function findMalformedMarkdownComment(rawText) {
  const cleaned = stripPromptMetadataPreservingLines(rawText);
  const lines = String(cleaned ?? '').split(/\r?\n/);
  let activeFence = null;
  const outside = [];
  for (const line of lines) {
    if (activeFence) {
      const close = line.match(/^ {0,3}(`{3,}|~{3,})\s*$/);
      if (close && close[1][0] === activeFence.char && close[1].length >= activeFence.len) activeFence = null;
      outside.push('');
      continue;
    }
    const open = line.match(/^ {0,3}(`{3,}|~{3,})(.*)$/);
    if (open && !(open[1][0] === '`' && open[2].includes('`'))) {
      activeFence = { char: open[1][0], len: open[1].length };
      outside.push('');
      continue;
    }
    outside.push(line);
  }
  const text = outside.join('\n');
  let pos = 0;
  while (pos < text.length) {
    const start = text.indexOf('<!--', pos);
    if (start < 0) break;
    // An inline code span that opens first hides the comment (CommonMark): skip to its closing backtick run.
    const tick = text.indexOf('`', pos);
    if (tick >= 0 && tick < start) {
      let open = tick;
      while (text[open] === '`') open++;
      const run = open - tick;
      const paragraphEnd = text.slice(open).search(/\n[ \t]*\n/);
      const close = text.slice(open, paragraphEnd < 0 ? undefined : open + paragraphEnd).search(new RegExp(`(?<!\`)\`{${run}}(?!\`)`));
      pos = close < 0 ? open : open + close + run;
      continue;
    }
    const end = text.indexOf('-->', start + 4);
    if (end < 0) return 'unterminated HTML comment';
    const body = text.slice(start + 4, end);
    if (body.includes('<!--') || body.includes('--') || body.endsWith('-')) {
      return 'malformed HTML comment';
    }
    pos = end + 3;
  }
  return null;
}

function extractSvgLinkInfo(rawPrompt) {
  const cleaned = stripPromptMetadataPreservingLines(rawPrompt);
  const { proseLines } = scanMarkdownLinesAndFences(cleaned);
  const maskedLines = stripInlineCodeSpansPreservingLines(proseLines);

  const refs = new Map();
  for (const { text } of maskedLines) {
    const rm = REF_DEF_RE.exec(text);
    if (rm) refs.set(normalizeKey(rm[1]), (rm[2] || rm[3]).trim());
  }

  const allLinks = new Map(); // rawTarget -> firstLine
  const uploadCaptured = new Set();
  const isLocalSvg = value => Boolean(value) && !/^(?:[a-z][a-z\d+.-]*:|\/\/|#)/i.test(value) && /\.ui\.svg(?:#.*)?$/i.test(value);
  const record = (rawValue, lineNo, isImage, inDeps) => {
    if (!isLocalSvg(rawValue)) return;
    const clean = rawValue.split('#')[0].split('?')[0].trim();
    if (!clean) return;
    if (!allLinks.has(clean)) allLinks.set(clean, lineNo);
    if (isImage || inDeps) uploadCaptured.add(clean);
  };

  const inlineRe = /(!?)\[[^[\]\r\n]*\]\(\s*(?:<([^>#\r\n]+)(?:#[^>\r\n]*)?>|([^\s)#\r\n]+)(?:#[^\s)\r\n]*)?)(?:\s+["'][^)\r\n]*)?\)/g;
  const refUseRe = /(!?)\[([^[\]\r\n]*)\]\[([^[\]\r\n]*)\]/g;
  const shortRefRe = /(!?)\[([^[\]\r\n]+)\](?![[(:])/g;

  let inDeps = false;
  for (const { lineNo, text: line } of maskedLines) {
    const h2 = /^ {0,3}##+[ \t]+(.+)$/.exec(line);
    if (h2) {
      inDeps = /^dependencies\b/i.test(h2[1].trim());
      continue;
    }
    if (REF_DEF_RE.test(line)) continue;
    let m;
    inlineRe.lastIndex = 0;
    while ((m = inlineRe.exec(line)) !== null) record(m[2] || m[3], lineNo, m[1] === '!', inDeps);
    if (refs.size > 0) {
      refUseRe.lastIndex = 0;
      while ((m = refUseRe.exec(line)) !== null) {
        const target = refs.get(normalizeKey(m[3] || m[2]));
        if (target) record(target, lineNo, m[1] === '!', inDeps);
      }
      shortRefRe.lastIndex = 0;
      while ((m = shortRefRe.exec(line)) !== null) {
        const target = refs.get(normalizeKey(m[2]));
        if (target) record(target, lineNo, m[1] === '!', inDeps);
      }
    }
  }
  return { allLinks, uploadCaptured };
}

const resolveDrawing = (root, prompt, link) => {
  try { return relative(root, resolve(root, dirname(prompt), decodeURIComponent(link))).split(sep).join('/'); } catch { return link; }
};

/**
 * Collect coded structural `.ui.svg` findings for prompts in scope.
 * Emits `svg-invalid-xml` (error), `svg-unsafe-content` (error), `svg-invalid-viewbox` (warn),
 * and `svg-link-syntax` (warn). Populates `statsOut.drawings`.
 */
export function collectSvgLayoutFindings({
  root,
  files = [],
  promptPaths,
  readCache = null,
  statsOut = null,
  skipMissingDrawing = false,
} = {}) {
  if (Array.isArray(promptPaths) && promptPaths.length === 0) {
    if (statsOut && typeof statsOut === 'object') statsOut.drawings = 0;
    return [];
  }
  const policy = workspace.policy({ root });
  const allowedFiles = files.filter(path => workspace.allows(policy, path));
  const allowedSet = new Set(allowedFiles.map(f => f.normalize('NFC')));
  const lowerAllowedMap = new Map();
  for (const f of allowedFiles) {
    const low = f.normalize('NFC').toLowerCase();
    if (!lowerAllowedMap.has(low)) lowerAllowedMap.set(low, f);
  }
  const dirCache = new Map();
  const readRepoFile = (r, p) => {
    if (readCache && readCache.has(p)) {
      const cached = readCache.get(p);
      if (typeof cached === 'string') return cached;
    }
    const content = safeRead(r, p, policy, dirCache);
    if (readCache) readCache.set(p, content);
    return content;
  };

  const validatedDrawings = new Set();
  const drawingCheckCache = new Map();
  const checkDrawing = drawing => {
    if (!drawingCheckCache.has(drawing)) {
      try {
        const drawingNfc = drawing.normalize('NFC');
        if (allowedSet.size > 0 && !allowedSet.has(drawingNfc)) {
          const ci = lowerAllowedMap.get(drawingNfc.toLowerCase());
          if (ci && ci.normalize('NFC') !== drawingNfc) {
            drawingCheckCache.set(drawing, {
              ok: false,
              missingOrCase: true,
              code: 'svg-invalid-xml',
              part: 'drawing',
              message: `case mismatch: linked as "${drawing}" but Git-visible file is "${ci}" (fails on case-sensitive Linux CI)`,
            });
            return drawingCheckCache.get(drawing);
          }
        }
        const raw = safeRead(root, drawing, policy, dirCache);
        validateSvgXml(raw);
        drawingCheckCache.set(drawing, { ok: true });
      } catch (error) {
        const isMissing = error?.code === 'ENOENT' || /case mismatch/i.test(String(error?.message ?? ''));
        const code = error?.code && String(error.code).startsWith('svg-')
          ? error.code
          : (error?.part === 'viewBox' ? 'svg-invalid-viewbox' : 'svg-invalid-xml');
        drawingCheckCache.set(drawing, {
          ok: false,
          missingOrCase: isMissing,
          code,
          part: error?.part || 'drawing',
          message: error?.message || String(error),
        });
      }
    }
    return drawingCheckCache.get(drawing);
  };

  const findings = [];
  const targetPrompts = [...new Set(promptPaths ?? allowedFiles.filter(path => path.endsWith('.prompt.md')))].sort();
  for (const prompt of targetPrompts) {
    let rawPrompt;
    try { rawPrompt = readRepoFile(root, prompt); }
    catch { continue; }
    if (!/\.ui\.svg/i.test(rawPrompt)) continue;
    const badComment = findMalformedMarkdownComment(rawPrompt);
    if (badComment) {
      findings.push({
        filePath: prompt,
        line: 1,
        order: 5,
        code: 'svg-invalid-xml',
        category: 'svg layout',
        defaultSeverity: 'warn',
        prompt,
        drawing: prompt,
        part: 'source',
        detail: `SVG layout ${prompt}: source: ${badComment}`,
        fix: `Fix the HTML comment syntax in ${prompt}`,
        rerun: 'pdd lint',
      });
    }
    const { allLinks, uploadCaptured } = extractSvgLinkInfo(rawPrompt);
    const resolvedByDrawing = new Map();
    const capturedDrawings = new Set();
    for (const [rawLink, lineNo] of allLinks.entries()) {
      const drawing = resolveDrawing(root, prompt, rawLink);
      if (!resolvedByDrawing.has(drawing)) resolvedByDrawing.set(drawing, lineNo);
      if (uploadCaptured.has(rawLink)) capturedDrawings.add(drawing);
    }

    for (const drawing of [...resolvedByDrawing.keys()].sort()) {
      const lineNo = resolvedByDrawing.get(drawing) ?? 1;
      const inRepo = Boolean(drawing && drawing !== '..' && !drawing.startsWith('../'));
      if (inRepo) {
        validatedDrawings.add(drawing);
        if (!capturedDrawings.has(drawing)) {
          findings.push({
            filePath: prompt,
            line: lineNo,
            order: 6,
            code: 'svg-link-syntax',
            category: 'svg layout',
            defaultSeverity: 'warn',
            drawing,
            part: 'link syntax',
            detail: `SVG drawing "${drawing}" is linked from ${prompt} only via plain Markdown link outside "## Dependencies" (skipped by scoped uploads)`,
            fix: `Link "${drawing}" with image syntax \`![label](...)\` or list it under \`## Dependencies\` in ${prompt}`,
            rerun: 'pdd lint',
          });
        }
      }
      const checked = checkDrawing(drawing);
      if (!checked.ok) {
        if (skipMissingDrawing && checked.missingOrCase) continue;
        const severity = checked.code === 'svg-invalid-viewbox' ? 'warn' : 'error';
        const targetPath = inRepo && !checked.missingOrCase ? drawing : prompt;
        const targetLine = targetPath === prompt ? lineNo : 1;
        findings.push({
          filePath: targetPath,
          line: targetLine,
          order: severity === 'error' ? 4 : 5,
          code: checked.code,
          category: 'svg layout',
          defaultSeverity: severity,
          prompt,
          drawing,
          part: checked.part,
          detail: `SVG layout ${prompt} -> ${drawing}: ${checked.part}: ${checked.message}`,
          fix: checked.code === 'svg-unsafe-content'
            ? `Remove active scripts, event handlers, unsafe DOCTYPE/entities, or external URLs from ${drawing}`
            : (checked.code === 'svg-invalid-viewbox'
              ? `Set a valid finite positive viewBox (e.g. viewBox="0 0 800 600") on the root <svg> in ${drawing}`
              : `Fix the XML syntax or drawing path in ${drawing}`),
          rerun: 'pdd lint',
        });
      }
    }
  }

  if (statsOut && typeof statsOut === 'object') {
    statsOut.drawings = validatedDrawings.size;
  }
  return findings;
}

export function lintSvgLayouts(args = {}) {
  const findings = collectSvgLayoutFindings({ ...args, skipMissingDrawing: false });
  const lines = findings.map(f => {
    const prompt = f.prompt ?? f.filePath;
    const drawing = f.drawing ?? '(drawing)';
    if (f.code === 'svg-link-syntax') {
      return `Warning: SVG layout ${prompt} -> ${drawing}: link syntax: plain Markdown link outside "## Dependencies" is skipped by scoped uploads (causes dependency-file-unreadable); use image syntax ![label](...) or link it under "## Dependencies".`;
    }
    return `Warning: ${f.detail}.`;
  });
  return [...new Set(lines)].sort();
}
