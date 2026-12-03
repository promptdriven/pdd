// Generated from prompts/cli/svg-layout.prompt.md.
// Structural .ui.svg link/XML/viewBox validator emitting coded findings (zero app-map/scenario or prose-regex policing).
import { posix } from 'node:path';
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

export function appearanceTarget(raw) {
  const clean = raw.trim().split(/[?#]/, 1)[0];
  if (/^[a-z][a-z\d+.-]*:/i.test(clean)) return null;
  let path;
  try { path = decodeURIComponent(clean); } catch { return null; }
  return /^(?!\/)(?![a-z][a-z\d+.-]*:)[^\\<>*]+$/i.test(path)
    && /.+\.(?:ui\.svg|css)$/i.test(posix.basename(path)) ? path : null;
}

export function appearancePathCandidates(path, prompt) {
  return [posix.join(posix.dirname(prompt), path), posix.normalize(path)];
}

export function appearanceReferences(rawPrompt) {
  const allLinks = new Map();
  if (!/\.svg|\.css|%/i.test(rawPrompt)) return allLinks;
  const cleaned = stripPromptMetadataPreservingLines(rawPrompt);
  const { proseLines } = scanMarkdownLinesAndFences(cleaned);
  const maskedLines = stripInlineCodeSpansPreservingLines(proseLines);

  const refs = new Map();
  for (const { text } of maskedLines) {
    const match = REF_DEF_RE.exec(text);
    if (match && !refs.has(normalizeKey(match[1]))) {
      refs.set(normalizeKey(match[1]), (match[2] || match[3]).trim());
    }
  }

  const record = (raw, lineNo) => {
    const path = appearanceTarget(raw);
    if (path) allLinks.set(path, Math.min(lineNo, allLinks.get(path) ?? lineNo));
  };
  const inline = /\[[^[\]\r\n]*\]\(\s*(?:<([^>\r\n]+)>|([^\s)\r\n]+))(?:\s+["'][^)\r\n]*)?\)/g;
  const reference = /\[([^\]\n]+)\](?:\[([^\]\n]*)\])?(?![(:])/g;
  const img = /<img\s+(?:[^>"']|"[^"]*"|'[^']*')*>/gi;
  const attr = /\s+([^\s=<>"']+)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>]+))/g;
  for (const { lineNo, text } of proseLines) {
    for (const match of text.matchAll(/(?<![`\\])(`+)([^`\n]+)\1(?!`)/g)) record(match[2], lineNo);
  }
  const masked = [];
  for (const { lineNo, text } of maskedLines) {
    masked[lineNo - 1] = text;
    if (REF_DEF_RE.test(text)) continue;
    for (const match of text.matchAll(inline)) {
      if (text[match.index - 1] !== '\\') record(match[1] || match[2], lineNo);
    }
    if (refs.size) {
      for (const match of text.matchAll(reference)) {
        if (text[match.index - 1] === '\\') continue;
        const target = refs.get(normalizeKey(match[2] || match[1]));
        if (target) record(target, lineNo);
      }
    }
  }
  const prose = masked.join('\n');
  let cursor = 0;
  let lineNo = 1;
  for (const tag of prose.matchAll(img)) {
    while (cursor < tag.index) {
      if (prose[cursor++] === '\n') lineNo++;
    }
    for (const match of tag[0].matchAll(attr)) {
      if (match[1].toLowerCase() === 'src') {
        record(match[2] ?? match[3] ?? match[4], lineNo);
        break;
      }
    }
  }
  return allLinks;
}

/**
 * Check appearance asset paths and validate SVG structure. Populates statsOut.drawings.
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
    const isSvg = /\.ui\.svg$/i.test(drawing);
    const assetKind = isSvg ? 'drawing' : 'stylesheet';
    if (!drawingCheckCache.has(drawing)) {
      try {
        const drawingNfc = drawing.normalize('NFC');
        if (allowedSet.size > 0 && !allowedSet.has(drawingNfc)) {
          const ci = lowerAllowedMap.get(drawingNfc.toLowerCase());
          if (ci && ci.normalize('NFC') !== drawingNfc) {
            drawingCheckCache.set(drawing, {
              ok: false,
              missingOrCase: true,
              code: 'broken-relative-link',
              part: assetKind,
              message: `case mismatch: linked as "${drawing}" but Git-visible file is "${ci}" (fails on case-sensitive Linux CI)`,
            });
            return drawingCheckCache.get(drawing);
          }
        }
        const raw = safeRead(root, drawing, policy, dirCache);
        if (isSvg) validateSvgXml(raw);
        drawingCheckCache.set(drawing, { ok: true });
      } catch (error) {
        const isMissing = error?.code === 'ENOENT' || /case mismatch/i.test(String(error?.message ?? ''));
        const code = error?.code && String(error.code).startsWith('svg-')
          ? error.code
          : (error?.part === 'viewBox' ? 'svg-invalid-viewbox' : (error?.part ? 'svg-invalid-xml' : 'broken-relative-link'));
        drawingCheckCache.set(drawing, {
          ok: false,
          missingOrCase: isMissing,
          code,
          part: error?.part || assetKind,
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
    const badComment = /\.ui\.svg/i.test(rawPrompt) && findMalformedMarkdownComment(rawPrompt);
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
    const resolvedByDrawing = new Map();
    for (const [path, lineNo] of appearanceReferences(rawPrompt)) {
      const [relative, rootRelative] = appearancePathCandidates(path, prompt);
      const drawing = !checkDrawing(relative).missingOrCase || checkDrawing(rootRelative).missingOrCase
        ? relative : rootRelative;
      resolvedByDrawing.set(drawing, Math.min(lineNo, resolvedByDrawing.get(drawing) ?? lineNo));
    }

    for (const drawing of [...resolvedByDrawing.keys()].sort()) {
      const lineNo = resolvedByDrawing.get(drawing) ?? 1;
      const inRepo = Boolean(drawing && drawing !== '..' && !drawing.startsWith('../'));
      if (inRepo && /\.ui\.svg$/i.test(drawing)) validatedDrawings.add(drawing);
      const checked = checkDrawing(drawing);
      if (!checked.ok) {
        if (skipMissingDrawing && checked.missingOrCase) continue;
        const severity = checked.code === 'svg-invalid-viewbox' ? 'warn' : 'error';
        const targetPath = inRepo && checked.code !== 'broken-relative-link' ? drawing : prompt;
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
          fix: checked.code === 'broken-relative-link'
            ? `Add ${drawing} or correct its path in ${prompt}`
            : checked.code === 'svg-unsafe-content'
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
  const lines = findings.map(f => `Warning: ${f.detail}.`);
  return [...new Set(lines)].sort();
}
