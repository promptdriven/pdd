// Generated from prompts/cli/svg-layout.prompt.md.
// Inert XML safety, finite/sane viewBox validation, and workspace-guarded exact-case file reads for .ui.svg lint.
import { lstatSync, readdirSync, readFileSync } from 'node:fs';
import { relative, resolve, sep } from 'node:path';
import { runtimeWorkspaceSlice, workspace } from '../../shared/workspace-policy.mjs';
import appearanceRules from './svg-appearance-rules.json' with { type: 'json' };

const { requireRuntimePath } = runtimeWorkspaceSlice();

const MAX_VIEWBOX_ASPECT_RATIO = 50;
const MAX_VIEWBOX_COORD = 1_000_000;
const MIN_VIEWBOX_DIM = 1e-3;
const STRICT_NUMBER_RE = /^[+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?$/i;
const SAFE_DATA_IMAGE_RE = /^data:image\/(?:png|jpe?g|gif|webp|avif|bmp|x-icon|vnd\.microsoft\.icon);base64,[A-Za-z0-9+/=\s]+$/i;
const SAFE_URL_REF_RE = /url\(\s*(['"]?)(?:#[^)'"\s]+|data:image\/(?:png|jpe?g|gif|webp|avif|bmp|x-icon|vnd\.microsoft\.icon);base64,[A-Za-z0-9+/=\s]+)\1\s*\)/gi;
const SVG_NS = 'http://www.w3.org/2000/svg';
const XML_NS = 'http://www.w3.org/XML/1998/namespace';
const XLINK_NS = 'http://www.w3.org/1999/xlink';

function svgError(message, code, part = 'drawing', line = 1) {
  const err = new Error(message);
  err.code = code;
  err.part = part;
  err.line = line;
  return err;
}

export function decodeXml(text) {
  if (/&(?!(?:amp|lt|gt|quot|apos|#\d+|#x[\da-f]+);)/i.test(text)) throw svgError('invalid XML entity', 'svg-invalid-xml');
  return text.replace(/&([^;\s]+);/g, (_, value) => {
    const named = { amp: '&', lt: '<', gt: '>', quot: '"', apos: "'" };
    if (value in named) return named[value];
    const number = /^#x[\da-f]+$/i.test(value) ? parseInt(value.slice(2), 16) : /^#\d+$/.test(value) ? Number(value.slice(1)) : NaN;
    if (!Number.isInteger(number) || number <= 0 || number > 0x10ffff || (number >= 0xd800 && number <= 0xdfff)) {
      throw svgError('invalid XML entity', 'svg-invalid-xml');
    }
    return String.fromCodePoint(number);
  });
}

function hasExactCaseSegment(dirPath, segment, dirCache) {
  let entries = dirCache?.get(dirPath);
  if (!entries) {
    try {
      entries = new Set(readdirSync(dirPath).map(name => name.normalize('NFC')));
    } catch {
      return false;
    }
    if (dirCache) dirCache.set(dirPath, entries);
  }
  return entries.has(segment.normalize('NFC'));
}

export function safeRead(root, path, policy = null, dirCache = null) {
  requireRuntimePath(policy ?? workspace.policy({ root }), { path, from: 'SVG advice' });
  const absRoot = resolve(root);
  const full = resolve(absRoot, path);
  const rel = relative(absRoot, full);
  if (!rel || rel === '..' || rel.startsWith(`..${sep}`) || resolve(absRoot, rel) !== full) throw Error('path escapes repository');
  const parts = rel.split(sep);
  let cur = absRoot;
  for (let i = 0; i < parts.length; i++) {
    const seg = parts[i];
    if (!hasExactCaseSegment(cur, seg, dirCache)) {
      const nextPath = resolve(cur, seg);
      try {
        lstatSync(nextPath);
        throw Error(`case mismatch on disk for "${rel.split(sep).join('/')}" (fails on case-sensitive Linux CI)`);
      } catch (err) {
        if (err?.message?.startsWith('case mismatch')) throw err;
        throw err;
      }
    }
    cur = resolve(cur, seg);
    const stat = lstatSync(cur);
    if (stat.isSymbolicLink()) throw Error('symlink paths are not allowed');
    if (i === parts.length - 1 && !stat.isFile()) throw Error('not a regular file');
  }
  return readFileSync(full, 'utf8');
}

export function markupTokens(source) {
  const tokens = source.match(/<!--[\s\S]*?(?:-->|$)|<!\[CDATA\[[\s\S]*?(?:\]\]>|$)|<(?:[^<>"']|"[^"]*"|'[^']*')*>|[^<]+|</g) || [];
  for (const token of tokens) {
    if (token.startsWith('<!--') && (!token.endsWith('-->') || token.slice(4, -3).includes('--') || token.slice(4, -3).endsWith('-'))) {
      throw svgError('malformed or nested markup comment', 'svg-invalid-xml');
    }
    if (token.startsWith('<![CDATA[') && !token.endsWith(']]>')) {
      throw svgError('unterminated CDATA section', 'svg-invalid-xml');
    }
  }
  return tokens;
}

export function stripComments(source) {
  return markupTokens(String(source ?? '')).filter(token => !token.startsWith('<!--')).join('');
}

/**
 * Validate SVG viewBox attribute: must parse to 4 finite numbers (minX minY width height),
 * width > 0, height > 0, sane coordinate magnitude (<= 1_000_000, dim >= 1e-3), and aspect ratio <= 50:1.
 */
export function validateSvgViewBox(rawViewBox) {
  const trimmed = String(rawViewBox ?? '').trim();
  if (!trimmed || /^,|,$|,\s*,/.test(trimmed)) {
    return `invalid viewBox ${JSON.stringify(rawViewBox)}: expected 4 finite numbers "minX minY width height"`;
  }
  const tokens = trimmed.split(/[\s,]+/).filter(Boolean);
  if (tokens.length !== 4 || tokens.some(t => !STRICT_NUMBER_RE.test(t))) {
    return `invalid viewBox ${JSON.stringify(rawViewBox)}: expected 4 finite numbers "minX minY width height"`;
  }
  const [minX, minY, width, height] = tokens.map(Number);
  if (!Number.isFinite(minX) || !Number.isFinite(minY) || !Number.isFinite(width) || !Number.isFinite(height)) {
    return `invalid viewBox ${JSON.stringify(rawViewBox)}: all 4 numbers must be finite`;
  }
  if (width <= 0 || height <= 0) {
    return `invalid viewBox ${JSON.stringify(rawViewBox)}: width (${width}) and height (${height}) must be positive`;
  }
  if (width < MIN_VIEWBOX_DIM || height < MIN_VIEWBOX_DIM) {
    return `invalid viewBox ${JSON.stringify(rawViewBox)}: dimensions (${width}x${height}) are below minimum usable size`;
  }
  const ratio = Math.max(width / height, height / width);
  if (!Number.isFinite(ratio) || ratio > MAX_VIEWBOX_ASPECT_RATIO) {
    return `invalid viewBox ${JSON.stringify(rawViewBox)}: aspect ratio ${ratio.toFixed(1)}:1 exceeds ${MAX_VIEWBOX_ASPECT_RATIO}:1 limit`;
  }
  if (Math.abs(minX) > MAX_VIEWBOX_COORD || Math.abs(minY) > MAX_VIEWBOX_COORD || width > MAX_VIEWBOX_COORD || height > MAX_VIEWBOX_COORD) {
    return `invalid viewBox ${JSON.stringify(rawViewBox)}: coordinate magnitude exceeds ${MAX_VIEWBOX_COORD} (risks <1px hairline collapse)`;
  }
  return null;
}

function breaks(text) {
  return (text.match(/\r\n|[\r\n]/g) ?? []).length;
}

function refuseAppearance(feature, line) {
  throw svgError(`unsafe SVG ${feature}`, 'svg-unsafe-content', 'drawing', line);
}

function validateStylesheet(css, line) {
  if (/[<&]/.test(css)) refuseAppearance('content in element <style>', line);
  if (/@import|url\s*\(/i.test(css.replace(SAFE_URL_REF_RE, ''))) {
    throw svgError('external SVG stylesheet resources are not allowed in element <style>', 'svg-unsafe-content', 'drawing', line);
  }
}

function trimAttributeWhitespace(value) {
  return value.replace(/^\p{White_Space}+|\p{White_Space}+$/gu, '');
}

function validDecoration(value) {
  const tokens = trimAttributeWhitespace(value).toLowerCase().split(/\p{White_Space}+/u);
  return (tokens.length === 1 && tokens[0] === 'none')
    || tokens.every(token => appearanceRules.textDecoration.includes(token));
}

function validAppearanceAttribute(tag, name, namespace, value) {
  if (namespace === XML_NS) {
    if (name === 'space') return value === 'default' || value === 'preserve';
    return name === 'lang' && (value === '' || /^[A-Za-z]{1,8}(?:-[A-Za-z0-9]{1,8})*$/.test(value));
  }
  if (namespace !== null && !(namespace === XLINK_NS && name === 'href')) return false;
  if (name === 'dx' || name === 'dy') {
    const offset = trimAttributeWhitespace(value).replace(/px$/, '');
    return tag === 'tspan' && STRICT_NUMBER_RE.test(offset) && Number.isFinite(Number(offset));
  }
  if (!appearanceRules.attributes.includes(name)) return false;
  if (name === 'aria-label') return true;
  if (name === 'data-scope' && value !== 'context-only') return false;
  if (name === 'text-decoration' && !validDecoration(value)) return false;
  if (/@import|expression\p{White_Space}*\(|-moz-binding|behavior\p{White_Space}*:|\\|\/\*|\*\/|\b(?:var|env|attr|paint)\p{White_Space}*\(/iu.test(value)) return false;
  if (appearanceRules.functionAttributes.includes(name)) {
    for (const [, fn] of value.matchAll(/([a-zA-Z_-][a-zA-Z0-9_-]*)\p{White_Space}*\(/gu)) {
      if (!appearanceRules.functions.includes(fn.toLowerCase())) return false;
    }
  }
  if (name !== 'style') return true;
  if (/[@<>]/.test(value)) return false;
  return value.split(';').every(declaration => {
    if (!trimAttributeWhitespace(declaration)) return true;
    const colon = declaration.indexOf(':');
    if (colon === -1) return false;
    const property = trimAttributeWhitespace(declaration.slice(0, colon)).toLowerCase();
    return appearanceRules.inlineStyle.includes(property)
      && (property !== 'text-decoration' || validDecoration(declaration.slice(colon + 1)));
  });
}

export function validateSvgXml(source) {
  const xmlDeclaration = /^\uFEFF?<\?xml(?=\s)[\s\S]*?\?>/.exec(source);
  const start = xmlDeclaration?.[0].length ?? 0;
  const declaration = /<!\s*(DOCTYPE|ENTITY)|<\?([^\s?]*)/i.exec(source.slice(start));
  if (declaration) {
    const name = declaration[1]?.toUpperCase() ?? declaration[2];
    refuseAppearance(`declaration ${name || '<?'}`, 1 + breaks(source.slice(0, start + declaration.index)));
  }
  source = source.replace(/^\uFEFF/, '');
  const tokens = markupTokens(source);
  const stack = [];
  let roots = 0;
  let rootViewBox = undefined;
  let nextLine = 1;
  for (const token of tokens) {
    const line = nextLine;
    nextLine += breaks(token);
    if (token.startsWith('<!--')) continue;
    if (token.startsWith('<?xml')) continue;
    const parent = stack.at(-1);
    if (token.startsWith('</')) {
      const close = /^<\/([\w:-]+)\s*>$/.exec(token);
      if (!close || stack.pop()?.tag !== close[1]) throw svgError('malformed XML closing tag', 'svg-invalid-xml');
      if (parent.css !== undefined) validateStylesheet(parent.css.join(''), parent.line);
    } else if (token.startsWith('<') && !token.startsWith('<![CDATA[')) {
      const match = /^<([\w:-]+)((?:\s+[\s\S]*?)?)\s*(\/?)>$/.exec(token);
      if (!match) throw svgError('malformed XML element', 'svg-invalid-xml');
      if (parent?.css !== undefined) refuseAppearance('content in element <style>', parent.line);
      const [, tag, raw, self] = match;
      const attrs = Object.create(null);
      const attrLines = Object.create(null);
      const namespaces = Object.create(parent?.namespaces ?? null);
      namespaces.xml = XML_NS;
      let remainder = raw.trimStart();
      let attrLine = line + breaks(raw.slice(0, raw.length - remainder.length));
      while (remainder) {
        const attr = /^([\w:-]+)\s*=\s*("[^"]*"|'[^']*')\s*/.exec(remainder);
        if (!attr || attr[1] in attrs) throw svgError('malformed XML attributes', 'svg-invalid-xml');
        attrs[attr[1]] = decodeXml(attr[2].slice(1, -1));
        attrLines[attr[1]] = attrLine;
        attrLine += breaks(attr[0]);
        if (attr[1] === 'xmlns') namespaces[''] = attrs[attr[1]];
        if (attr[1].startsWith('xmlns:')) namespaces[attr[1].slice(6)] = attrs[attr[1]];
        remainder = remainder.slice(attr[0].length);
      }
      const tagParts = tag.split(':');
      const local = tagParts.pop();
      const prefix = tagParts[0] ?? '';
      if (!stack.length) {
        if (local !== 'svg' || roots++) throw svgError('expected one SVG root', 'svg-invalid-xml');
        if (Object.hasOwn(attrs, 'viewBox')) rootViewBox = attrs.viewBox;
      }
      if (tagParts.length > 1 || namespaces[prefix] !== SVG_NS || !appearanceRules.elements.includes(local)) {
        refuseAppearance(`content: element <${tag}>`, line);
      }
      for (const [name, value] of Object.entries(attrs)) {
        if (name === 'xmlns' || name.startsWith('xmlns:')) continue;
        const attrParts = name.split(':');
        const localName = attrParts.pop();
        const attrPrefix = attrParts[0] ?? null;
        const namespace = attrPrefix === null ? null : namespaces[attrPrefix];
        if (attrParts.length > 1 || !validAppearanceAttribute(local, localName, namespace, value)) {
          refuseAppearance(`content: attribute "${name}" on <${tag}>`, attrLines[name]);
        }
        if (namespace === XML_NS || localName === 'aria-label') continue;
        if ((localName === 'href' && !(value.startsWith('#') && value.length > 1
          || (local === 'image' && SAFE_DATA_IMAGE_RE.test(value.trim()))))
          || /url\s*\(/i.test(value.replace(SAFE_URL_REF_RE, ''))) {
          throw svgError(`external SVG resources are not allowed in attribute "${name}" on <${tag}>`, 'svg-unsafe-content', 'drawing', attrLines[name]);
        }
      }
      if (!self) stack.push({ tag, namespaces, line, css: local === 'style' ? [] : undefined });
    } else {
      const text = token.startsWith('<![CDATA[') ? token.slice(9, -3) : decodeXml(token);
      if (!parent && text.trim()) throw svgError('text outside SVG root', 'svg-invalid-xml');
      parent?.css?.push(text);
    }
  }
  if (stack.length || roots !== 1 || tokens.join('') !== source) throw svgError('malformed SVG', 'svg-invalid-xml');
  if (rootViewBox !== undefined) {
    const vbErr = validateSvgViewBox(rootViewBox);
    if (vbErr) {
      throw svgError(vbErr, 'svg-invalid-viewbox', 'viewBox');
    }
  }
  return { ok: true, viewBox: rootViewBox ?? null };
}
