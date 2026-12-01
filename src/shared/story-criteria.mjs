// Prompt: prompts/cli/scenario-compile.prompt.md

// Layer-0 shared Story line-ending normalization, Acceptance Criteria heading detection,
// and numbered/bulleted criteria extraction across LF, Windows CRLF, CR, and mixed endings.

const PY_SPACE = '[\t\n\v\f\r\x1c-\x1f \x85\xa0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000]';
const PY_SPACE_CHAR = new RegExp(PY_SPACE);
const PY_SPACE_RUN = new RegExp(`${PY_SPACE}+`);

function pyStrip(text) {
  let start = 0;
  let end = text.length;
  while (start < end && PY_SPACE_CHAR.test(text[start])) start += 1;
  while (end > start && PY_SPACE_CHAR.test(text[end - 1])) end -= 1;
  return start === 0 && end === text.length ? text : text.slice(start, end);
}

const pyWords = text => text.split(PY_SPACE_RUN).filter(Boolean).join(' ');

function pySplitLines(text) {
  const lines = text.split(/\r\n|[\n\r\v\f\x1c\x1d\x1e\x85\u2028\u2029]/);
  if (lines.at(-1) === '') lines.pop();
  return lines;
}

const AC_HEADING = /(?<![^\n])(#{2,3})[ \t]+Acceptance(?:[ \t]+Criteria)?[ \t]*:?[ \t]*(?![^\n])/i;
const NUMBERED_ITEM = /^([1-9][0-9]*)[.)][ \t]+(.+)$/;
const BULLET_ITEM = /(?<![^\n])[ \t]*[-*][ \t]+([\s\S]+?)(?=\n[ \t]*[-*][ \t]+|(?![\s\S]))/g;

export function normalizeLineEndings(text) {
  if (typeof text !== 'string' || !text) return '';
  return text.replace(/^\uFEFF/, '').replace(/\r\n?/g, '\n');
}

export function hasAcceptanceHeading(text) {
  if (typeof text !== 'string' || !text) return false;
  return AC_HEADING.test(normalizeLineEndings(text));
}

export function numberedStoryCriteria(source, { requireHeading = false } = {}) {
  const normalized = normalizeLineEndings(source);
  if (!normalized) return [];
  const heading = AC_HEADING.exec(normalized);
  if (requireHeading && !heading) return [];
  const body = heading ? normalized.slice(heading.index + heading[0].length) : normalized;
  const result = [];
  let current = null;
  let expected = 1;
  for (const line of pySplitLines(body)) {
    const match = NUMBERED_ITEM.exec(line);
    if (match) {
      if (Number(match[1]) !== expected) {
        if (result.length || current !== null) break;
        continue;
      }
      if (current !== null) result.push(current.join(' '));
      current = [pyStrip(match[2])];
      expected += 1;
    } else if (current !== null) {
      if (!pyStrip(line) || line.startsWith('#')) {
        result.push(current.join(' '));
        current = null;
      } else {
        current.push(pyStrip(line));
      }
    }
  }
  if (current !== null) result.push(current.join(' '));
  return result;
}

export function extractStoryCriteria(source) {
  const normalized = normalizeLineEndings(source);
  if (!normalized) return [];
  const result = numberedStoryCriteria(normalized);
  if (result.length) return result;
  const heading = AC_HEADING.exec(normalized);
  if (!heading) return result;
  const body = normalized.slice(heading.index + heading[0].length);
  const level = heading[1].length;
  const nextHeadingRe = new RegExp(`(?<![^\\n])#{1,${level}}[ \\t]+`);
  const next = nextHeadingRe.exec(body);
  const section = next ? body.slice(0, next.index) : body;
  return [...section.matchAll(BULLET_ITEM)].map(match => pyWords(match[1]));
}
