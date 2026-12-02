// Prompt: prompts/cli/story-lint.prompt.md
import { isAbsolute } from 'node:path';
import { extractStoryCriteria, normalizeLineEndings } from './shared/story-criteria.mjs';

const canonicalStoryPath = value => typeof value === 'string' && value.trim().length > 0 && value.length <= 1000 && !isAbsolute(value)
  && !/[\\\x00-\x1f\x7f]/.test(value) && !value.split('/').some(part => !part || part === '.' || part === '..' || part.toLowerCase() === '.git');

export function isLintableStoryPath(path) {
  if (!canonicalStoryPath(path) || !/\.md$/i.test(path)) return false;
  const parts = path.split('/'), base = parts.at(-1).toLowerCase();
  if (base === 'plan.md' || base === 'readme.md') return false;
  const dirs = parts.slice(0, -1);
  if (dirs.includes('user_stories')) return true;
  for (let i = 0; i < dirs.length - 1; i++) {
    if (dirs[i] === 'pdd' && dirs[i + 1] === 'stories') return true;
  }
  return false;
}

const trimExcerpt = line => {
  const trimmed = line.trim();
  return trimmed.length <= 140 ? trimmed : `${trimmed.slice(0, 139)}…`;
};

function stripFencesAndCommentsPreservingLines(normalized) {
  const withoutComments = normalized.replace(/<!--[\s\S]*?-->/g, comment => comment.replace(/[^\n]/g, ' '));
  const lines = withoutComments.split('\n');
  const out = [];
  let fence = null;
  let criteriaHeadingLine = null;

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    const fenceMatch = line.match(/^\s*(`{3,}|~{3,})(.*)$/);
    if (fenceMatch) {
      const token = fenceMatch[1], rest = fenceMatch[2];
      if (!fence) {
        if (!(token[0] === '`' && rest.includes('`'))) {
          fence = { char: token[0], len: token.length };
          out.push('');
          continue;
        }
      } else if (token[0] === fence.char && token.length >= fence.len && /^\s*$/.test(rest)) {
        fence = null;
        out.push('');
        continue;
      }
    }
    if (fence) {
      out.push('');
      continue;
    }
    if (criteriaHeadingLine === null && /^#{2,3}[ \t]+Acceptance(?:[ \t]+Criteria)?[ \t]*:?[ \t]*$/i.test(line)) {
      criteriaHeadingLine = i + 1;
    }
    out.push(line);
  }
  return { cleaned: out.join('\n'), criteriaHeadingLine };
}

export function lintStory(text, { path = 'user_stories/story.md', criteriaHygiene = true, hasPairedScenario = true } = {}) {
  const normalized = normalizeLineEndings(String(text ?? ''));
  const rawLines = normalized.split('\n');
  const { cleaned, criteriaHeadingLine } = stripFencesAndCommentsPreservingLines(normalized);
  const problems = [];

  if (criteriaHygiene) {
    const criteria = extractStoryCriteria(cleaned);
    if (criteria.length === 0) {
      const firstIdx = rawLines.findIndex(row => row.trim().length > 0);
      const lineNo = criteriaHeadingLine ?? (firstIdx >= 0 ? firstIdx + 1 : 1);
      const excerpt = trimExcerpt(rawLines[lineNo - 1] ?? '');
      if (hasPairedScenario) {
        const message = criteriaHeadingLine === null
          ? 'Story paired with a scenario JSON has 0 acceptance criteria. Add "## Acceptance criteria" with 1 to 6 concrete, user-observable acceptance items.'
          : '"## Acceptance criteria" lists 0 acceptance items. Add 1 to 6 concrete, user-observable numbered or bulleted acceptance items.';
        problems.push({
          path,
          line: lineNo,
          code: 'story-missing-criteria',
          severity: 'error',
          message,
          fix: `Add 1 to 6 numbered acceptance criteria under "## Acceptance criteria" in ${path}`,
          excerpt,
        });
      } else {
        const message = criteriaHeadingLine === null
          ? 'Story has 0 acceptance criteria and no paired scenario JSON. Add "## Acceptance criteria" with concrete user-observable items if this is a testable Story.'
          : '"## Acceptance criteria" lists 0 acceptance items.';
        problems.push({
          path,
          line: lineNo,
          code: 'story-no-criteria',
          severity: 'warn',
          message,
          fix: `Add numbered acceptance criteria under "## Acceptance criteria" in ${path}`,
          excerpt,
        });
      }
    }
  }

  problems.sort((a, b) => a.line - b.line);
  const ok = hasPairedScenario ? problems.length === 0 : !problems.some(p => p.severity === 'error');
  return { ok, path, problems };
}

export function lintStories(entries = [], { criteriaHygiene = false, hasPairedScenario = true } = {}) {
  const problems = [];
  for (const entry of entries) {
    if (!entry || !isLintableStoryPath(entry.path)) continue;
    const paired = entry.hasPairedScenario !== undefined ? entry.hasPairedScenario : hasPairedScenario;
    problems.push(...lintStory(entry.text, { path: entry.path, criteriaHygiene, hasPairedScenario: paired }).problems);
  }
  return { ok: !problems.some(p => p.severity !== 'warn'), problems };
}

export function formatStoryLint(result) {
  if (!result || result.ok || !result.problems?.length) return '';
  const rows = ['Story quality check failed:'];
  for (const { path, line, code, message, excerpt } of result.problems) {
    rows.push(`  ${path}:${line} [${code}] ${message}`);
    if (excerpt) rows.push(`    > ${excerpt}`);
  }
  rows.push('Rewrite the Story in user-observable terms: name who uses the behavior, what they do and what they see; keep implementation details in module prompts or tests.');
  return rows.join('\n');
}
