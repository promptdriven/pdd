// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

// Clean offline compact-scenario compilation check (replaces legacy `src/core/ui/scenario-lint.mjs` & regex warning scraping).
import { posix } from 'node:path';
import {
  SHORT_SCENARIO_SCHEMA,
  compileScenario,
  needsScenarioCompile,
  parseExactScenarioJson,
  validateScenarioIntegerRelations,
} from '../../scenario-compile.mjs';
import { isLintableStoryPath } from '../../story-lint.mjs';
import { isCandidateScenarioJsonPath } from '../../shared/test-paths.mjs';
import { readSafeUtf8 } from './diagnostics.mjs';
import { FIXTURE_DIR } from './lint-scope.mjs';

export function collectScenarioCompileFindings({
  realRoot,
  scenarioPaths = [],
  scopedFiles = [],
  readFile,
} = {}) {
  if (!Array.isArray(scenarioPaths) || !scenarioPaths.length) return [];
  const read = typeof readFile === 'function' ? readFile : (p => readSafeUtf8(realRoot, p));
  const scopedSet = new Set(scopedFiles);
  const storyByStem = new Map();
  for (const rel of scopedFiles) {
    if (!isLintableStoryPath(rel)) continue;
    const stem = posix.basename(rel).replace(/\.md$/i, '');
    if (!storyByStem.has(stem)) storyByStem.set(stem, rel);
  }

  const findings = [];
  for (const relPath of [...new Set(scenarioPaths)].sort()) {
    if (FIXTURE_DIR.test(relPath) || !isCandidateScenarioJsonPath(relPath, { allowDunderTests: true })) continue;
    const raw = read(relPath);
    if (typeof raw !== 'string' || !raw.trim()) continue;

    let doc;
    try {
      doc = parseExactScenarioJson(raw);
    } catch {
      // Syntax errors are reported once under unified `invalid-json`.
      continue;
    }
    if (!doc || typeof doc !== 'object' || Array.isArray(doc)) continue;
    const baseStem = posix.basename(relPath, '.json');
    const primaryStem = baseStem.split('.')[0];
    const isNativeCases = baseStem === 'cases'
      || baseStem.endsWith('-cases')
      || Array.isArray(doc.cases)
      || String(doc.schema_version ?? '').startsWith('pdd.native-cases.');
    if (isNativeCases) continue;

    const parentTestsPrefix = (() => {
      const m = /^(.+?)\/tests?\//.exec(relPath);
      return m ? `${m[1]}/` : '';
    })();
    const siblingStory = parentTestsPrefix
      ? [baseStem, primaryStem]
        .flatMap(s => [`${parentTestsPrefix}user_stories/journeys/${s}.md`, `${parentTestsPrefix}user_stories/${s}.md`])
        .find(cand => scopedSet.has(cand)) ?? null
      : null;
    const pairedStoryPath = siblingStory ?? storyByStem.get(baseStem) ?? storyByStem.get(primaryStem) ?? null;
    const isCandidateShort = pairedStoryPath !== null
      || typeof doc.story_path === 'string'
      || doc.schema_version === SHORT_SCENARIO_SCHEMA
      || typeof doc.entry_path === 'string'
      || typeof doc.entry_paths === 'string'
      || (Array.isArray(doc.entry_paths) && doc.entry_paths.some(ep => typeof ep === 'string' && ep.length > 0))
      || (Array.isArray(doc.steps) && doc.steps.some(s => s && typeof s === 'object' && (
        typeof s.entry_path === 'string'
        || typeof s.op === 'string'
        || typeof s.operation === 'string'
        || typeof s.call === 'string'
        || (s.checks !== undefined && s.checks !== null)
      )));
    if (!isCandidateShort) continue;
    const hasExplicitStoryPath = typeof doc.story_path === 'string' && doc.story_path.trim().length > 0;
    if (!needsScenarioCompile(doc)) {
      const intRelRefusal = validateScenarioIntegerRelations(doc);
      if (intRelRefusal) {
        const loc = intRelRefusal.section ? `(${intRelRefusal.section}) ` : '';
        findings.push({
          filePath: relPath,
          line: 1,
          order: 10,
          code: 'compact-scenario-compile',
          category: 'scenario',
          defaultSeverity: 'error',
          detail: `${loc}compact scenario compile failed [${intRelRefusal.code}]: ${intRelRefusal.message}`,
          fix: intRelRefusal.hint || `Fix the integer_relation expression in ${relPath} (use {"field": "/ptr"} with leading "/" and string {"integer": "123"})`,
          rerun: 'pdd lint',
        });
      }
      if (parentTestsPrefix && !hasExplicitStoryPath && pairedStoryPath && !pairedStoryPath.startsWith('user_stories/')) {
        findings.push({
          filePath: relPath,
          line: 1,
          order: 10,
          code: 'pdd-no-story',
          category: 'scenario',
          defaultSeverity: 'error',
          detail: `${relPath} is in a nested test directory and omits "story_path", so runtime preflight cannot pair it with "${pairedStoryPath}"`,
          fix: `Add "story_path": "${pairedStoryPath}" to ${relPath}`,
          rerun: 'pdd lint',
        });
      }
      continue;
    }

    const targetStoryPath = typeof doc.story_path === 'string' && doc.story_path.trim()
      ? doc.story_path.trim().replace(/^\.\//, '')
      : pairedStoryPath;
    const storySource = targetStoryPath && (scopedSet.size === 0 || scopedSet.has(targetStoryPath))
      ? read(targetStoryPath)
      : null;

    const compiled = compileScenario(doc, {
      path: relPath,
      storyPath: pairedStoryPath,
      storySource: typeof storySource === 'string' ? storySource : null,
    });
    if (compiled.refusal) {
      const r = compiled.refusal;
      const loc = r.section ? `(${r.section}) ` : '';
      findings.push({
        filePath: relPath,
        line: 1,
        order: 10,
        code: 'compact-scenario-compile',
        category: 'scenario',
        defaultSeverity: 'error',
        detail: `${loc}compact scenario compile failed [${r.code}]: ${r.message}`,
        fix: r.hint || `Fix the compact scenario structure or operator in ${relPath} (see stories.md in the pdd skill or run \`pdd help prompting\`)`,
        rerun: 'pdd lint',
      });
    } else if (Array.isArray(compiled.warnings)) {
      for (const w of compiled.warnings) {
        const msg = typeof w?.message === 'string' ? w.message.replace(/^Warning:\s*/i, '').trim() : '';
        if (!msg) continue;
        findings.push({
          filePath: relPath,
          line: 1,
          order: 11,
          code: typeof w?.code === 'string' && w.code ? w.code : 'compact-scenario-warning',
          category: 'scenario',
          defaultSeverity: 'warn',
          detail: msg,
        });
      }
    }
  }
  return findings;
}
