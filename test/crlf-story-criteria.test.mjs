import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { hasAcceptance } from '../src/test-selection.mjs';
import {
  bindScenarioCriteriaText,
  compileScenarioText,
  extractStoryCriteria,
  numberedStoryCriteria,
} from '../src/scenario-compile.mjs';
import { lintStory } from '../src/story-lint.mjs';
import { collectStoryUnboundCriteriaFindings } from '../src/core/lint/story-criteria-parity.mjs';
import { storyCriteria } from '../src/runtime-seam.mjs';

const REPO_ROOT = fileURLToPath(new URL('..', import.meta.url));
const PDD_BIN = join(REPO_ROOT, 'bin', 'pdd.mjs');

const toCrlf = text => text.replace(/\n/g, '\r\n');
const toCr = text => text.replace(/\n/g, '\r');
const toMixed = text =>
  text
    .split('\n')
    .map((line, i) => (i % 2 === 0 ? `${line}\r\n` : `${line}\n`))
    .join('');

const STORY_NUMBERED_WITH_FLOW = [
  '# Greeter flow',
  '',
  '## Flow',
  '',
  '1. User opens terminal',
  '2. User runs greeter',
  '',
  '## Acceptance criteria  \t',
  '',
  '1. Prints hello on stdout',
  '   with trailing newline.',
  '2. Exits with code 0.',
  '',
  '## Notes',
  '',
  '1. Unrelated numbered note.',
  '',
].join('\n');

const STORY_BULLETED = [
  '# Bulleted story',
  '',
  '## Acceptance',
  '',
  '- Returns 200 OK',
  '- Includes JSON body',
  '  with status field',
  '',
  '## Extra',
  '',
  '- Not a criterion',
  '',
].join('\n');

test('CRLF Bug #1: hasAcceptance matches LF, CRLF, CR, mixed endings, BOM, and trailing spaces identically while rejecting non-headings', () => {
  for (const variant of [
    STORY_NUMBERED_WITH_FLOW,
    toCrlf(STORY_NUMBERED_WITH_FLOW),
    toCr(STORY_NUMBERED_WITH_FLOW),
    toMixed(STORY_NUMBERED_WITH_FLOW),
    `\uFEFF## Acceptance criteria\r\n\r\n1. Works.\r\n`,
    STORY_BULLETED,
    toCrlf(STORY_BULLETED),
    toCr(STORY_BULLETED),
  ]) {
    assert.equal(hasAcceptance(variant), true);
  }

  for (const nonMatch of [
    '',
    '# Title\r\n\r\nNo criteria heading here.\r\n',
    '  ## Acceptance criteria\r\n\r\n1. Indented heading.\r\n',
    'See ## Acceptance criteria\r\n\r\n1. Inline heading.\r\n',
    '## Acceptance Criteria Notes\r\n\r\n1. Extra text on heading.\r\n',
  ]) {
    assert.equal(hasAcceptance(nonMatch), false, `expected false for ${JSON.stringify(nonMatch)}`);
  }
});

test('CRLF Bug #1: numberedStoryCriteria, extractStoryCriteria, and runtime-seam storyCriteria have exact LF vs CRLF/CR/mixed parity', () => {
  const expectedNumbered = [
    'Prints hello on stdout with trailing newline.',
    'Exits with code 0.',
  ];
  const expectedBullets = [
    'Returns 200 OK',
    'Includes JSON body with status field',
  ];

  for (const variant of [
    STORY_NUMBERED_WITH_FLOW,
    toCrlf(STORY_NUMBERED_WITH_FLOW),
    toCr(STORY_NUMBERED_WITH_FLOW),
    toMixed(STORY_NUMBERED_WITH_FLOW),
  ]) {
    assert.deepEqual(numberedStoryCriteria(variant, { requireHeading: true }), expectedNumbered);
    assert.deepEqual(numberedStoryCriteria(variant, { requireHeading: false }), expectedNumbered);
    assert.deepEqual(extractStoryCriteria(variant), expectedNumbered);
    assert.deepEqual(storyCriteria(variant), expectedNumbered);
  }

  for (const variant of [
    STORY_BULLETED,
    toCrlf(STORY_BULLETED),
    toCr(STORY_BULLETED),
    toMixed(STORY_BULLETED),
  ]) {
    assert.deepEqual(numberedStoryCriteria(variant, { requireHeading: true }), []);
    assert.deepEqual(extractStoryCriteria(variant), expectedBullets);
    assert.deepEqual(storyCriteria(variant), expectedBullets);
  }
});

test('CRLF Bug #1: compileScenarioText, bindScenarioCriteriaText, lintStory, and story-criteria-parity produce identical output for LF and CRLF Stories', () => {
  const shortScenario = JSON.stringify({
    story_path: 'user_stories/greet.md',
    entry_path: 'prompts/greet.prompt.md',
    steps: [
      {
        id: 's1',
        op: 'cli',
        input: { argv: [] },
        checks: {
          1: ['result', '/stdout', '=', 'hello\n'],
          2: ['result', '/exit_code', '=', 0],
        },
      },
    ],
  }, null, 2);

  const lfCompiled = compileScenarioText(shortScenario, {
    path: 'tests/greet.json',
    storyPath: 'user_stories/greet.md',
    storySource: STORY_NUMBERED_WITH_FLOW,
  });
  const crlfCompiled = compileScenarioText(shortScenario, {
    path: 'tests/greet.json',
    storyPath: 'user_stories/greet.md',
    storySource: toCrlf(STORY_NUMBERED_WITH_FLOW),
  });
  assert.equal(lfCompiled.refusal, null);
  assert.equal(crlfCompiled.refusal, null);
  assert.equal(crlfCompiled.text, lfCompiled.text);
  assert.deepEqual(crlfCompiled.doc.criteria.map(c => c.text), [
    'Prints hello on stdout with trailing newline.',
    'Exits with code 0.',
  ]);

  const lfBound = bindScenarioCriteriaText(shortScenario, {
    path: 'tests/greet.json',
    storyPath: 'user_stories/greet.md',
    storySource: STORY_NUMBERED_WITH_FLOW,
  });
  const crlfBound = bindScenarioCriteriaText(shortScenario, {
    path: 'tests/greet.json',
    storyPath: 'user_stories/greet.md',
    storySource: toCrlf(STORY_NUMBERED_WITH_FLOW),
  });
  assert.equal(lfBound.refusal, null);
  assert.equal(crlfBound.refusal, null);
  assert.equal(crlfBound.text, lfBound.text);

  for (const variant of [toCrlf(STORY_NUMBERED_WITH_FLOW), toCr(STORY_NUMBERED_WITH_FLOW)]) {
    assert.deepEqual(
      lintStory(variant, { path: 'user_stories/greet.md' }),
      lintStory(STORY_NUMBERED_WITH_FLOW, { path: 'user_stories/greet.md' }),
    );
  }

  const partialScenario = JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/greet.md',
    criteria: [
      { id: 'AC1', text: 'Prints hello on stdout with trailing newline.' },
      { id: 'AC2', text: 'Exits with code 0.' },
    ],
    initial_world: {},
    steps: [
      {
        step_id: 's1',
        entry_path: 'prompts/greet.prompt.md',
        operation: 'cli',
        input: {},
        checks: [{ criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'hello\n' }],
      },
    ],
  });
  const lfParity = collectStoryUnboundCriteriaFindings({
    storyPaths: ['user_stories/greet.md'],
    scopedFiles: ['user_stories/greet.md', 'tests/greet.json'],
    readFile: p => (p === 'user_stories/greet.md' ? STORY_NUMBERED_WITH_FLOW : partialScenario),
  });
  const crlfParity = collectStoryUnboundCriteriaFindings({
    storyPaths: ['user_stories/greet.md'],
    scopedFiles: ['user_stories/greet.md', 'tests/greet.json'],
    readFile: p => (p === 'user_stories/greet.md' ? toCrlf(STORY_NUMBERED_WITH_FLOW) : partialScenario),
  });
  assert.equal(lfParity.length, 1);
  assert.deepEqual(crlfParity, lfParity);
});

test('CRLF Bug #1 (CLI E2E): pdd status --json, status --files --json, and lint --json recognize CRLF Stories identically to LF', t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-crlf-e2e-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const home = join(dir, 'home');
  const repo = join(dir, 'repo');
  mkdirSync(home, { recursive: true });
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });

  writeFileSync(join(repo, 'prompts/g.prompt.md'), '# G\n\nOwn `bin/g.py`.\n\n## Dependencies\n\nNone.\n');
  writeFileSync(
    join(repo, 'tests/g.json'),
    JSON.stringify({
      story_path: 'user_stories/g.md',
      entry_path: 'prompts/g.prompt.md',
      steps: [
        {
          id: 's1',
          op: 'cli',
          input: { argv: [] },
          checks: {
            1: ['result', '/stdout', '=', 'hello\n'],
            2: ['result', '/exit_code', '=', 0],
          },
        },
      ],
    }, null, 2) + '\n',
  );
  writeFileSync(join(repo, 'user_stories/g.md'), STORY_NUMBERED_WITH_FLOW);
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo });
  execFileSync('git', ['add', '-A'], { cwd: repo });
  execFileSync('git', ['-c', 'user.email=t@example.com', '-c', 'user.name=t', 'commit', '-qm', 'init'], { cwd: repo });

  const env = { ...process.env, HOME: home, PDD_NO_SKILL_SYNC: '1' };
  const runPdd = args => spawnSync(process.execPath, [PDD_BIN, ...args], { cwd: repo, env, encoding: 'utf8' });

  const lfStatus = runPdd(['status', '--json']);
  assert.equal(lfStatus.status, 0, lfStatus.stderr);
  const lfStatusDoc = JSON.parse(lfStatus.stdout);
  assert.equal(lfStatusDoc.counts.stories, 1);

  const lfFiles = runPdd(['status', '--files', '--json']);
  assert.equal(lfFiles.status, 0, lfFiles.stderr);
  const lfFilesDoc = JSON.parse(lfFiles.stdout);
  assert.equal(lfFilesDoc.stories.length, 1);

  // Convert Story to Windows CRLF
  writeFileSync(join(repo, 'user_stories/g.md'), toCrlf(STORY_NUMBERED_WITH_FLOW));

  const crlfStatus = runPdd(['status', '--json']);
  assert.equal(crlfStatus.status, 0, crlfStatus.stderr);
  const crlfStatusDoc = JSON.parse(crlfStatus.stdout);
  assert.equal(crlfStatusDoc.counts.stories, lfStatusDoc.counts.stories);
  assert.equal(crlfStatusDoc.counts.tests, lfStatusDoc.counts.tests);
  assert.equal(crlfStatusDoc.counts.orphans, 0);

  const crlfFiles = runPdd(['status', '--files', '--json']);
  assert.equal(crlfFiles.status, 0, crlfFiles.stderr);
  const crlfFilesDoc = JSON.parse(crlfFiles.stdout);
  assert.equal(crlfFilesDoc.stories.length, lfFilesDoc.stories.length);
  assert.deepEqual(crlfFilesDoc.stories, lfFilesDoc.stories);

  // Offline lint reads the CRLF Story like LF. The runtime preflight that pdd lint also runs may still refuse
  // this test, because runtime-client's own Story parser is LF-only; pdd test refuses it the same way.
  const crlfLint = runPdd(['lint', '--json']);
  assert.ok([0, 1].includes(crlfLint.status), crlfLint.stderr);
  const crlfLintDoc = JSON.parse(crlfLint.stdout);
  assert.deepEqual(crlfLintDoc.findings.filter(f => f.category !== 'runtime preflight'), []);

  // Also prove `pdd test --affected --files --json` selects a CRLF Story (when no preceding
  // numbered flow triggers upstream runtime-client's own LF-only storyCriteria copy).
  const simpleStoryLf = '# Simple\n\n## Acceptance criteria\n\n1. Prints hello on stdout.\n';
  writeFileSync(join(repo, 'user_stories/g.md'), simpleStoryLf);
  writeFileSync(
    join(repo, 'tests/g.json'),
    JSON.stringify({
      story_path: 'user_stories/g.md',
      entry_path: 'prompts/g.prompt.md',
      steps: [
        {
          id: 's1',
          op: 'cli',
          input: { argv: [] },
          checks: { 1: ['result', '/stdout', '=', 'hello\n'] },
        },
      ],
    }, null, 2) + '\n',
  );
  execFileSync('git', ['add', '-A'], { cwd: repo });
  execFileSync('git', ['-c', 'user.email=t@example.com', '-c', 'user.name=t', 'commit', '-qm', 'simple'], { cwd: repo });
  writeFileSync(join(repo, 'user_stories/g.md'), toCrlf(simpleStoryLf));

  const crlfAffected = runPdd(['test', '--affected', '--files', '--json']);
  assert.equal(crlfAffected.status, 0, crlfAffected.stderr);
  const crlfAffectedDoc = JSON.parse(crlfAffected.stdout);
  assert.deepEqual(crlfAffectedDoc.affected_stories, ['user_stories/g.md']);
});
