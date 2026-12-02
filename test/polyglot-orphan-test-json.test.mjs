import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { chmodSync, mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { tmpdir } from 'node:os';
import { fileURLToPath } from 'node:url';
import { matchTests } from '../src/test-selection.mjs';
import { findTests } from '../src/runtime-seam.mjs';
import { isCandidateScenarioJson } from '../src/core/lint/story-criteria-parity.mjs';
import { runVerifyGate } from '../src/autopilot/verify-gate.mjs';

const REPO_ROOT = fileURLToPath(new URL('..', import.meta.url));
const PDD_BIN = join(REPO_ROOT, 'bin', 'pdd.mjs');

const put = (repo, rel, content) => {
  mkdirSync(dirname(join(repo, rel)), { recursive: true });
  writeFileSync(join(repo, rel), content);
};

const initRepo = (t, prefix, files) => {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const repo = join(dir, 'repo');
  const home = join(dir, 'home');
  mkdirSync(repo, { recursive: true });
  mkdirSync(home, { recursive: true });
  for (const [rel, content] of Object.entries(files)) put(repo, rel, content);
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo });
  execFileSync('git', ['add', '-A'], { cwd: repo });
  execFileSync('git', ['-c', 'user.email=t@example.com', '-c', 'user.name=t', 'commit', '-qm', 'init'], { cwd: repo });
  return { dir, repo, home };
};

const VALID_STORY = '# Alpha\n\n## Acceptance criteria\n\n1. Prints ok.\n';
const VALID_V1_SCENARIO = storyPath => JSON.stringify({
  schema_version: 'prompt-runtime.program-scenario.v1',
  story_path: storyPath,
  criteria: [{ id: 'AC1', text: 'Prints ok.' }],
  initial_world: {},
  steps: [
    {
      step_id: 's1',
      entry_path: 'prompts/alpha.prompt.md',
      operation: 'cli',
      input: { argv: [] },
      checks: [{ criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'ok\n' }],
    },
  ],
}, null, 2) + '\n';

const VALID_SHORT_SCENARIO = storyPath => JSON.stringify({
  story_path: storyPath,
  entry_path: 'prompts/alpha.prompt.md',
  steps: [
    {
      id: 's1',
      op: 'cli',
      input: { argv: [] },
      checks: { 1: ['result', '/stdout', '=', 'ok\n'] },
    },
  ],
}, null, 2) + '\n';

test('Polyglot Bug #3: path-level classifiers across test-selection and story-criteria-parity agree on *.cases.json, *.app-map.json, and tooling configs', () => {
  const nonScenarioPaths = [
    'tests/runtime/667_orchestrator.cases.json',
    'tests/cases.json',
    'tests/api-cases.json',
    'tests/runtime/neutral-937.app-map.json',
    'tests/app-map.json',
    'tests/pdd.json',
    'tests/tsconfig.test.json',
    'tests/fixtures/seed.json',
    'test/golden/expected.json',
  ];
  for (const p of nonScenarioPaths) {
    assert.equal(isCandidateScenarioJson(p), false, `story-criteria-parity should exclude ${p}`);
  }
  const matched = matchTests(['user_stories/alpha.md'], ['user_stories/alpha.md', 'tests/alpha.json', ...nonScenarioPaths]);
  assert.deepEqual(matched.tests.map(t => t.path), ['tests/alpha.json']);
  assert.deepEqual(matched.orphans, []);
});

test('Polyglot Bug #3 (Go toml-test CLI E2E): non-PDD polyglot repo with JSON test vectors reports 0 orphans in status, files, and lint', t => {
  const files = {
    'go.mod': 'module example.com/toml\n\ngo 1.22\n',
    'decode.go': 'package toml\n',
  };
  for (let i = 0; i < 15; i += 1) {
    files[`internal/toml-test/tests/valid/array/case-${i}.json`] = JSON.stringify({
      a: [{ type: 'bool', value: i % 2 === 0 ? 'true' : 'false' }],
    }) + '\n';
  }
  files['internal/toml-test/tests/invalid/bad.json'] = '["not", "a", "scenario"]\n';
  const { repo, home } = initRepo(t, 'pdd-poly-go-', files);

  const env = { ...process.env, HOME: home, PDD_NO_SKILL_SYNC: '1' };
  const runPdd = args => spawnSync(process.execPath, [PDD_BIN, ...args], { cwd: repo, env, encoding: 'utf8' });

  const statusRes = runPdd(['status', '--json']);
  assert.equal(statusRes.status, 0, statusRes.stderr);
  const statusDoc = JSON.parse(statusRes.stdout);
  assert.equal(statusDoc.counts.stories, 0);
  assert.equal(statusDoc.counts.orphans, 0);
  assert.deepEqual(statusDoc.orphans, []);

  const filesRes = runPdd(['status', '--files', '--json']);
  assert.equal(filesRes.status, 0, filesRes.stderr);
  const filesDoc = JSON.parse(filesRes.stdout);
  assert.deepEqual(filesDoc.orphans, []);

  const lintRes = runPdd(['lint', '--json']);
  assert.equal(lintRes.status, 0, lintRes.stderr);
  const lintDoc = JSON.parse(lintRes.stdout);
  assert.equal(lintDoc.ok, true);
  assert.equal(lintDoc.counts.scenarios, 0);
  assert.deepEqual(lintDoc.problems, []);
});

test('Polyglot Bug #3 (Python PDD repo + genuine orphans): excludes *.cases.json, native cases manifests, app-maps, fixtures, and symlinks while STILL catching genuine orphan PDD scenarios', t => {
  const { dir, repo, home } = initRepo(t, 'pdd-poly-py-', {
    'prompts/alpha.prompt.md': '# Alpha\n\n## Dependencies\n\nNone.\n',
    'user_stories/alpha.md': VALID_STORY,
    'tests/alpha.json': VALID_V1_SCENARIO('user_stories/alpha.md'),
    // Non-scenario polyglot files that must NOT be reported as orphans:
    'tests/runtime/667_orchestrator.cases.json': JSON.stringify({
      artifact_kind: 'Independent acceptance trace observations',
      story: '../../user_stories/667.md',
      cases: [{ id: 'c1' }],
    }) + '\n',
    'tests/runtime/durable-contention-862.json': JSON.stringify({
      artifact_kind: 'Non-executable trace observations',
      story_path: 'user_stories/durable.md',
      cases: [{ id: 'c1' }],
    }) + '\n',
    'tests/runtime/neutral-937.app-map.json': JSON.stringify({
      schema_version: 'prompt-runtime.app-map.v1',
      name: 'neutral',
      initial_screen: 'home',
    }) + '\n',
    'tests/valid/vector.json': JSON.stringify({ input: 1, expected: 2 }) + '\n',
    'tests/unreadable.json': '{"fixture": true}\n',
    // Genuine orphan PDD scenarios that MUST STILL be caught:
    'tests/orphan-v1.json': VALID_V1_SCENARIO('user_stories/deleted-v1.md'),
    'tests/orphan-short.json': VALID_SHORT_SCENARIO('user_stories/deleted-short.md'),
    // Broken matched scenario MUST still pair by name (never hidden by content):
    'user_stories/broken.md': VALID_STORY,
    'tests/broken.json': '{not valid json\n',
  });

  // Unreadable non-scenario fixture and escaping symlink must never crash discovery or leak
  chmodSync(join(repo, 'tests/unreadable.json'), 0o000);
  const outside = join(dir, 'outside-secret.json');
  writeFileSync(outside, VALID_V1_SCENARIO('user_stories/secret.md'));
  symlinkSync(outside, join(repo, 'tests/escaping-link.json'));

  let found;
  assert.doesNotThrow(() => { found = findTests({ root: repo }); });
  assert.deepEqual(
    found.orphans.map(o => o.path),
    ['tests/orphan-short.json', 'tests/orphan-v1.json'],
  );
  assert.deepEqual(
    found.tests.map(item => item.path),
    ['tests/alpha.json', 'tests/broken.json'],
  );
  assert.match(found.tests.find(item => item.path === 'tests/broken.json').error, /not valid JSON/i);

  const env = { ...process.env, HOME: home, PDD_NO_SKILL_SYNC: '1' };
  const statusRes = spawnSync(process.execPath, [PDD_BIN, 'status', '--json'], { cwd: repo, env, encoding: 'utf8' });
  assert.equal(statusRes.status, 0, statusRes.stderr);
  const statusDoc = JSON.parse(statusRes.stdout);
  assert.equal(statusDoc.counts.stories, 2);
  assert.equal(statusDoc.counts.tests, 2);
  assert.deepEqual(statusDoc.orphans, ['tests/orphan-short.json', 'tests/orphan-v1.json']);
});

test('Polyglot Bug #3 (0 Stories + deleted last Story): genuine orphan PDD scenario is STILL caught even when 0 Stories exist', t => {
  const { repo } = initRepo(t, 'pdd-poly-zero-stories-', {
    'tests/deleted-last-story.json': VALID_V1_SCENARIO('user_stories/deleted-last-story.md'),
    'tests/valid/toml-vector.json': JSON.stringify({ key: { type: 'string', value: 'x' } }) + '\n',
  });
  const found = findTests({ root: repo });
  assert.deepEqual(found.stories, []);
  assert.deepEqual(found.orphans.map(o => o.path), ['tests/deleted-last-story.json']);
});

test('Polyglot Bug #3 (Autopilot verify-gate): editing polyglot JSON fixtures in a real git repo does NOT trigger pdd test, while editing a real PDD scenario DOES', async t => {
  const { repo } = initRepo(t, 'pdd-poly-vgate-', {
    'go.mod': 'module example.com/demo\n',
    'internal/toml-test/tests/valid/bool.json': '{"a": true}\n',
    'tests/runtime/foo.cases.json': '{"cases": []}\n',
  });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: repo });

  // Commit 1: edit only Go JSON fixture + Python *.cases.json
  put(repo, 'internal/toml-test/tests/valid/bool.json', '{"a": false}\n');
  put(repo, 'tests/runtime/foo.cases.json', '{"cases": [{"id": "c1"}]}\n');
  execFileSync('git', ['add', '-A'], { cwd: repo });
  execFileSync('git', ['-c', 'user.email=t@example.com', '-c', 'user.name=t', 'commit', '-qm', 'polyglot fixtures'], { cwd: repo });
  const shaFixtures = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: repo, encoding: 'utf8' }).trim();

  const cmdsFixtures = [];
  const resFixtures = await runVerifyGate({
    worktreePath: repo,
    baseRef: 'origin/main',
    expectedHeadSha: shaFixtures,
    execFn: async (bin, args) => {
      if (bin === process.execPath) cmdsFixtures.push(args);
      return { exitCode: 0, stdout: 'ok\n' };
    },
  });
  assert.equal(resFixtures.passed, true);
  assert.equal(cmdsFixtures.some(a => a[1] === 'test'), false, `should NOT run pdd test for polyglot JSON fixtures: ${JSON.stringify(cmdsFixtures)}`);

  // Commit 2: add a real PDD scenario JSON
  put(repo, 'tests/alpha.json', VALID_V1_SCENARIO('user_stories/alpha.md'));
  execFileSync('git', ['add', '-A'], { cwd: repo });
  execFileSync('git', ['-c', 'user.email=t@example.com', '-c', 'user.name=t', 'commit', '-qm', 'real pdd scenario'], { cwd: repo });
  const shaScenario = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: repo, encoding: 'utf8' }).trim();

  const cmdsScenario = [];
  const resScenario = await runVerifyGate({
    worktreePath: repo,
    baseRef: 'origin/main',
    expectedHeadSha: shaScenario,
    execFn: async (bin, args) => {
      if (bin === process.execPath) cmdsScenario.push(args);
      return { exitCode: 0, stdout: 'ok\n' };
    },
  });
  assert.equal(resScenario.passed, true);
  assert.equal(cmdsScenario.some(a => a[1] === 'test'), true, `MUST run pdd test when a real PDD scenario JSON changes: ${JSON.stringify(cmdsScenario)}`);
});
