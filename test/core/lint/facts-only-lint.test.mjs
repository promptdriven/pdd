import '../../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { runLocalLint, runOfflineLintCore } from '../../../src/core/lint/run-local-lint.mjs';

const PDD_BIN = join(dirname(fileURLToPath(import.meta.url)), '..', '..', '..', 'bin', 'pdd.mjs');

function makeRepo(t, files, { git = true } = {}) {
  const scratch = mkdtempSync(join(tmpdir(), 'pdd-facts-lint-'));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const repo = join(scratch, 'repo');
  for (const [rel, text] of Object.entries(files)) {
    mkdirSync(dirname(join(repo, rel)), { recursive: true });
    writeFileSync(join(repo, rel), typeof text === 'string' ? text : `${JSON.stringify(text, null, 2)}\n`);
  }
  mkdirSync(repo, { recursive: true });
  if (git) {
    execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo });
    execFileSync('git', ['add', '-A'], { cwd: repo });
  }
  return { repo, home: join(scratch, 'home') };
}

const lintJson = (repo, home) => {
  const res = spawnSync(process.execPath, [PDD_BIN, 'lint', '--json'], { cwd: repo, env: { ...process.env, HOME: home }, encoding: 'utf8', timeout: 30_000 });
  return { status: res.status, doc: JSON.parse(res.stdout) };
};
const codes = (doc, code) => doc.findings.filter(f => f.code === code);
const sink = () => { let text = ''; return { write(s) { text += String(s); }, get text() { return text; } }; };

const greetStory = '# Greet\n\nAs a user, I want a greeting.\n\n## Acceptance criteria\n\n1. Greeting Ada returns "Hello, Ada".\n';
const greetStep = id => ({
  step_id: id,
  entry_path: 'prompts/greet.prompt.md',
  operation: 'greet',
  input: { name: 'Ada' },
  checks: [{ criterion_id: 'AC1', target: 'result', path: '', op: 'equals', value: 'Hello, Ada' }],
});
const greetTest = (steps = 1) => ({
  schema_version: 'prompt-runtime.program-scenario.v1',
  story_path: 'user_stories/greet.md',
  criteria: [{ id: 'AC1', text: 'Greeting Ada returns "Hello, Ada".' }],
  initial_world: {},
  steps: Array.from({ length: steps }, (_, i) => greetStep(`s${i + 1}`)),
});
const greetPrompt = '# Greet\n\nReturn "Hello, <name>" for the given name.\n\n## Dependencies\n\nNone.\n';

test('pdd lint reports the runtime refusal that pdd test makes locally, with the runtime code', t => {
  const { repo, home } = makeRepo(t, { 'user_stories/greet.md': greetStory, 'tests/greet.json': greetTest() });
  const broken = lintJson(repo, home);
  assert.equal(broken.status, 1);
  assert.equal(codes(broken.doc, 'entry-missing').length, 1);
  assert.equal(codes(broken.doc, 'entry-missing')[0].severity, 'error');

  mkdirSync(join(repo, 'prompts'));
  writeFileSync(join(repo, 'prompts', 'greet.prompt.md'), greetPrompt);
  execFileSync('git', ['add', '-A'], { cwd: repo });
  const fixed = lintJson(repo, home);
  assert.equal(fixed.status, 0);
  assert.equal(fixed.doc.findings.filter(f => f.category === 'runtime preflight').length, 0);
});

test('runtime preflight port: one finding per cause, warnings stay warnings, fixtures and config are respected', t => {
  const { repo } = makeRepo(t, { 'prompts/greet.prompt.md': greetPrompt });
  const calls = [];
  const stale = { code: 'interface-stale', section: 'interface', message: 'prompts/greet.prompt.md changed after its interface was approved.' };
  const port = {
    findTests: () => ({
      visible: new Set(['prompts/greet.prompt.md']),
      tests: [{ path: 'tests/a.json' }, { path: 'tests/b.json' }, { path: 'fixtures/demo/tests/c.json' }],
    }),
    preflight: input => {
      calls.push(input);
      return {
        rows: [
          { test: 'tests/a.json', refusals: [stale, { ...stale, message: 'prompts/greet.prompt.md has a prose_sha256 that is not current.' }], warnings: ['Warning: tests/a.json reads as a Number.'] },
          { test: 'tests/b.json', refusals: [stale], warnings: [] },
        ],
        warnings: ['Warning: oversized Story: user_stories/a.md (tests/a.json) has 16 scenario steps (limit: 15).'],
      };
    },
  };

  const core = runOfflineLintCore({ cwd: repo }, { runtimePreflight: port });
  assert.equal(calls.length, 1);
  assert.deepEqual(calls[0].selected.map(x => x.path), ['tests/a.json', 'tests/b.json']);
  assert.equal(calls[0].allowMissingInterfaces, true);
  assert.equal(core.exitCode, 1);
  assert.equal(core.problems.length, 1);
  const refused = core.findings.filter(f => f.code === 'interface-stale');
  assert.equal(refused.length, 1);
  assert.equal(refused[0].path, 'prompts/greet.prompt.md');
  assert.equal(core.findings.filter(f => f.code === 'runtime-warning' && f.severity === 'warn').length, 2);

  writeFileSync(join(repo, 'pdd.json'), `${JSON.stringify({ lint: { rules: { 'interface-stale': 'warn' } } })}\n`);
  const relaxed = runOfflineLintCore({ cwd: repo }, { runtimePreflight: port });
  assert.equal(relaxed.exitCode, 0);
  assert.equal(relaxed.findings.filter(f => f.code === 'interface-stale' && f.severity === 'warn').length, 1);

  const out = sink(), err = sink();
  const broken = { findTests: () => { throw new Error('boom'); }, preflight: () => ({ rows: [] }) };
  assert.equal(runLocalLint({ cwd: repo, json: true }, { stdout: out, stderr: err, runtimePreflight: broken }), 0);
  assert.equal(JSON.parse(out.text).notes.length, 1);
});

test('graph rules report one finding per real cause: direct native-only links and cycle groups', t => {
  const prompt = (title, deps = []) => `# ${title}\n\nDo ${title}.\n\n## Dependencies\n\n${deps.length ? deps.map(d => `- [${d}](${d}.prompt.md)`).join('\n') : 'None.'}\n`;
  const native = '---\nkind: native-only\nreason: Opens a SQLite file.\n---\n\n# Store\n\nStore rows.\n\n## Dependencies\n\nNone.\n';
  const { repo } = makeRepo(t, {
    'prompts/store.prompt.md': native,
    'prompts/repo.prompt.md': prompt('repo', ['store']),
    'prompts/service.prompt.md': prompt('service', ['repo']),
    'prompts/api.prompt.md': prompt('api', ['service', 'store']),
    'prompts/a.prompt.md': prompt('a', ['b', 'c']),
    'prompts/b.prompt.md': prompt('b', ['a', 'c']),
    'prompts/c.prompt.md': prompt('c', ['a', 'b']),
    'prompts/d.prompt.md': prompt('d', ['e']),
    'prompts/e.prompt.md': prompt('e', ['d']),
  });
  const core = runOfflineLintCore({ cwd: repo });
  const inverted = core.findings.filter(f => f.code === 'inverted-native-only-dependency');
  assert.deepEqual(inverted.map(f => f.path).sort(), ['prompts/api.prompt.md', 'prompts/repo.prompt.md']);
  const cycles = core.findings.filter(f => f.code === 'prompt-dependency-cycle');
  assert.deepEqual(cycles.map(f => f.path).sort(), ['prompts/a.prompt.md', 'prompts/d.prompt.md']);
});

test('SVG prompt comment check skips inline code spans but still flags a real broken comment', t => {
  const svg = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 50"><text x="1" y="20">OK</text></svg>\n';
  const promptText = extra => `# Screen\n\n![Screen](screen.ui.svg)\n\nA comment starts with \`<!--\` and ends with \`-->\`; \`\`<!-- x\`\` is code too.\n${extra}\n## Dependencies\n\nNone.\n`;
  const { repo } = makeRepo(t, { 'prompts/screen.ui.svg': svg, 'prompts/screen.prompt.md': promptText('') });
  const svgXml = core => core.findings.filter(f => f.code === 'svg-invalid-xml');
  assert.equal(svgXml(runOfflineLintCore({ cwd: repo })).length, 0);

  writeFileSync(join(repo, 'prompts/screen.prompt.md'), promptText('\n<!-- never closed\n'));
  assert.equal(svgXml(runOfflineLintCore({ cwd: repo })).length, 1);
});

test('scenario size comes from the runtime warning only; old lint.scenario config is ignored with a note', t => {
  const { repo, home } = makeRepo(t, {
    'prompts/greet.prompt.md': greetPrompt,
    'user_stories/greet.md': greetStory,
    'tests/greet.json': greetTest(16),
    'pdd.json': { lint: { scenario: { max_steps: 10 } } },
  });
  const { status, doc } = lintJson(repo, home);
  assert.equal(status, 0);
  assert.equal(codes(doc, 'scenario-oversized').length, 0);
  assert.equal(codes(doc, 'lint-config-invalid').length, 0);
  assert.equal(codes(doc, 'runtime-warning').length, 1);
  assert.equal(doc.notes.length, 1);
});

test('pdd lint works without .git: it walks the files on disk and skips node_modules', t => {
  const { repo, home } = makeRepo(t, {
    'prompts/greet.prompt.md': greetPrompt,
    'user_stories/greet.md': greetStory,
    'tests/greet.json': greetTest(),
    'node_modules/pkg/prompts/broken.prompt.md': '# Broken\n\n## Dependencies\n\n- [Gone](gone.prompt.md)\n',
  }, { git: false });
  const { status, doc } = lintJson(repo, home);
  assert.equal(status, 0, JSON.stringify(doc.problems));
  assert.equal(doc.counts.prompts, 1);
  assert.equal(doc.counts.tests, 1);
  assert.equal(doc.notes.length, 1, JSON.stringify(doc.notes));
});

test('--json lists prompt size as information only (bytes and lines, no finding)', t => {
  const big = `# Big\n\n${'Say café.\n'.repeat(600)}\n## Dependencies\n\nNone.\n`;
  const { repo } = makeRepo(t, { 'prompts/big.prompt.md': big, 'prompts/small.prompt.md': greetPrompt });
  const out = sink();
  assert.equal(runLocalLint({ cwd: repo, json: true }, { stdout: out, stderr: sink() }), 0);
  const doc = JSON.parse(out.text);
  assert.deepEqual(doc.metrics.prompts, [
    { path: 'prompts/big.prompt.md', bytes: Buffer.byteLength(big), lines: big.trimEnd().split('\n').length },
    { path: 'prompts/small.prompt.md', bytes: Buffer.byteLength(greetPrompt), lines: greetPrompt.trimEnd().split('\n').length },
  ]);
  assert.equal(doc.findings.length, 0);
});
