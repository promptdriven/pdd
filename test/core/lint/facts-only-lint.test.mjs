import '../../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { runOfflineLintCore } from '../../../src/core/lint/run-local-lint.mjs';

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

const lintJson = (repo, home, ...args) => {
  const res = spawnSync(process.execPath, [PDD_BIN, 'lint', '--json', ...args], { cwd: repo, env: { ...process.env, HOME: home }, encoding: 'utf8', timeout: 30_000 });
  return { status: res.status, doc: JSON.parse(res.stdout) };
};
const codes = (doc, code) => doc.findings.filter(f => f.code === code);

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
  const unknown = op => ({ code: 'unknown-target-operation', section: 'calls', message: `prompts/greet.prompt.md Calls: Unknown target operation "${op}".` });
  const closure = (story, size) => `Warning: large Story closure: user_stories/${story}.md (tests/${story}.json) reaches ${size} KiB of referenced contracts (limit: 48 KiB).`;
  const port = {
    findTests: () => ({
      visible: new Set(['prompts/greet.prompt.md', 'user_stories/a.md', 'user_stories/b.md', 'user_stories/c.md']),
      tests: ['a', 'b', 'c'].map(name => ({ path: `tests/${name}.json`, storyPath: `user_stories/${name}.md` }))
        .concat([{ path: 'fixtures/demo/tests/d.json', storyPath: 'fixtures/demo/user_stories/d.md' }]),
    }),
    preflight: input => {
      calls.push(input);
      return {
        rows: [
          { test: 'tests/a.json', refusals: [stale, { ...stale, section: 'steps[0]' }], warnings: ['Warning: tests/a.json reads as a Number.'] },
          { test: 'tests/b.json', refusals: [stale], warnings: [] },
          { test: 'tests/c.json', refusals: [unknown('records.list'), unknown('records.get')], warnings: [] },
        ],
        warnings: [closure('a', '153.1'), closure('b', '153.1'), closure('c', '60.2')],
      };
    },
  };

  const core = runOfflineLintCore({ cwd: repo }, { runtimePreflight: port });
  assert.equal(calls.length, 1);
  assert.deepEqual(calls[0].selected.map(x => x.path), ['tests/a.json', 'tests/b.json', 'tests/c.json']);
  assert.equal(calls[0].allowMissingInterfaces, true);
  assert.equal(core.exitCode, 1);
  assert.equal(core.problems.length, 3);
  assert.equal(core.findings.filter(f => f.code === 'interface-stale' && f.path === 'prompts/greet.prompt.md').length, 1);
  assert.equal(core.findings.filter(f => f.code === 'unknown-target-operation').length, 2);
  assert.equal(core.findings.filter(f => f.code === 'runtime-warning' && f.severity === 'warn').length, 3);

  writeFileSync(join(repo, 'pdd.json'), `${JSON.stringify({ lint: { rules: { 'interface-stale': 'warn' } } })}\n`);
  const relaxed = runOfflineLintCore({ cwd: repo }, { runtimePreflight: port });
  assert.equal(relaxed.problems.length, 2);
  assert.equal(relaxed.findings.filter(f => f.code === 'interface-stale' && f.severity === 'warn').length, 1);

  const refusal = new Error('workspace-config-invalid');
  const broken = { ...port, findTests: () => { throw refusal; } };
  assert.throws(() => runOfflineLintCore({ cwd: repo }, { runtimePreflight: broken }), error => error === refusal);
});

test('lint rejects invalid workspace policy and accepts a valid policy', t => {
  const { repo, home } = makeRepo(t, { 'prompts/greet.prompt.md': greetPrompt });
  for (const [policy, exit] of [
    ['{invalid', 2],
    ['{"allowed_paths":"prompts/"}', 2],
    ['{"allowed_paths":["prompts/"]}', 0],
  ]) {
    writeFileSync(join(repo, 'pdd-workspace.json'), policy);
    const result = spawnSync(process.execPath, [PDD_BIN, 'lint'], {
      cwd: repo, env: { ...process.env, HOME: home, PDD_NO_UPDATE_CHECK: '1' }, encoding: 'utf8', timeout: 30_000,
    });
    assert.equal(result.status, exit, `${result.stdout}\n${result.stderr}`);
    if (exit === 2) assert.match(result.stderr, /\bworkspace-config-invalid\b/);
  }
});

test('a runtime refusal on a prompt still shows when offline lint also has an error on that prompt', t => {
  const iface = { kind: 'full', status: 'draft', prose_sha256: '0'.repeat(64), entries: [{ operation: 'greet', input_schema: { type: 'object' }, output_schema: { type: 'string' } }] };
  const prompt = `# Greet\n\nReturn a greeting.\n\n<details>\n<summary>Runtime interface</summary>\n\n\`\`\`json\n${JSON.stringify(iface)}\n\`\`\`\n\n</details>\n\n## Dependencies\n\n- [Gone](gone.prompt.md)\n`;
  const { repo, home } = makeRepo(t, { 'prompts/greet.prompt.md': prompt, 'user_stories/greet.md': greetStory, 'tests/greet.json': greetTest() });
  const { status, doc } = lintJson(repo, home);
  assert.equal(status, 1);
  assert.equal(codes(doc, 'broken-dependency-link').length, 1);
  assert.equal(codes(doc, 'interface-stale').length, 1);
});

test('pdd lint keeps its offline result and adds a note when the runtime seam cannot load', t => {
  const { repo, home } = makeRepo(t, { 'prompts/greet.prompt.md': greetPrompt });
  const hook = "import { registerHooks } from 'node:module'; registerHooks({ resolve(s, c, n) { const r = n(s, c); if (r.url && r.url.endsWith('/runtime-seam.mjs')) throw new Error('SEAM_LOAD_FAILURE'); return r; } });";
  const res = spawnSync(process.execPath, ['--import', `data:text/javascript,${encodeURIComponent(hook)}`, PDD_BIN, 'lint', '--json'], { cwd: repo, env: { ...process.env, HOME: home, PDD_USE_JS: '1' }, encoding: 'utf8', timeout: 30_000 });
  assert.equal(res.status, 0, res.stderr);
  assert.equal(JSON.parse(res.stdout).notes.length, 1);
});

test('graph rules report one finding per real cause: direct native-only links and cycle groups', t => {
  const prompt = (title, deps = []) => `# ${title}\n\nDo ${title}.\n\n## Dependencies\n\n${deps.length ? deps.map(d => `- [${d}](${d}.prompt.md)`).join('\n') : 'None.'}\n`;
  const native = '---\nkind: native-only\nreason: Opens a SQLite file.\n---\n\n# Store\n\nStore rows.\n\n## Dependencies\n\nNone.\n';
  const { repo, home } = makeRepo(t, {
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
  const { doc: core } = lintJson(repo, home);
  const inverted = core.findings.filter(f => f.code === 'inverted-native-only-dependency');
  assert.deepEqual(inverted.map(f => f.path).sort(), ['prompts/api.prompt.md', 'prompts/repo.prompt.md']);
  const cycles = core.findings.filter(f => f.code === 'prompt-dependency-cycle');
  assert.deepEqual(cycles.map(f => f.path).sort(), ['prompts/a.prompt.md', 'prompts/d.prompt.md']);
});

test('lint validates the SVG drawing and ignores HTML comment syntax in prompt prose', t => {
  const svg = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 50"><text x="1" y="20">OK</text></svg>\n';
  const promptText = extra => `# Screen\n\n![Screen](screen.ui.svg)\n\nA comment starts with \`<!--\` and ends with \`-->\`; \`\`<!-- x\`\` is code too.\n${extra}\n## Dependencies\n\nNone.\n`;
  const { repo, home } = makeRepo(t, { 'prompts/screen.ui.svg': svg, 'prompts/screen.prompt.md': promptText('') });
  const svgXml = core => core.findings.filter(f => f.code === 'svg-invalid-xml');
  assert.equal(svgXml(lintJson(repo, home).doc).length, 0);

  writeFileSync(join(repo, 'prompts/screen.prompt.md'), promptText('\n<!-- never closed\n'));
  assert.equal(svgXml(lintJson(repo, home).doc).length, 0);

  writeFileSync(join(repo, 'prompts/screen.ui.svg'), '<svg><!-- unclosed</svg>');
  const { status, doc } = lintJson(repo, home);
  assert.equal(status, 1);
  assert.deepEqual(svgXml(doc).map(f => f.path), ['prompts/screen.ui.svg']);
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

test('pdd lint works without .git: it walks the files on disk and skips node_modules and dot-folders', t => {
  const { repo, home } = makeRepo(t, {
    'prompts/greet.prompt.md': greetPrompt,
    'user_stories/greet.md': greetStory,
    'tests/greet.json': greetTest(),
    'node_modules/pkg/prompts/broken.prompt.md': '# Broken\n\n## Dependencies\n\n- [Gone](gone.prompt.md)\n',
    '.venv/lib/prompts/broken.prompt.md': '# Broken\n\n## Dependencies\n\n- [Gone](gone.prompt.md)\n',
  }, { git: false });
  const { status, doc } = lintJson(repo, home);
  assert.equal(status, 0, JSON.stringify(doc.problems));
  assert.equal(doc.counts.prompts, 1);
  assert.equal(doc.counts.tests, 1);
  assert.equal(doc.notes.length, 1, JSON.stringify(doc.notes));
});

test('--json --metrics lists prompt size as information only (bytes and lines, no finding); plain --json has no metrics', t => {
  const big = `# Big\n\n${'Say café.\n'.repeat(600)}\n## Dependencies\n\nNone.\n`;
  const { repo, home } = makeRepo(t, { 'prompts/big.prompt.md': big, 'prompts/small.prompt.md': greetPrompt });
  assert.equal('metrics' in lintJson(repo, home).doc, false);
  const { status, doc } = lintJson(repo, home, '--metrics');
  assert.equal(status, 0);
  assert.deepEqual(doc.metrics.prompts, [
    { path: 'prompts/big.prompt.md', bytes: Buffer.byteLength(big), lines: big.trimEnd().split('\n').length },
    { path: 'prompts/small.prompt.md', bytes: Buffer.byteLength(greetPrompt), lines: greetPrompt.trimEnd().split('\n').length },
  ]);
  assert.equal(doc.findings.length, 0);
});
