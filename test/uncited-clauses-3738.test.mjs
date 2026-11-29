import './helpers/test-home.mjs';
import './helpers/test-net-guard.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { chmodSync, mkdirSync, writeFileSync } from 'node:fs';
import { delimiter, join } from 'node:path';
import { runPdd } from '../src/pdd-cli.mjs';
import { TOKEN, fakeRuntime, harbor, sink } from './helpers/runtime-fake.mjs';

const SHOUT_PROMPT = [
  '# shout',
  '',
  'A command-line program. It takes one argument and prints it in upper case, followed by a newline, and exits 0.',
  '',
  'Input rules:',
  '',
  '- Leading and trailing spaces are removed.',
  '- Characters that are not letters are removed before printing.',
  '- An empty result prints an empty line.',
  '',
].join('\n');
const SHOUT_STORY = ['# Shout', '', '## Acceptance criteria', '', '1. Upper-cases a word.', '2. Drops digits.', ''].join('\n');
const SHOUT_TEST = `${JSON.stringify({
  schema_version: 'prompt-runtime.program-scenario.v1',
  story_path: 'user_stories/shout.md',
  criteria: [{ id: 'AC1', text: 'Upper-cases a word.' }, { id: 'AC2', text: 'Drops digits.' }],
  initial_world: {},
  steps: [
    { step_id: 'word', entry_path: 'prompts/shout.prompt.md', operation: 'cli', input: { argv: ['abc'] },
      checks: [{ criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'ABC\n' }] },
    { step_id: 'digits', entry_path: 'prompts/shout.prompt.md', operation: 'cli', input: { argv: ['a1'] },
      checks: [{ criterion_id: 'AC2', target: 'result', path: '/stdout', op: 'equals', value: 'A\n' }] },
  ],
}, null, 2)}\n`;

function fakeGhBin(sandbox) {
  const binDir = join(sandbox, 'fake-gh-bin');
  mkdirSync(binDir, { recursive: true });
  const ghPath = join(binDir, 'gh');
  writeFileSync(ghPath, `#!/bin/sh\nif [ "$1" = "auth" ]; then printf '%s\\n' ${JSON.stringify(TOKEN)}; exit 0; fi\nprintf 'octo 4242\\n'\n`);
  chmodSync(ghPath, 0o755);
  return `${binDir}${delimiter}${process.env.PATH ?? ''}`;
}

async function shoutRepo(t) {
  const setup = harbor(t, repo => {
    writeFileSync(join(repo, 'prompts/shout.prompt.md'), SHOUT_PROMPT);
    writeFileSync(join(repo, 'user_stories/shout.md'), SHOUT_STORY);
    writeFileSync(join(repo, 'tests/shout.json'), SHOUT_TEST);
  });
  const out = sink(), err = sink();
  const code = await runPdd(['test', '--files', 'shout', '--json'], { cwd: setup.repo, env: { ...process.env, HOME: setup.home, PDD_STATE_DIR: setup.state }, stdout: out, stderr: err });
  assert.equal(code, 0, err.text);
  const clauses = JSON.parse(out.text).clauses.filter(c => c.path === 'prompts/shout.prompt.md');
  const at = line => clauses.find(c => c.line === line);
  return { setup, clauses, at };
}

// A passing server that cites `cite[step_id]` for each step (undefined: no `clauses` field at all).
async function citingServer(t, cite, features = ['lazy-interfaces', 'clause-citations-v1']) {
  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.method === 'POST' && entry.command === 'lint') {
      return { status: 200, json: f.lint(entry.request.requestId, [{ path: 'prompts/shout.prompt.md', state: 'draft', admission_state: 'draft', interface: { calls: [] } }]) };
    }
    if (entry.method === 'POST' && entry.command === 'check') {
      const checks = [
        { step_id: 'word', criterion_id: 'AC1', passed: true, target: 'result', path: '/stdout', op: 'equals', expected: 'ABC\n', actual: 'ABC\n' },
        { step_id: 'digits', criterion_id: 'AC2', passed: true, target: 'result', path: '/stdout', op: 'equals', expected: 'A\n', actual: 'A\n' },
      ];
      const answer = f.check(entry.request.requestId, 'passed', checks);
      answer.result.report.samples = [{ sample: 1, steps: checks.map(check => ({
        step_id: check.step_id, ...(cite[check.step_id] ? { clauses: cite[check.step_id] } : {}), checks: [check] })) }];
      return { status: 200, json: answer };
    }
    return f.normal(entry);
  });
  fake.capacity = () => ({ status: 200, json: { features } });
  return fake;
}

const envFor = (setup, fake) => ({ ...process.env, HOME: setup.home, PDD_STATE_DIR: setup.state, PDD_RUNTIME_URL: fake.origin, PATH: fakeGhBin(setup.sandbox) });

const SHOUT = 'prompts/shout.prompt.md';
const run = async (setup, env, argv) => {
  const out = sink(), err = sink();
  const code = await runPdd(argv, { cwd: setup.repo, env, stdout: out, stderr: err });
  return { code, out: out.text, err: err.text };
};

test('3738 pdd test lists prompt clauses that no step cited, in JSON, text, --details and --read', async t => {
  const { setup, clauses, at } = await shoutRepo(t);
  assert.deepEqual(clauses.map(c => c.line), [3, 5, 7, 8, 9]);
  // Step word cites line 3; step digits cites lines 3 and 8 and one unknown id. Lines 5, 7 and 9 are cited by no step.
  const fake = await citingServer(t, { word: [at(3).id], digits: [at(3).id, at(8).id, 'cl-sha256-0000000000000000'] });
  const env = envFor(setup, fake);
  const uncited = [at(5), at(7), at(9)].map(({ id, path, line, text }) => ({ id, path, line, text }));

  const json = await run(setup, env, ['test', 'shout', '--json']);
  assert.equal(json.code, 0, json.err);
  const payload = JSON.parse(json.out);
  assert.equal(payload.rows[0].state, 'passed');
  assert.deepEqual(payload.uncited_clauses, uncited);
  assert.deepEqual(payload.clause_citations, { total: 5, cited: 2, not_counted: [] });

  const text = await run(setup, env, ['test', 'shout', '--fresh']);
  assert.equal(text.code, 0, text.err);
  assert.match(text.out, /^3 of 5 prompt clauses are not covered by any step \(per the interpreter\)\. Run with --details to list them\.$/m);
  assert.doesNotMatch(text.out, /shout\.prompt\.md:7/);

  const details = await run(setup, env, ['test', 'shout', '--fresh', '--details']);
  assert.equal(details.code, 0, details.err);
  assert.match(details.out, /^3 of 5 prompt clauses are not covered by any step \(per the interpreter\):$/m);
  for (const clause of uncited) assert.ok(details.out.includes(`  ${SHOUT}:${clause.line}  ${clause.text}\n`), details.out);
  assert.doesNotMatch(details.out, /shout\.prompt\.md:8 /);

  const read = await run(setup, env, ['test', '--read', payload.batch, '--details']);
  assert.equal(read.code, 0, read.err);
  assert.ok(read.out.includes(`  ${SHOUT}:7  Leading and trailing spaces are removed.\n`), read.out);
});

test('3738 output is unchanged when no step carries citations (older servers)', async t => {
  const { setup } = await shoutRepo(t);
  for (const features of [['lazy-interfaces'], ['lazy-interfaces', 'clause-citations-v1']]) {
    const fake = await citingServer(t, {}, features);
    const env = envFor(setup, fake);
    const json = await run(setup, env, ['test', 'shout', '--fresh', '--json']);
    assert.equal(json.code, 0, json.err);
    const payload = JSON.parse(json.out);
    assert.equal('uncited_clauses' in payload, false);
    assert.equal('clause_citations' in payload, false);
    const text = await run(setup, env, ['test', 'shout', '--fresh', '--details']);
    assert.equal(text.code, 0, text.err);
    assert.doesNotMatch(text.out, /prompt clauses are|Not counted:/);
  }
});

test('3738 uncitedClauses counts only sent rows with citations, within their closures', async () => {
  const { uncitedClauses, uncitedClauseLines } = await import('../src/core/uncited-clauses.mjs');
  const clause = (id, path, line) => ({ id, path, line, text: `rule ${id}` });
  const table = [clause('a', 'prompts/a.prompt.md', 1), clause('b', 'prompts/a.prompt.md', 2), clause('c', 'prompts/c.prompt.md', 1)];
  const plan = paths => ({ steps: [{ step_id: 's', closure: paths }] });
  const answers = {
    'id-1': { requestId: 'id-1', result: { report: { samples: [{ steps: [{ step_id: 's', checks: [{ passed: true, clauses: ['a', 'zzz'] }] }] }] } } },
    'id-2': { requestId: 'id-2', result: { report: { steps: [{ step_id: 's' }] } } },
  };
  const batch = { clauses: table, rows: [
    { test: 'tests/a.json', request_ids: ['id-1'], binding_plan: plan(['prompts/a.prompt.md']) },
    { test: 'tests/c.json', request_ids: [], binding_plan: plan(['prompts/c.prompt.md']) },
    { test: 'tests/d.json', request_ids: ['id-2'], binding_plan: plan(['prompts/c.prompt.md']) },
  ] };
  const result = uncitedClauses(batch, id => answers[id] ?? null);
  // Check-level citations count when the step has none; the unknown id is ignored; prompts/c is outside every counted closure.
  assert.deepEqual(result, { total: 2, cited: 1, uncited: [table[1]], not_counted: [
    { test: 'tests/c.json', reason: 'not sent in this batch' }, { test: 'tests/d.json', reason: 'no step citations' }] });
  assert.deepEqual(uncitedClauseLines(result, { details: true }), [
    '1 of 2 prompt clauses are not covered by any step (per the interpreter):',
    '  prompts/a.prompt.md:2  rule b',
    'Not counted: tests/c.json (not sent in this batch), tests/d.json (no step citations). Run with --fresh to count them.',
  ]);
  assert.deepEqual(uncitedClauseLines({ total: 2, cited: 2, uncited: [], not_counted: [{ test: 'tests/c.json', reason: 'not sent in this batch' }] }), [
    'All 2 prompt clauses are covered by at least one step (per the interpreter).',
    'Not counted: tests/c.json (not sent in this batch). Run with --fresh to count it.',
  ]);
  assert.equal(uncitedClauses({ clauses: [], rows: batch.rows }, id => answers[id]), null);
  assert.equal(uncitedClauses({ clauses: table, rows: [batch.rows[2]] }, id => answers[id]), null);
});
