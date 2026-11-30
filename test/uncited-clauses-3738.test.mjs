import './helpers/test-home.mjs';
import './helpers/test-net-guard.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { chmodSync, mkdirSync, unlinkSync, writeFileSync } from 'node:fs';
import { delimiter, dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { runPdd } from '../src/pdd-cli.mjs';
import { TOKEN, fakeRuntime, harbor, sink } from './helpers/runtime-fake.mjs';

const BIN_PDD = join(dirname(fileURLToPath(import.meta.url)), '..', 'bin', 'pdd.mjs');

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

function fakeGhBin(sandbox, { login = 'octo', userId = '4242', token = TOKEN, dirName = 'fake-gh-bin' } = {}) {
  const binDir = join(sandbox, dirName);
  mkdirSync(binDir, { recursive: true });
  const ghPath = join(binDir, 'gh');
  writeFileSync(ghPath, `#!/bin/sh\nif [ "$1" = "auth" ]; then printf '%s\\n' ${JSON.stringify(token)}; exit 0; fi\nprintf '%s %s\\n' ${JSON.stringify(login)} ${JSON.stringify(userId)}\n`);
  chmodSync(ghPath, 0o755);
  return `${binDir}${delimiter}${process.env.PATH ?? ''}`;
}

function runPddSubprocess(argv, { cwd, env }) {
  return new Promise((resolveDone, rejectDone) => {
    const child = spawn(process.execPath, [BIN_PDD, ...argv], { cwd, env, stdio: ['ignore', 'pipe', 'pipe'] });
    let out = '', err = '';
    child.stdout.on('data', chunk => { out += chunk.toString('utf8'); });
    child.stderr.on('data', chunk => { err += chunk.toString('utf8'); });
    child.on('error', rejectDone);
    child.on('close', code => resolveDone({ code, out, err }));
  });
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

  // Minor #4: zero-clause prompt inside a multi-prompt batch returns null instead of "All 0 prompt clauses...".
  const zeroClauseBatch = {
    clauses: table,
    rows: [{ test: 'tests/diagram.json', request_ids: ['id-1'], binding_plan: plan(['prompts/diagram-only.prompt.md']) }],
  };
  assert.equal(uncitedClauses(zeroClauseBatch, id => answers[id] ?? null), null);

  // Minor #5: omit "--fresh" hint when no not_counted row has reason "not sent in this batch".
  assert.deepEqual(
    uncitedClauseLines({ total: 2, cited: 1, uncited: [table[1]], not_counted: [{ test: 'tests/d.json', reason: 'no step citations' }] }),
    [
      '1 of 2 prompt clauses are not covered by any step (per the interpreter). Run with --details to list them.',
      'Not counted: tests/d.json (no step citations).',
    ],
  );
  assert.deepEqual(
    uncitedClauseLines({
      total: 2,
      cited: 2,
      uncited: [],
      not_counted: [
        { test: 'tests/e.json', reason: 'answer unavailable' },
        { test: 'tests/f.json', reason: 'incomplete step citations' },
      ],
    }),
    [
      'All 2 prompt clauses are covered by at least one step (per the interpreter).',
      'Not counted: tests/e.json (answer unavailable), tests/f.json (incomplete step citations).',
    ],
  );

  // Blocking #2 (unit): legacy fail-only answers (missing citations on passing step/check, or only failed steps cited) return null.
  const failOnlyMixed = {
    'id-fail-mixed': {
      requestId: 'id-fail-mixed',
      state: 'failed',
      result: {
        report: {
          samples: [{
            steps: [
              { step_id: 'pass-step', checks: [{ passed: true }] },
              { step_id: 'fail-step', clauses: ['a'], checks: [{ passed: false }] },
            ],
          }],
        },
      },
    },
    'id-fail-checks': {
      requestId: 'id-fail-checks',
      state: 'failed',
      result: {
        report: {
          samples: [{
            steps: [{ step_id: 's', checks: [{ passed: true }, { passed: false, clauses: ['a'] }] }],
          }],
        },
      },
    },
    'id-all-failed': {
      requestId: 'id-all-failed',
      state: 'failed',
      result: {
        report: {
          samples: [{
            steps: [{ step_id: 'fail-only', clauses: ['a'], checks: [{ passed: false }] }],
          }],
        },
      },
    },
    'id-pass-no-cite': {
      requestId: 'id-pass-no-cite',
      state: 'passed',
      result: { report: { samples: [{ steps: [{ step_id: 'ok', checks: [{ passed: true }] }] }] } },
    },
    'id-full-mixed': {
      requestId: 'id-full-mixed',
      state: 'failed',
      result: {
        report: {
          samples: [{
            steps: [
              { step_id: 'pass-step', clauses: ['a'], checks: [{ passed: true }] },
              { step_id: 'fail-step', clauses: ['b'], checks: [{ passed: false }] },
            ],
          }],
          steps: [{ step_id: 'pass-step' }, { step_id: 'fail-step' }],
        },
      },
    },
  };
  assert.equal(
    uncitedClauses({ clauses: table, rows: [{ test: 'tests/a.json', request_ids: ['id-fail-mixed'], binding_plan: plan(['prompts/a.prompt.md']) }] }, id => failOnlyMixed[id]),
    null,
  );
  assert.equal(
    uncitedClauses({ clauses: table, rows: [{ test: 'tests/a.json', request_ids: ['id-fail-checks'], binding_plan: plan(['prompts/a.prompt.md']) }] }, id => failOnlyMixed[id]),
    null,
  );
  assert.equal(
    uncitedClauses({ clauses: table, rows: [{ test: 'tests/a.json', request_ids: ['id-all-failed'], binding_plan: plan(['prompts/a.prompt.md']) }] }, id => failOnlyMixed[id]),
    null,
  );
  assert.equal(
    uncitedClauses(
      {
        clauses: table,
        rows: [
          { test: 'tests/p.json', request_ids: ['id-pass-no-cite'], binding_plan: plan(['prompts/a.prompt.md']) },
          { test: 'tests/f.json', request_ids: ['id-all-failed'], binding_plan: plan(['prompts/a.prompt.md']) },
        ],
      },
      id => failOnlyMixed[id],
    ),
    null,
  );
  // Contrast: when both passing and failing steps carry citations (even if report.steps has uncited summary entries), report uncited clauses.
  assert.deepEqual(
    uncitedClauses({ clauses: table, rows: [{ test: 'tests/a.json', request_ids: ['id-full-mixed'], binding_plan: plan(['prompts/a.prompt.md']) }] }, id => failOnlyMixed[id]),
    { total: 2, cited: 2, uncited: [], not_counted: [] },
  );
});

test('3738 Blocking #1: --read does not leak uncited clauses on cross-repo, wrong-user, or usage errors (live bin/pdd.mjs)', async t => {
  const { setup, at } = await shoutRepo(t);
  const fake = await citingServer(t, { word: [at(3).id], digits: [at(3).id, at(8).id] });
  const aliceEnv = {
    ...process.env,
    HOME: setup.home,
    PDD_STATE_DIR: setup.state,
    PDD_RUNTIME_URL: fake.origin,
    PATH: fakeGhBin(setup.sandbox, { login: 'alice', userId: '1001', token: 'gho_alice_token_1111111111111111', dirName: 'gh-alice' }),
  };

  const created = await runPddSubprocess(['test', 'shout', '--json'], { cwd: setup.repo, env: aliceEnv });
  assert.equal(created.code, 0, created.err);
  const payload = JSON.parse(created.out);
  const batchId = payload.batch;
  assert.ok(batchId);
  assert.equal(payload.uncited_clauses.length, 3);

  // 1a. Cross-repo: Repo B sharing PDD_STATE_DIR gets exit 2 and zero stdout leak.
  const repoB = harbor(t, repo => {
    writeFileSync(join(repo, 'prompts/other.prompt.md'), '# other\n\nAnother repo.\n');
  });
  const crossRepo = await runPddSubprocess(['test', '--read', batchId, '--details'], {
    cwd: repoB.repo,
    env: { ...aliceEnv, HOME: repoB.home, PDD_STATE_DIR: setup.state },
  });
  assert.equal(crossRepo.code, 2, crossRepo.err);
  assert.match(crossRepo.err, /different repository/i);
  assert.equal(crossRepo.out, '', `cross-repo --read leaked stdout:\n${crossRepo.out}`);

  const crossRepoRetry = await runPddSubprocess(['test', '--retry', batchId, '--details'], {
    cwd: repoB.repo,
    env: { ...aliceEnv, HOME: repoB.home, PDD_STATE_DIR: setup.state },
  });
  assert.equal(crossRepoRetry.code, 2, crossRepoRetry.err);
  assert.equal(crossRepoRetry.out, '', `cross-repo --retry leaked stdout:\n${crossRepoRetry.out}`);

  // 1b. Wrong user: Bob in Repo A gets exit 5 and zero stdout leak (explicit batch, bare --read, and --retry).
  const bobEnv = {
    ...aliceEnv,
    PATH: fakeGhBin(setup.sandbox, { login: 'bob', userId: '2002', token: 'gho_bob_token_222222222222222222', dirName: 'gh-bob' }),
  };
  const wrongUser = await runPddSubprocess(['test', '--read', batchId, '--details'], { cwd: setup.repo, env: bobEnv });
  assert.equal(wrongUser.code, 5, wrongUser.err);
  assert.match(wrongUser.err, /belong to alice/i);
  assert.equal(wrongUser.out, '', `wrong-user --read leaked stdout:\n${wrongUser.out}`);

  const wrongUserBare = await runPddSubprocess(['test', '--read', '--details'], { cwd: setup.repo, env: bobEnv });
  assert.equal(wrongUserBare.code, 5, wrongUserBare.err);
  assert.match(wrongUserBare.err, /belong to alice/i);
  assert.equal(wrongUserBare.out, '', `wrong-user bare --read leaked stdout:\n${wrongUserBare.out}`);

  const wrongUserRetry = await runPddSubprocess(['test', '--retry', batchId, '--details'], { cwd: setup.repo, env: bobEnv });
  assert.equal(wrongUserRetry.code, 5, wrongUserRetry.err);
  assert.match(wrongUserRetry.err, /belong to alice/i);
  assert.equal(wrongUserRetry.out, '', `wrong-user --retry leaked stdout:\n${wrongUserRetry.out}`);

  // 1c. Invalid option mix: exits 2 with zero stdout leak.
  const badMix = await runPddSubprocess(['test', '--read', batchId, '--lf'], { cwd: setup.repo, env: aliceEnv });
  assert.equal(badMix.code, 2, badMix.err);
  assert.match(badMix.err, /does not work together/i);
  assert.equal(badMix.out, '', `invalid option mix leaked stdout:\n${badMix.out}`);
});

test('3738 Blocking #2: legacy #3665 fail-only server omits uncited_clauses in JSON, text, and --read (live bin/pdd.mjs)', async t => {
  const { setup, at } = await shoutRepo(t);
  const failOnlyFake = await fakeRuntime(t, (entry, f) => {
    if (entry.method === 'POST' && entry.command === 'lint') {
      return { status: 200, json: f.lint(entry.request.requestId, [{ path: SHOUT, state: 'draft', admission_state: 'draft', interface: { calls: [] } }]) };
    }
    if (entry.method === 'POST' && entry.command === 'check') {
      const passCheck = { step_id: 'word', criterion_id: 'AC1', passed: true, target: 'result', path: '/stdout', op: 'equals', expected: 'ABC\n', actual: 'ABC\n' };
      const failCheck = { step_id: 'digits', criterion_id: 'AC2', passed: false, target: 'result', path: '/stdout', op: 'equals', expected: 'A\n', actual: 'A1\n' };
      const answer = f.check(entry.request.requestId, 'failed', [passCheck, failCheck]);
      answer.result.report.samples = [{
        sample: 1,
        steps: [
          { step_id: 'word', checks: [passCheck] },
          { step_id: 'digits', clauses: [at(8).id], checks: [failCheck] },
        ],
      }];
      return { status: 200, json: answer };
    }
    return f.normal(entry);
  });
  failOnlyFake.capacity = () => ({ status: 200, json: { features: ['lazy-interfaces', 'clause-citations-v1'] } });
  const env = envFor(setup, failOnlyFake);

  const jsonRes = await runPddSubprocess(['test', 'shout', '--fresh', '--json'], { cwd: setup.repo, env });
  assert.equal(jsonRes.code, 1, jsonRes.err);
  const payload = JSON.parse(jsonRes.out);
  assert.equal(payload.rows[0].failed_checks[0].clauses[0].id, at(8).id);
  assert.equal('uncited_clauses' in payload, false, `fail-only server must not emit uncited_clauses: ${jsonRes.out}`);
  assert.equal('clause_citations' in payload, false, `fail-only server must not emit clause_citations: ${jsonRes.out}`);

  const textRes = await runPddSubprocess(['test', 'shout', '--fresh', '--details'], { cwd: setup.repo, env });
  assert.equal(textRes.code, 1, textRes.err);
  assert.match(textRes.out, /Prompt \(cited by the interpreter\): prompts\/shout\.prompt\.md:8/);
  assert.doesNotMatch(textRes.out, /prompt clauses are|Not counted:/);

  const readRes = await runPddSubprocess(['test', '--read', payload.batch, '--details'], { cwd: setup.repo, env });
  assert.equal(readRes.code, 1, readRes.err);
  assert.doesNotMatch(readRes.out, /prompt clauses are|Not counted:/);
});

test('3738 Blocking #3: bare --read and --retry BATCH report uncited clauses in text mode (live bin/pdd.mjs)', async t => {
  const { setup, at } = await shoutRepo(t);
  let checkAttempts = 0;
  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.method === 'POST' && entry.command === 'lint') {
      return { status: 200, json: f.lint(entry.request.requestId, [{ path: SHOUT, state: 'draft', admission_state: 'draft', interface: { calls: [] } }]) };
    }
    if (entry.method === 'POST' && entry.command === 'check') {
      checkAttempts += 1;
      const checks = [
        { step_id: 'word', criterion_id: 'AC1', passed: true, target: 'result', path: '/stdout', op: 'equals', expected: 'ABC\n', actual: 'ABC\n' },
        { step_id: 'digits', criterion_id: 'AC2', passed: true, target: 'result', path: '/stdout', op: 'equals', expected: 'A\n', actual: 'A\n' },
      ];
      const answer = f.check(entry.request.requestId, 'passed', checks);
      answer.result.report.samples = [{
        sample: 1,
        steps: [
          { step_id: 'word', clauses: [at(3).id], checks: [checks[0]] },
          { step_id: 'digits', clauses: [at(3).id, at(8).id], checks: [checks[1]] },
        ],
      }];
      return { status: 200, json: answer };
    }
    return f.normal(entry);
  });
  fake.capacity = () => ({ status: 200, json: { features: ['lazy-interfaces', 'clause-citations-v1'] } });
  const env = envFor(setup, fake);

  // Create last_batch with --json.
  const initial = await runPddSubprocess(['test', 'shout', '--json'], { cwd: setup.repo, env });
  assert.equal(initial.code, 0, initial.err);
  const payload = JSON.parse(initial.out);
  assert.equal(checkAttempts, 1);

  // Bare `pdd test --read` (summary line) and `pdd test --read --details` (full clause list).
  const bareSummary = await runPddSubprocess(['test', '--read'], { cwd: setup.repo, env });
  assert.equal(bareSummary.code, 0, bareSummary.err);
  assert.match(bareSummary.out, /^3 of 5 prompt clauses are not covered by any step \(per the interpreter\)\. Run with --details to list them\.$/m);

  const bareDetails = await runPddSubprocess(['test', '--read', '--details'], { cwd: setup.repo, env });
  assert.equal(bareDetails.code, 0, bareDetails.err);
  assert.match(bareDetails.out, /^3 of 5 prompt clauses are not covered by any step \(per the interpreter\):$/m);
  assert.ok(bareDetails.out.includes(`  ${SHOUT}:7  Leading and trailing spaces are removed.\n`), bareDetails.out);

  // `pdd test --retry BATCH --details` in text mode reports the same uncited clauses.
  const retryDetails = await runPddSubprocess(['test', '--retry', payload.batch, '--details'], { cwd: setup.repo, env });
  assert.equal(retryDetails.code, 0, retryDetails.err);
  assert.match(retryDetails.out, /^3 of 5 prompt clauses are not covered by any step \(per the interpreter\):$/m);
  assert.ok(retryDetails.out.includes(`  ${SHOUT}:7  Leading and trailing spaces are removed.\n`), retryDetails.out);

  // Single-UUID `--read <UUID>` must not fall back to `last_batch` and emit unrelated batch uncited clauses.
  const uuidRead = await runPddSubprocess(['test', '--read', '11111111-1111-4111-8111-111111111111', '--details'], { cwd: setup.repo, env });
  assert.doesNotMatch(uuidRead.out, /prompt clauses are/);

  // PreflightError (exit 4) during `--retry BATCH` emits coverage-only / rows:[] error output and must NOT leak stale batch uncited clauses.
  unlinkSync(join(setup.repo, SHOUT));
  const retryErrJson = await runPddSubprocess(['test', '--retry', payload.batch, '--json'], { cwd: setup.repo, env });
  assert.equal(retryErrJson.code, 4, retryErrJson.err);
  const errPayload = JSON.parse(retryErrJson.out);
  assert.deepEqual(errPayload.rows, []);
  assert.equal('uncited_clauses' in errPayload, false, `exit 4 error JSON leaked uncited_clauses: ${retryErrJson.out}`);
  assert.equal('clause_citations' in errPayload, false, `exit 4 error JSON leaked clause_citations: ${retryErrJson.out}`);

  const retryErrText = await runPddSubprocess(['test', '--retry', payload.batch, '--details'], { cwd: setup.repo, env });
  assert.equal(retryErrText.code, 4, retryErrText.err);
  assert.doesNotMatch(retryErrText.out, /prompt clauses are/, `exit 4 error text leaked uncited clauses: ${retryErrText.out}`);
});
