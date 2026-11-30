import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  detectTestRunner,
  extractTestCases,
  parseTestSummaryOutput,
} from '../src/core/polyglot-runners.mjs';
import { calculateCheckCapacity, runTestSuite } from '../src/test-suite-queue.mjs';
import { checkMachine, withCheckLifetime } from './helpers/check-machine.mjs';

const quote = s => `'${s.replaceAll("'", "'\\''")}'`;

test('3561 detectTestRunner auto-detects node:test, vitest, pytest, cargo, and go from files, package.json, and disk', t => {
  assert.equal(detectTestRunner(null, { scripts: { test: 'vitest run' } })?.kind, 'vitest');
  assert.equal(detectTestRunner(null, { devDependencies: { vitest: '^2.0.0' } })?.kind, 'vitest');
  assert.equal(detectTestRunner(null, ['vitest.config.ts', 'src/a.ts'])?.kind, 'vitest');
  assert.equal(detectTestRunner(null, { scripts: { test: 'node --test' } })?.kind, 'node:test');
  assert.equal(detectTestRunner(null, ['Cargo.toml', 'src/lib.rs'])?.kind, 'cargo');
  assert.equal(detectTestRunner(null, ['go.mod', 'pkg/calc_test.go'])?.kind, 'go');
  assert.equal(detectTestRunner(null, ['pytest.ini', 'tests/test_app.py'])?.kind, 'pytest');
  assert.equal(detectTestRunner(null, { files: ['pyproject.toml'], pyprojectText: '[tool.pytest.ini_options]\naddopts = "-q"\n' })?.kind, 'pytest');
  assert.equal(detectTestRunner(null, ['README.md']), null);

  const root = mkdtempSync(join(tmpdir(), 'pdd-detect-runner-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const rustDir = join(root, 'rust'), goDir = join(root, 'go'), pyDir = join(root, 'py');
  mkdirSync(rustDir); mkdirSync(goDir); mkdirSync(pyDir);
  writeFileSync(join(rustDir, 'Cargo.toml'), '[package]\nname = "demo"\n');
  writeFileSync(join(goDir, 'go.mod'), 'module example.com/demo\n');
  writeFileSync(join(pyDir, 'pyproject.toml'), '[tool.pytest.ini_options]\n');
  assert.equal(detectTestRunner(rustDir)?.kind, 'cargo');
  assert.equal(detectTestRunner(goDir)?.kind, 'go');
  assert.equal(detectTestRunner(pyDir)?.kind, 'pytest');
});

test('3561 parseTestSummaryOutput & extractTestCases support all 5 runners, pytest >=60s (#9), cargo ignored reasons (#18), and fail closed on incomplete/truncated streams (#4)', () => {
  // 1. node:test TAP v13 (nested subtests + SKIP + duration_ms + after-hook suite failure #1)
  const tap = [
    'TAP version 13',
    '# Subtest: math',
    '    # Subtest: adds',
    '    ok 1 - adds',
    '      ---',
    '      duration_ms: 1.25',
    '      ...',
    '    # Subtest: skipped case',
    '    ok 2 - skipped case # SKIP pending',
    '      ---',
    '      duration_ms: 0.1',
    '      ...',
    '    # Subtest: fails',
    '    not ok 3 - fails',
    '      ---',
    '      duration_ms: 2.5',
    '      ...',
    '    1..3',
    'not ok 1 - math',
    '  ---',
    '  duration_ms: 4.0',
    "  type: 'suite'",
    '  ...',
    '1..1',
    '# tests 3', '# suites 1', '# pass 1', '# fail 1', '# cancelled 0', '# skipped 1', '# todo 0',
    '',
  ].join('\n');
  assert.deepEqual(parseTestSummaryOutput(tap), { total: 3, passed: 1, failed: 1, skipped: 1, format: 'tap' });
  assert.deepEqual(extractTestCases(tap, 'tap'), [
    { id: 'math > adds', status: 'pass', durationMs: 1.25 },
    { id: 'math > skipped case', status: 'skip', durationMs: 0.1 },
    { id: 'math > fails', status: 'fail', durationMs: 2.5 },
  ]);
  assert.equal(parseTestSummaryOutput('TAP version 13\n# tests 2\n# pass 2\n'), null);
  assert.equal(parseTestSummaryOutput('TAP version 13\n1..2\nok 1 - a\nBail out! crashed\n'), null);

  // 2. Vitest (ANSI CLI output)
  const vitestOut = [
    '\x1b[32m Test Files \x1b[0m 2 passed (2)',
    '\x1b[32m      Tests \x1b[0m 10 passed | 1 failed | 2 skipped (13)',
    '   Duration  412ms',
  ].join('\n');
  assert.deepEqual(parseTestSummaryOutput(vitestOut), { total: 13, passed: 10, failed: 1, skipped: 2, format: 'vitest' });

  // 3. Pytest (CLI summary, verbose cases, AND >=60s duration format #9)
  const pytestOut = [
    'tests/test_math.py::test_add PASSED',
    'tests/test_math.py::test_div FAILED',
    'tests/test_math.py::test_slow SKIPPED',
    'tests/test_math.py::test_setup ERROR',
    '=== 1 passed, 1 failed, 1 skipped, 1 error in 0.42s ===',
  ].join('\n');
  assert.deepEqual(parseTestSummaryOutput(pytestOut), { total: 4, passed: 1, failed: 2, skipped: 1, format: 'pytest' });
  assert.deepEqual(extractTestCases(pytestOut, 'pytest'), [
    { id: 'tests/test_math.py::test_add', status: 'pass', durationMs: null },
    { id: 'tests/test_math.py::test_div', status: 'fail', durationMs: null },
    { id: 'tests/test_math.py::test_slow', status: 'skip', durationMs: null },
    { id: 'tests/test_math.py::test_setup', status: 'error', durationMs: null },
  ]);
  assert.deepEqual(parseTestSummaryOutput('=== 12 passed, 1 failed in 75.32s (0:01:15) ==='), { total: 13, passed: 12, failed: 1, skipped: 0, format: 'pytest' });
  assert.deepEqual(parseTestSummaryOutput('12 passed in 75.32s (0:01:15)', 'pytest'), { total: 12, passed: 12, failed: 0, skipped: 0, format: 'pytest' });
  assert.deepEqual(parseTestSummaryOutput('=== no tests ran in 0.01s ==='), { total: 0, passed: 0, failed: 0, skipped: 0, format: 'pytest' });

  // 4. Cargo test (multiple binaries + ignored with reason #18; bare summary without header rejected in auto mode #15)
  const cargoOut = [
    'running 2 tests',
    'test alpha::ok_case ... ok',
    'test alpha::skip_case ... ignored, slow network test',
    'test result: ok. 1 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 0.01s',
    'running 2 tests',
    'test beta::pass_case ... ok',
    'test beta::bad_case ... FAILED',
    'test result: FAILED. 1 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.02s',
  ].join('\n');
  assert.deepEqual(parseTestSummaryOutput(cargoOut), { total: 4, passed: 2, failed: 1, skipped: 1, format: 'cargo' });
  const cargoCases = extractTestCases(cargoOut, 'cargo');
  assert.equal(cargoCases.length, 4);
  assert.deepEqual(cargoCases[1], { id: 'alpha::skip_case', status: 'skip', durationMs: null });
  assert.equal(parseTestSummaryOutput('running 3 tests\ntest a ... ok\n'), null, 'killed cargo run fails closed');
  assert.equal(parseTestSummaryOutput('test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n'), null, 'auto-detect requires running header');

  // 5. go test -json (#4: stream cut off between tests without terminal package event fails closed!)
  const goJson = [
    JSON.stringify({ Action: 'run', Package: 'example/calc', Test: 'TestAdd' }),
    JSON.stringify({ Action: 'pass', Package: 'example/calc', Test: 'TestAdd', Elapsed: 0.012 }),
    JSON.stringify({ Action: 'run', Package: 'example/calc', Test: 'TestSub' }),
    JSON.stringify({ Action: 'fail', Package: 'example/calc', Test: 'TestSub', Elapsed: 0.05 }),
    JSON.stringify({ Action: 'run', Package: 'example/calc', Test: 'TestSkip' }),
    JSON.stringify({ Action: 'skip', Package: 'example/calc', Test: 'TestSkip', Elapsed: 0 }),
    JSON.stringify({ Action: 'fail', Package: 'example/calc', Elapsed: 0.08 }),
  ].join('\n');
  assert.deepEqual(parseTestSummaryOutput(goJson), { total: 3, passed: 1, failed: 1, skipped: 1, format: 'go-json' });
  assert.deepEqual(extractTestCases(goJson, 'go-json'), [
    { id: 'example/calc::TestAdd', status: 'pass', durationMs: 12 },
    { id: 'example/calc::TestSub', status: 'fail', durationMs: 50 },
    { id: 'example/calc::TestSkip', status: 'skip', durationMs: 0 },
  ]);
  const truncatedBetweenTests = [
    JSON.stringify({ Action: 'run', Package: 'example/calc', Test: 'TestAdd' }),
    JSON.stringify({ Action: 'pass', Package: 'example/calc', Test: 'TestAdd', Elapsed: 0.01 }),
  ].join('\n') + '\n';
  assert.equal(parseTestSummaryOutput(truncatedBetweenTests), null, 'go-json missing package terminal event must fail closed (#4)');
  const buildFailGo = JSON.stringify({ Action: 'build-fail', Package: 'example/broken' }) + '\n';
  assert.deepEqual(extractTestCases(buildFailGo, 'go-json'), [{ id: 'example/broken::<build>', status: 'error', durationMs: null }]);
});

test('test-suite-queue passes safe toolchain env without PYTEST_ADDOPTS (#14) and test-suite-recorder normalizes polyglot counts (#15) & fails closed on truncation (#16)', async t => {
  const root = mkdtempSync(join(tmpdir(), 'pdd-polyglot-queue-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const queue = join(root, 'queue'), home = join(root, 'home'), state = join(root, 'state');
  mkdirSync(queue); mkdirSync(home); mkdirSync(state);
  const machine = checkMachine({ taskset: null });
  writeFileSync(join(queue, 'capacity.json'), JSON.stringify(withCheckLifetime(calculateCheckCapacity({ checks: 1 }, machine.ports))));

  const env = {
    PATH: process.env.PATH, HOME: home, PDD_STATE_DIR: state, PDD_SUITE_QUEUE: queue,
    GOPATH: '/opt/go', GOMODCACHE: '/opt/gomodcache', CARGO_HOME: '/opt/cargo', RUSTUP_HOME: '/opt/rustup',
    VIRTUAL_ENV: '/opt/venv', UV_CACHE_DIR: '/opt/uv-cache',
    PYTEST_ADDOPTS: '-k only_one', GH_TOKEN: 'ghs_must_be_scrubbed', OPENAI_API_KEY: 'sk-must-be-scrubbed',
  };

  let capturedEnv = null;
  const envRes = await runTestSuite({ cwd: root, command: 'true', env }, {
    ...machine.ports, say: () => {},
    execute: async (_cmd, opts) => { capturedEnv = opts.env; opts.onChild(process.pid); return { exitCode: 0 }; },
  });
  assert.equal(envRes.exitCode, 0);
  for (const [k, v] of [['GOPATH', '/opt/go'], ['GOMODCACHE', '/opt/gomodcache'], ['CARGO_HOME', '/opt/cargo'], ['RUSTUP_HOME', '/opt/rustup'], ['VIRTUAL_ENV', '/opt/venv'], ['UV_CACHE_DIR', '/opt/uv-cache']]) {
    assert.equal(capturedEnv[k], v);
  }
  assert.equal(capturedEnv.PYTEST_ADDOPTS, undefined, 'PYTEST_ADDOPTS must NOT pass through (#14)');
  assert.equal(capturedEnv.GH_TOKEN, undefined);
  assert.equal(capturedEnv.OPENAI_API_KEY, undefined);

  const samples = [
    ['pytest', '=== 4 passed, 1 failed, 2 skipped in 75.32s (0:01:15) ===\n', { tests: 7, suites: 0, pass: 4, fail: 1, cancelled: 0, skipped: 2, todo: 0, format: 'pytest' }],
    ['vitest', ' Test Files  1 passed (1)\n      Tests  5 passed | 1 skipped (6)\n   Duration  120ms\n', { tests: 6, suites: 0, pass: 5, fail: 0, cancelled: 0, skipped: 1, todo: 0, format: 'vitest' }],
    ['cargo', 'running 3 tests\ntest a ... ok\ntest b ... ok\ntest c ... ignored, slow\ntest result: ok. 2 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 0.01s\n', { tests: 3, suites: 0, pass: 2, fail: 0, cancelled: 0, skipped: 1, todo: 0, format: 'cargo' }],
    ['go', [
      JSON.stringify({ Action: 'run', Package: 'm/p', Test: 'TestOne' }),
      JSON.stringify({ Action: 'pass', Package: 'm/p', Test: 'TestOne', Elapsed: 0.01 }),
      JSON.stringify({ Action: 'run', Package: 'm/p', Test: 'TestTwo' }),
      JSON.stringify({ Action: 'fail', Package: 'm/p', Test: 'TestTwo', Elapsed: 0.02 }),
      JSON.stringify({ Action: 'fail', Package: 'm/p', Elapsed: 0.03 }),
    ].join('\n') + '\n', { tests: 2, suites: 0, pass: 1, fail: 1, cancelled: 0, skipped: 0, todo: 0, format: 'go-json' }],
  ];

  let ticketNum = 1;
  for (const [label, payload, expected] of samples) {
    ticketNum += 1;
    const script = join(root, `emit-${label}.cjs`);
    writeFileSync(script, `process.stdout.write(${JSON.stringify(payload)});`);
    const res = await runTestSuite(
      { cwd: root, command: `${quote(process.execPath)} ${quote(script)}`, env },
      { ...machine.ports, say: () => {}, stdout: { write() {} }, stderr: { write() {} } },
    );
    assert.equal(res.exitCode, 0, label);
    const receipt = JSON.parse(readFileSync(join(queue, `ticket-${ticketNum}.json`), 'utf8'));
    assert.equal(receipt.outcome, 'completed', label);
    assert.deepEqual(receipt.counts, expected, `${label} normalized counts (#15)`);
  }

  // #16: Overflowing >256 KiB of Go JSON lifecycle events returns counts: null (never wrong partial counts!)
  ticketNum += 1;
  const overflowScript = join(root, 'emit-go-overflow.cjs');
  writeFileSync(overflowScript, `for (let i = 0; i < 4000; i++) {
    process.stdout.write(JSON.stringify({ Action: 'run', Package: 'm/big', Test: 'TestLongCaseNameNumber_' + i }) + '\\n');
    process.stdout.write(JSON.stringify({ Action: 'pass', Package: 'm/big', Test: 'TestLongCaseNameNumber_' + i, Elapsed: 0.001 }) + '\\n');
  }
  process.stdout.write(JSON.stringify({ Action: 'pass', Package: 'm/big', Elapsed: 1.0 }) + '\\n');`);
  const overflowRes = await runTestSuite(
    { cwd: root, command: `${quote(process.execPath)} ${quote(overflowScript)}`, env },
    { ...machine.ports, say: () => {}, stdout: { write() {} }, stderr: { write() {} } },
  );
  assert.equal(overflowRes.exitCode, 0);
  const overflowReceipt = JSON.parse(readFileSync(join(queue, `ticket-${ticketNum}.json`), 'utf8'));
  assert.equal(overflowReceipt.counts, null, 'truncated Go JSON lifecycle buffer must return null instead of wrong partial counts (#16)');
});
