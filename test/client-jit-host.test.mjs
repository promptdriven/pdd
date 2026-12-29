import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { chmodSync, cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, statSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { promisify } from 'node:util';
import { openArtifactCache } from '../runtime-jit/cache.mjs';
import {
  createClientJitHost, findRoot, hasHostedCheckEntry, hostedCheck, loadRuntimeClient, locate, operationTarget, projectFor, workspaceFor,
} from '../runtime-jit/bridge.mjs';
import {
  createPddModuleHost, detectProvider, findExecutable, NO_AGENT_MESSAGE, parseJson, SIM_AST_ABI, stringifyJson,
} from '../runtime-jit/module-host.mjs';
import { captureRepository, discoverOperations, expandScenario } from '../runtime-jit/operations.mjs';
import { proveOptionA, runCheck, startRuntimeServer } from '../scripts/prove-client-jit.mjs';
import { makeRepo, PROMPT, RULE, scenario, SCENARIO, STORY, VECTORS, write } from './helpers/client-jit-repo.mjs';

const ROOT = fileURLToPath(new URL('..', import.meta.url));
const BRIDGE = join(ROOT, 'runtime-jit', 'bridge.mjs');
const runtime = await loadRuntimeClient();
const needsRuntime = runtime ? false : 'set PDD_RUNTIME_CLIENT_PATH to a Runtime Client checkout';
const needsHostedCheck = needsRuntime || (hasHostedCheckEntry(runtime) ? false
  : 'set PDD_RUNTIME_CLIENT_PATH to a Runtime Client checkout or package with runCheck');
const run = promisify(execFile);

function scratch(t) {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-jit-test-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function artifact(source, operation = 'op', entry = 'op') {
  return Buffer.from(JSON.stringify({
    schema_version: SIM_AST_ABI, vm_version: '1', classification: 'compilable',
    operations: { [operation]: { mode: 'ast', entry_fn: entry } }, python_source: source,
  }));
}

const target = { path: 'prompts/op.prompt.md', operation: 'op', semantic_digest: 'a'.repeat(64) };
const host = createPddModuleHost();
const execute = (source, input = {}, capabilities = {}, limits = { timeMs: 5000 }) =>
  host.execute({ bytes: artifact(source), target, input, capabilities, limits });

// ---------------------------------------------------------------------------
// Durable SQLite inventory store
// ---------------------------------------------------------------------------

test('the inventory survives a restart, keeps workspaces apart and is private', t => {
  const stateDir = scratch(t);
  const first = openArtifactCache({ stateDir });
  first.transact('alpha', state => { state.records = { k: { record: { target: { path: 'p', operation: 'o', semantic_digest: 'd' } } } }; });
  first.transact('beta', state => { state.value = 9007199254740993n; });
  first.count('alpha', 'local_executions', 3);
  first.close();
  const second = openArtifactCache({ stateDir });
  t.after(() => second.close());
  assert.equal(second.transact('alpha', state => Object.keys(state.records).length), 1);
  assert.equal(second.transact('beta', state => state.value), 9007199254740993n);
  assert.equal(second.transact('beta', state => state.records), undefined);
  assert.deepEqual(second.counters('alpha'), { local_executions: 3 });
  assert.equal(statSync(second.path).mode & 0o777, 0o600);
  assert.equal(statSync(join(stateDir, 'client-jit')).mode & 0o777, 0o700);
});

test('a failed update rolls back and an async update is refused', t => {
  const cache = openArtifactCache({ stateDir: scratch(t) });
  t.after(() => cache.close());
  cache.transact('w', state => { state.n = 1; });
  assert.throws(() => cache.transact('w', state => { state.n = 2; throw new Error('boom'); }), /boom/);
  assert.throws(() => cache.transact('w', () => Promise.resolve(1)), /synchronous/);
  assert.equal(cache.transact('w', state => state.n), 1);
  assert.throws(() => cache.transact('', () => {}), /workspace/);
});

test('invalidate removes one operation, stale digests or the whole workspace', t => {
  const cache = openArtifactCache({ stateDir: scratch(t) });
  t.after(() => cache.close());
  const entry = (path, digest) => ({ record: { target: { path, operation: 'op', semantic_digest: digest }, artifact_digest: digest } });
  cache.transact('w', state => Object.assign(state, {
    records: { a: entry('a.prompt.md', '1'), b: entry('b.prompt.md', '2') }, pins: {}, blobs: { 1: 'AA==', 2: 'AA==' },
  }));
  assert.equal(cache.invalidateStale('w', [{ path: 'a.prompt.md', operation: 'op', semantic_digest: '1' }]).removed.length, 0);
  assert.equal(cache.invalidateStale('w', [{ path: 'b.prompt.md', operation: 'op', semantic_digest: '3' }]).removed.length, 1);
  assert.deepEqual(cache.transact('w', state => Object.keys(state.blobs)), ['1']);
  assert.equal(cache.invalidate('w', { path: 'a.prompt.md' }).removed.length, 1);
  cache.transact('w', state => { state.records = { a: entry('a.prompt.md', '1') }; });
  cache.scratch('w').transact('journal:x', row => { row.ok = true; });
  assert.equal(cache.invalidate('w').removed.length, 1);
  assert.equal(cache.status('w').workspaces[0].artifacts, 0);
  assert.deepEqual(cache.scratch('w').transact('journal:x', row => row), {});
});

// ---------------------------------------------------------------------------
// The sim-ast sandbox
// ---------------------------------------------------------------------------

test('the AST validator rejects imports, dunder access, eval, open and getattr', async () => {
  const bad = {
    'import os\ndef op(inp):\n    return 1\n': 'ast-import',
    'def op(inp):\n    import os\n    return 1\n': 'ast-import',
    'def op(inp):\n    return inp.__class__\n': 'ast-rejected',
    'def op(inp):\n    return eval("1")\n': 'ast-rejected',
    'def op(inp):\n    return open("/etc/passwd")\n': 'ast-rejected',
    'def op(inp):\n    return getattr(inp, "x")\n': 'ast-rejected',
    'def op(inp):\n    return __builtins__\n': 'ast-rejected',
    'def op(inp):\n    return (lambda: 1)()\n': 'ast-rejected',
    'def op(inp):\n    f = port\n    return f("x", inp)\n': 'ast-rejected',
  };
  for (const [source, code] of Object.entries(bad)) {
    const verdict = await host.validate(artifact(source), [{ input: {}, expected: 1 }], { target, profile: ['value'] });
    assert.equal(verdict.approved, false, source);
    assert.equal(verdict.evidence.code, code, source);
  }
});

test('is and is not work with None, True and False, and other identity checks are refused with the reason', async () => {
  const source = 'def op(inp):\n    v = inp["v"]\n    return [v is True, v is False, v is not None, None is v]\n';
  for (const [v, expected] of [[true, [true, false, true, false]], [false, [false, true, true, false]],
    [1, [false, false, true, false]], [null, [false, false, false, true]]]) {
    assert.deepEqual(await execute(source, { v }), { status: 'returned', result: expected }, String(v));
  }
  const events = [];
  const checked = createPddModuleHost({ onEvent: event => events.push(event) });
  const vectors = [{ input: { v: true }, expected: [true, false, true, false] }];
  assert.equal((await checked.validate(artifact(source), vectors, { target, profile: ['value'] })).approved, true);
  for (const [bad, code, reason] of [
    ['def op(inp):\n    a = inp\n    return a is inp\n', 'ast-rejected', /is and is not may only compare with None, True or False/],
    ['import os\ndef op(inp):\n    return 1\n', 'ast-import', /Imports are not allowed/],
  ]) {
    const verdict = await checked.validate(artifact(bad), vectors, { target, profile: ['value'] });
    assert.deepEqual([verdict.approved, verdict.evidence.code], [false, code]);
    assert.match(verdict.evidence.reason, reason);
    assert.match(events.pop().reason, reason);
  }
});

test('an infinite loop, a memory bomb, deep recursion and a slow loop end as unknown', async () => {
  const loop = await execute('def op(inp):\n    while True:\n        pass\n');
  assert.equal(loop.status, 'unknown');
  assert.equal(loop.error.code, 'step-budget');
  const bomb = await execute('def op(inp):\n    x = "a" * 1000\n    while True:\n        x = x + x\n');
  assert.deepEqual([bomb.status, bomb.error.code], ['unknown', 'value-too-large']);
  const power = await execute('def op(inp):\n    return 10 ** 100000000\n');
  assert.deepEqual([power.status, power.error.code], ['unknown', 'value-too-large']);
  const deep = await execute('def f(n):\n    return f(n + 1)\ndef op(inp):\n    return f(0)\n');
  assert.deepEqual([deep.status, deep.error.code], ['unknown', 'recursion-limit']);
  const started = Date.now();
  const slow = await execute('def op(inp):\n    n = 0\n    while True:\n        n = n + 1\n', {}, {}, { timeMs: 300 });
  assert.equal(slow.status, 'unknown');
  assert(Date.now() - started < 3000);
});

test('allocation bombs stop on the step meter before they grow large', async () => {
  const bombs = [
    'def op(inp):\n    s = "a" * 1000000\n    return f"' + '{s}'.repeat(1000) + '"\n',
    'def op(inp):\n    s = "a" * 1000000\n    return str([s] * 1000)\n',
    'def op(inp):\n    return sorted(range(50000000))\n',
    'def op(inp):\n    return [i for i in range(100000000)]\n',
    'def op(inp):\n    s = " a" * 500000\n    out = []\n    for i in range(100):\n        out.append(s.split(" "))\n    return len(out)\n',
    'def op(inp):\n    return all(range(1, 1000000000000))\n',
    'def op(inp):\n    a = [0] * 1000000\n    return [a] * 1000000\n',
  ];
  for (const source of bombs) {
    const started = Date.now();
    const outcome = await execute(source);
    assert.equal(outcome.status, 'unknown', source);
    assert(Date.now() - started < 4000, source);
  }
  const digits = await execute('def op(inp):\n    return round(5, -1000000000)\n');
  assert.deepEqual([digits.status, digits.error.code], ['unavailable', 'artifact-fault']);
});

test('after an effect may have run, a later refusal or cancellation is unknown', async () => {
  const charged = [];
  const refusedLater = await execute('def op(inp):\n    port("pay.charge", 1)\n    return clock()\n', {}, {
    invokeEffect: (name, amount) => { charged.push(amount); return { status: 'returned', result: true }; },
  });
  assert.deepEqual([refusedLater.status, charged], ['unknown', [1]]);
  const cancelledLater = await execute('def op(inp):\n    port("a.b", 1)\n    return port("a.b", 2)\n', {}, {
    invokeEffect: (name, n) => n === 1 ? { status: 'returned', result: 1 } : { status: 'cancelled', error: { code: 'c', reason: 'c' } },
  });
  assert.equal(cancelledLater.status, 'unknown');
  const refusedFirst = await execute('def op(inp):\n    return port("a.b", 1)\n', {}, {
    invokeEffect: () => ({ status: 'refused', error: { code: 'deny', reason: 'deny' } }),
  });
  assert.equal(refusedFirst.status, 'refused');
});

test('artifact faults before any dispatch are unavailable; after a dispatch they are unknown', async () => {
  const before = await execute('def op(inp):\n    return inp["missing"]\n');
  assert.deepEqual([before.status, before.error.code], ['unavailable', 'artifact-fault']);
  const after = await execute('def op(inp):\n    port("a.b", {})\n    return inp["missing"]\n', {}, {
    invokeEffect: () => ({ status: 'returned', result: 1 }),
  });
  assert.equal(after.status, 'unknown');
});

test('execute mediates world, port, nested calls, clock and randomness', async () => {
  const calls = [];
  const outcome = await execute([
    'def op(inp):',
    '    stock = world_get("stock")',
    '    world_set("stock", stock - inp["n"])',
    '    world_delete("hold")',
    '    receipt = port("warehouse.reserve", {"n": inp["n"]})',
    '    total = call_prompt("prompts/price.prompt.md", "price", {"n": inp["n"]})',
    '    return {"receipt": receipt, "total": total, "at": clock(), "r": randomness(), "big": 2 ** 64}',
  ].join('\n') + '\n', { n: 2 }, {
    world: () => ({ transaction_id: 'tx', base_revision: '0', view_revision: '3',
      fields: { stock: 5, hold: true }, field_versions: { stock: '1', hold: '2' } }),
    invokeEffect: (name, args) => { calls.push(['port', name, args]); return { status: 'returned', result: 'r-1' }; },
    invokePrompt: (path, operation, args) => { calls.push(['prompt', path, operation, args]); return { status: 'returned', result: 20 }; },
    clock: () => '2026-12-07T00:00:00Z',
    randomness: () => 7,
  });
  assert.equal(outcome.status, 'returned', stringifyJson(outcome));
  assert.deepEqual(outcome.result, { receipt: 'r-1', total: 20, at: '2026-12-07T00:00:00Z', r: 7, big: 18446744073709551616n });
  assert.deepEqual(outcome.world_delta, {
    transaction_id: 'tx', view_revision: '3', reads: { stock: '1' },
    writes: [{ kind: 'set', field: 'stock', value: 3 }, { kind: 'delete', field: 'hold' }],
  });
  assert.deepEqual(calls, [['port', 'warehouse.reserve', { n: 2 }], ['prompt', 'prompts/price.prompt.md', 'price', { n: 2 }]]);
});

test('missing capabilities refuse, malformed or failing hosts give unknown, and domain errors pass through', async () => {
  const denied = await execute('def op(inp):\n    return port("a.b", {})\n');
  assert.deepEqual([denied.status, denied.error.code], ['refused', 'capability-denied']);
  const malformed = await execute('def op(inp):\n    return port("a.b", {})\n', {}, { invokeEffect: () => 42 });
  assert.equal(malformed.status, 'unknown');
  const thrown = await execute('def op(inp):\n    return world_get("x")\n', {}, { world: () => { throw new Error('x'); } });
  assert.equal(thrown.status, 'unknown');
  const nested = await execute('def op(inp):\n    return call_prompt("p", "o", {})\n', {}, {
    invokePrompt: () => ({ status: 'domain-error', error: { code: 'sold-out' } }),
  });
  assert.deepEqual(nested, { status: 'domain-error', error: { code: 'sold-out' } });
  const undeclared = await execute('def op(inp):\n    return world_get("secret")\n', {}, {
    world: () => ({ transaction_id: 't', base_revision: '0', view_revision: '0', fields: {}, field_versions: {} }),
  });
  assert.deepEqual([undeclared.status, undeclared.error.code], ['refused', 'world-field-undeclared']);
  const failed = await execute('def op(inp):\n    fail("out-of-stock", "No stock.", {"left": 0})\n');
  assert.deepEqual(failed, { status: 'domain-error', error: { code: 'out-of-stock', reason: 'No stock.', details: { left: 0 } } });
});

test('the output ceiling and caller cancellation are enforced', async () => {
  const large = await execute('def op(inp):\n    return "x" * 5000\n', {}, {}, { timeMs: 5000, outputBytes: 1024 });
  assert.deepEqual([large.status, large.error.code], ['unknown', 'output-limit']);
  const controller = new AbortController();
  setTimeout(() => controller.abort(), 100);
  const cancelled = await host.execute({ bytes: artifact('def op(inp):\n    while True:\n        pass\n'), target, input: {},
    capabilities: {}, limits: { timeMs: 5000 }, signal: controller.signal });
  assert.equal(cancelled.status, 'cancelled');
  const corrupt = await host.execute({ bytes: Buffer.from('{"schema_version":"other"}'), target, input: {}, limits: {} });
  assert.deepEqual([corrupt.status, corrupt.error.code], ['refused', 'artifact-invalid']);
});

// ---------------------------------------------------------------------------
// generate and validate
// ---------------------------------------------------------------------------

const inputs = {
  project_id: 'p', target, compiler_id: 'c', toolchain_id: 't', execution_abi: SIM_AST_ABI, platform: 'x',
  prompt: '# Op\n\n```sim-ast op\ndef op(inp):\n    return inp["value"] + 1\n```\n', sources: [], interfaces: [], declared_ports: [],
};

test('generate is blind to validation data and lowers an authored sim-ast block', async () => {
  await assert.rejects(host.generate({ ...inputs, vectors: [{ input: {}, expected: 1 }] }), /allowlisted/);
  const bytes = await host.generate(inputs);
  assert.equal(JSON.parse(Buffer.from(bytes)).operations.op.entry_fn, 'op');
  assert.equal((await host.generate({ ...inputs, prompt: '# Op\n\nNo program here.\n' })).byteLength, 0);
});

test('validate approves only artifacts that match every approved vector and its profile', async () => {
  const good = artifact('def op(inp):\n    return inp["value"] + 1\n');
  const vectors = [{ input: { value: 1 }, expected: 2 }, { input: { value: 41 }, expected: 42 }];
  const approved = await host.validate(good, vectors, { target, profile: ['value'] });
  assert.equal(approved.approved, true);
  assert.deepEqual(approved.profile, ['value']);
  // Deliberate break: an artifact that is right for one vector and wrong for the other is rejected.
  const wrong = await host.validate(artifact('def op(inp):\n    return 2\n'), vectors, { target, profile: ['value'] });
  assert.deepEqual([wrong.approved, wrong.evidence.code, wrong.evidence.vector], [false, 'vector-mismatch', 1]);
  const uncovered = await host.validate(artifact('def op(inp):\n    return port("a.b", inp)\n'),
    [{ input: {}, expected: 1, effects: { 'a.b': 1 } }], { target, profile: ['value'] });
  assert.deepEqual([uncovered.approved, uncovered.evidence.code], [false, 'profile-not-covered']);
  const world = artifact('def op(inp):\n    world_set("n", world_get("n") + 1)\n    return None\n');
  assert.equal((await host.validate(world, [{ input: {}, expected: null, world: { n: 1 }, expected_world: { n: 2 } }],
    { target, profile: ['value', 'world-write'] })).approved, true);
  assert.equal((await host.validate(world, [{ input: {}, expected: null, world: { n: 1 } }],
    { target, profile: ['value', 'world-write'] })).approved, false, 'unexpected world writes break parity');
  const error = artifact('def op(inp):\n    fail("empty")\n');
  assert.equal((await host.validate(error, [{ input: {}, expected_error: 'empty' }], { target, profile: ['value'] })).approved, true);
  assert.equal((await host.validate(error, [{ input: {}, expected: 1 }], { target, profile: ['value'] })).approved, false);
});

test('the provider adapter runs blind in an empty folder, bounds its output and is abortable', async t => {
  const dir = scratch(t);
  const log = join(dir, 'log.json');
  const fake = join(dir, 'fake-claude');
  writeFileSync(fake, [
    '#!/usr/bin/env node',
    "const fs = require('node:fs');",
    "let prompt = '';",
    "process.stdin.on('data', d => { prompt += d; });",
    "process.stdin.on('end', () => {",
    '  fs.writeFileSync(' + JSON.stringify(log) + ', JSON.stringify({ cwd: process.cwd(), files: fs.readdirSync(process.cwd()), args: process.argv.slice(2), prompt }));',
    "  if (process.env.FAKE_SLEEP) { setTimeout(() => {}, 10000); return; }",
    "  process.stdout.write('Here it is:\\n```json\\n' + JSON.stringify({ schema_version: '" + SIM_AST_ABI + "', vm_version: '1',",
    "    classification: 'compilable', operations: { op: { mode: 'ast', entry_fn: 'op' } }, python_source: 'def op(inp):\\n    return 1\\n' }) + '\\n```\\n');",
    '});',
  ].join('\n'));
  chmodSync(fake, 0o755);
  const provider = createPddModuleHost({ provider: 'claude', providerCommand: fake });
  const bytes = await provider.generate({ ...inputs, prompt: '# Op\n\nReturn one.\n' });
  assert.equal(JSON.parse(Buffer.from(bytes)).python_source, 'def op(inp):\n    return 1\n');
  const seen = JSON.parse(readFileSync(log, 'utf8'));
  assert.deepEqual(seen.files, []);
  assert.deepEqual(seen.args, ['-p', '--output-format', 'json']);
  assert.match(seen.prompt, /Return one\./);
  assert.doesNotMatch(seen.prompt, /expected/);
  process.env.FAKE_SLEEP = '1';
  t.after(() => { delete process.env.FAKE_SLEEP; });
  const controller = new AbortController();
  setTimeout(() => controller.abort(new Error('stop')), 200);
  const started = Date.now();
  await assert.rejects(provider.generate(inputs, { signal: controller.signal }), /stop/);
  assert(Date.now() - started < 5000);
});

// A fake local agent: it logs its name and arguments, then prints `reply` (default: an artifact for `op` that returns 7).
// With `exit`, it writes `stderr` and exits with that code instead.
function fakeAgent(dir, name, log, { reply, exit, stderr = '' } = {}) {
  const artifact = reply ?? { schema_version: SIM_AST_ABI, vm_version: '1', classification: 'compilable',
    operations: { op: { mode: 'ast', entry_fn: 'op' } }, python_source: 'def op(inp):\n    return 7\n' };
  const file = join(dir, name);
  writeFileSync(file, [
    '#!' + process.execPath,
    "const fs = require('node:fs');",
    "process.stdin.resume(); process.stdin.on('end', () => {",
    '  fs.appendFileSync(' + JSON.stringify(log) + ', JSON.stringify({ name: ' + JSON.stringify(name) + ', args: process.argv.slice(2) }) + "\\n");',
    exit === undefined ? '  process.stdout.write(' + JSON.stringify(JSON.stringify(artifact)) + ');'
      : '  process.stderr.write(' + JSON.stringify(stderr) + '); process.exitCode = ' + exit + ';',
    '});',
  ].join('\n'));
  chmodSync(file, 0o755);
}

test('auto uses an authored block first, then the first local agent on PATH, else says how to fix it', async t => {
  const bin = scratch(t);
  const log = join(bin, 'calls.log');
  const env = { PATH: bin };
  const calls = () => { try { return readFileSync(log, 'utf8').trim().split('\n').map(line => JSON.parse(line)); } catch { return []; } };
  assert.equal(detectProvider(env), null);
  fakeAgent(bin, 'claude', log);
  assert.equal(detectProvider(env), 'claude');
  fakeAgent(bin, 'pdd-claude', log);
  assert.equal(detectProvider(env), 'pdd-claude');
  fakeAgent(bin, 'codex', log);
  assert.equal(detectProvider(env), 'codex');
  fakeAgent(bin, 'pdd-codex', log);
  assert.equal(detectProvider(env), 'pdd-codex');

  const events = [];
  const auto = createPddModuleHost({ provider: 'auto', env, onEvent: event => events.push(event) });
  // An authored block lowers with 0 AI calls even when agents are installed.
  assert.equal(JSON.parse(Buffer.from(await auto.generate(inputs))).python_source, 'def op(inp):\n    return inp["value"] + 1\n');
  assert.deepEqual(calls(), []);
  assert.deepEqual(events.pop(), { event: 'generate', generator: 'builtin', ai: false, ok: true });
  // No block: the first agent in order runs once, blind, and counts as an AI generation.
  const plain = { ...inputs, prompt: '# Op\n\nReturn seven.\n' };
  assert.equal(JSON.parse(Buffer.from(await auto.generate(plain))).python_source, 'def op(inp):\n    return 7\n');
  assert.deepEqual(calls(), [{ name: 'pdd-codex', args: ['exec', '--skip-git-repo-check', '--sandbox', 'read-only', '-'] }]);
  assert.deepEqual(events.pop(), { event: 'generate', generator: 'pdd-codex', ai: true, ok: true });
  // No block and no agent: no artifact, and an actionable code.
  const none = createPddModuleHost({ provider: 'auto', env: { PATH: scratch(t) }, onEvent: event => events.push(event) });
  assert.equal((await none.generate(plain)).byteLength, 0);
  assert.deepEqual(events.pop(), { event: 'generate', generator: 'auto', ai: false, ok: false, code: 'no-local-agent',
    reason: NO_AGENT_MESSAGE });
  assert.match(NO_AGENT_MESSAGE, /install or log in to codex or claude, or pass --provider/i);
  assert.throws(() => createPddModuleHost({ provider: 'gpt' }), /Unknown Client JIT generator/);
});

test('a failed provider compile says why: exit code and stderr, interpreted-only or an invalid reply', async t => {
  const bin = scratch(t);
  const log = join(bin, 'calls.log');
  const plain = { ...inputs, prompt: '# Op\n\nReturn seven.\n' };
  const reasonFor = async (options) => {
    rmSync(join(bin, 'codex'), { force: true });
    fakeAgent(bin, 'codex', log, options);
    const events = [];
    const agent = createPddModuleHost({ provider: 'codex', env: { PATH: bin }, onEvent: event => events.push(event) });
    assert.equal((await agent.generate(plain)).byteLength, 0);
    const { code, reason, ai } = events.pop();
    assert.equal(ai, true);
    return [code, reason];
  };
  assert.deepEqual(await reasonFor({ exit: 1, stderr: 'warming up\nNot logged in. Run codex login.\n' }),
    ['provider-failed', 'codex exited with code 1: Not logged in. Run codex login.']);
  assert.deepEqual(await reasonFor({ reply: { schema_version: SIM_AST_ABI, vm_version: '1',
    classification: 'interpreted-only', operations: {}, python_source: '' } }),
  ['interpreted-only', 'The agent says op cannot run as a local program (interpreted-only).']);
  assert.deepEqual(await reasonFor({ reply: { hello: 'world' } }),
    ['artifact-invalid', 'The generated reply is not a valid sim-ast artifact for op.']);
  const events = [];
  const rejected = createPddModuleHost({ onEvent: event => events.push(event) });
  await rejected.validate(artifact('def op(inp):\n    return 2\n'), [{ input: { value: 1 }, expected: 2 }, { input: { value: 4 }, expected: 5 }],
    { target, profile: ['value'] });
  assert.deepEqual(events.pop(), { event: 'validate', approved: false, code: 'vector-mismatch', vector: 1, vectors: 2 });
});

test('the repository root and workspace come from --root, PDD_JIT_WORKSPACE as a path or ID, or the nearest repo folder', t => {
  const repo = makeRepo(scratch(t));
  const elsewhere = scratch(t);
  assert.equal(findRoot(join(repo, 'prompts')), repo);
  assert.equal(findRoot(elsewhere), elsewhere);
  assert.deepEqual(locate({}, {}, join(repo, 'prompts')), { root: repo, workspace: workspaceFor(repo) });
  // pdd passes the absolute repository path in PDD_JIT_WORKSPACE.
  assert.deepEqual(locate({}, { PDD_JIT_WORKSPACE: repo }, elsewhere), { root: repo, workspace: workspaceFor(repo) });
  assert.deepEqual(locate({ root: repo }, { PDD_JIT_WORKSPACE: 'team-ws' }, elsewhere), { root: repo, workspace: 'team-ws' });
  assert.match(projectFor(workspaceFor(repo)), /^local-[0-9a-f]{16}$/);
  assert.match(projectFor('prove-workspace'), /^local-[0-9a-f]{16}$/);
});

// ---------------------------------------------------------------------------
// Operation discovery
// ---------------------------------------------------------------------------

test('discovery finds operations from plain-prose prompts and Story steps, with the dependency closure', t => {
  const root = makeRepo(scratch(t));
  const capture = captureRepository(root);
  const [row] = discoverOperations({ sources: capture.sources });
  assert.equal(row.path, PROMPT);
  assert.equal(row.operation, 'increment');
  assert.deepEqual(row.files.map(file => [file.path, file.kind]), [[PROMPT, 'source'], [RULE, 'contract']]);
  assert.equal(row.vectors.length, 2);
  assert.deepEqual(row.profile, ['value']);
  assert.deepEqual([row.called_interfaces, row.declared_resources, row.declaration.bindings], [{}, {}, {}]);
  assert.equal(row.declaration.validateInput({ value: 1 }), true);
  assert.equal(row.declaration.validateInput(1), false, 'Story inputs are objects');
  assert.equal(row.declaration.validateResult(Number.NaN), false);
  assert.equal(row.declaration.validateError({ code: 'negative' }), true);
  assert.equal(row.declaration.validateError({ code: '' }), false);
  assert(capture.sources.every(file => !file.path.startsWith('test/client-jit/') || !row.files.some(f => f.path === file.path)));
  assert.deepEqual(capture.stories, [{ story_path: 'user_stories/increment.md', tests: [SCENARIO] }]);
  write(root, RULE, '# Increment rule\n\n## Dependencies\n\n- [bad](100%25off%zz.md)\n');
  assert.equal(discoverOperations({ sources: captureRepository(root).sources }).length, 1);
  // A step whose prompt is missing or outside prompts/ names no operation.
  write(root, 'test/runtime/other.json', { story_path: STORY, steps: [
    { entry_path: 'prompts/missing.prompt.md', op: 'increment', input: { value: 1 }, checks: { 1: [['result', '', '=', 2]] } },
    { entry_path: 'docs/increment.prompt.md', op: 'increment', input: { value: 1 }, checks: { 1: [['result', '', '=', 2]] } },
  ] });
  assert.deepEqual(discoverOperations({ sources: captureRepository(root).sources }).map(item => item.path), [PROMPT]);
});

test('Story world checks give the world fields and the profile', t => {
  const root = makeRepo(scratch(t));
  rmSync(join(root, 'test'), { recursive: true, force: true });
  write(root, 'tests/tally.json', { story_path: STORY, entry_path: PROMPT, initial_world: { count: 1, old: true }, steps: [
    { op: 'increment', input: { value: 1 }, checks: { 1: [['result', '', '=', 2], ['world', '', '=', { count: 2, seen: 1 }]] } },
  ] });
  const [row] = discoverOperations({ sources: captureRepository(root).sources });
  assert.deepEqual(row.declaration.readFields, ['count', 'old', 'seen']);
  assert.deepEqual(Object.keys(row.declaration.writeFields), ['count', 'seen']);
  assert.deepEqual(row.declaration.deleteFields, ['old']);
  assert.deepEqual(row.profile, ['value', 'world-read', 'world-write']);
  assert.deepEqual(row.vectors, [{ input: { value: 1 }, expected: 2, expected_world: { count: 2, seen: 1 },
    world: { count: 1, old: true }, world_fields: ['count', 'old', 'seen'] }]);
});

// A repo with only a normal Story scenario in tests/*.json (compact form) and no test/client-jit/ folder.
function storyOnlyRepo(root, steps) {
  makeRepo(root);
  rmSync(join(root, 'test'), { recursive: true, force: true });
  write(root, 'tests/increment.json', { story_path: STORY, entry_path: PROMPT, steps });
  return root;
}

test('vectors come from plain Story scenarios when there is no test/client-jit folder', t => {
  const root = storyOnlyRepo(scratch(t), [
    { op: 'increment', input: { value: 2 }, checks: { 1: [['result', '', '=', 3]] } },
    { op: 'increment', input: { value: 2 }, checks: { 1: [['result', '', '=', 3]] } },
    { op: 'increment', input: { value: 9 }, checks: { 1: [['result', '/x', '=', 10]] } },
    { op: 'increment', input: { value: 5 }, checks: { 1: [['result', '', '>=', 6]] } },
    { op: 'increment', input: { value: { $step: 'first' } }, checks: { 1: [['result', '', '=', 4]] } },
    { op: 'increment', input: { value: -1 }, checks: { 1: [['error', '=', 'negative']] } },
    { op: 'increment', input: { value: 0 }, checks: { 1: [['result', '', '=', 1], ['error', '=', 'x']] } },
  ]);
  const capture = captureRepository(root);
  assert(!capture.sources.some(file => file.path.startsWith('test/client-jit/')));
  const [row] = discoverOperations({ sources: capture.sources });
  // Only whole-outcome equals checks become vectors; partial, non-equals, referenced and contradictory steps do not.
  assert.deepEqual(row.vectors, [{ input: { value: 2 }, expected: 3 }, { input: { value: -1 }, expected_error: { code: 'negative' } }]);
  assert.equal(row.vector_source, 'stories');
  assert(!row.files.some(file => file.path.startsWith('tests/')), 'scenarios never join the generator closure');
  // An explicit vector file wins over the Story steps.
  write(root, VECTORS, { entry_path: PROMPT, operation: 'increment', vectors: [{ input: { value: 41 }, expected: 42 }] });
  const [explicit] = discoverOperations({ sources: captureRepository(root).sources });
  assert.deepEqual([explicit.vectors, explicit.vector_source], [[{ input: { value: 41 }, expected: 42 }], 'vectors']);
});

// ---------------------------------------------------------------------------
// With the real Runtime Client
// ---------------------------------------------------------------------------

test('a stale semantic digest is refused before dispatch', { skip: needsRuntime }, async t => {
  const root = makeRepo(scratch(t));
  const jit = await createClientJitHost({ root, stateDir: scratch(t), workspace: 'w', projectId: 'p', runtime });
  t.after(() => jit.close());
  const capture = captureRepository(root);
  const [row] = discoverOperations({ sources: capture.sources });
  assert.equal((await jit.inventory.compile(jit.specFor(row, capture))).status, 'ready');
  const [record] = jit.cache.transact('w', state => Object.values(state.records).map(entry =>
    ({ ...entry.record, bytes: Buffer.from(state.blobs[entry.record.artifact_digest], 'base64') })));
  const limits = { now: Date.now, timeMs: 5000, outputBytes: 65536, memoryBytes: 1 << 26 };
  const call = targetDigest => ({ target: { ...record.target, semantic_digest: targetDigest }, input: { value: 4 },
    deadline_at: new Date(Date.now() + 5000).toISOString() });
  assert.deepEqual(await runtime.localHost.executeArtifact(record, call(record.target.semantic_digest), {}, jit.moduleHost, limits),
    { status: 'returned', result: 5 });
  const stale = await runtime.localHost.executeArtifact(record, call('b'.repeat(64)), {}, jit.moduleHost, limits);
  assert.deepEqual([stale.status, stale.error.code], ['refused', 'artifact-mismatch']);
  const timeout = await runtime.localHost.executeArtifact(record, call(record.target.semantic_digest), {}, {
    ...jit.moduleHost, execute: () => new Promise(() => {}),
  }, { ...limits, timeMs: 200 });
  assert.equal(timeout.status, 'unknown');
});

test('a wrong generated artifact is rejected and never stored', { skip: needsRuntime }, async t => {
  const root = makeRepo(scratch(t), { source: 'def increment(inp):\n    return 2\n' });
  const jit = await createClientJitHost({ root, stateDir: scratch(t), workspace: 'w', projectId: 'p', runtime });
  t.after(() => jit.close());
  const capture = captureRepository(root);
  const [row] = discoverOperations({ sources: capture.sources });
  assert.equal((await jit.inventory.compile(jit.specFor(row, capture))).status, 'rejected');
  assert.equal(jit.cache.status('w').workspaces[0].artifacts, 0);
});

test('the bridge CLI keeps its JSON contract for status, compile, test and invalidate', { skip: needsRuntime }, async t => {
  const root = makeRepo(scratch(t));
  const stateDir = scratch(t);
  const bridge = async (...args) => {
    try {
      const { stdout } = await run(process.execPath, [BRIDGE, ...args, '--json', '--root', root, '--state-dir', stateDir]);
      return { code: 0, json: parseJson(stdout) };
    } catch (error) {
      return { code: error.code, json: error.stdout ? parseJson(error.stdout) : null, stderr: error.stderr };
    }
  };
  const cold = await bridge('status');
  assert.deepEqual([cold.code, cold.json.schema, cold.json.percent_compiled, cold.json.operations], [0, 'pdd.client-jit.v1', 0,
    { total: 1, eligible: 1, compiled: 0 }]);
  const notYet = await bridge('test');
  assert.deepEqual([notYet.code, notYet.json.rows[0].reason], [3, 'no-local-artifact']);
  const compiled = await bridge('compile');
  assert.deepEqual([compiled.code, compiled.json.results[0].status], [0, 'ready']);
  const checked = await bridge('test');
  assert.deepEqual([checked.code, checked.json.rows[0].state, checked.json.rows[0].steps[0].execution_kind], [0, 'passed', 'local-jit']);
  const warm = await bridge('status');
  assert.deepEqual([warm.json.percent_compiled, warm.json.artifacts, warm.json.ai_calls_saved], [100, 1, 1]);
  write(root, SCENARIO, scenario(4, 99));
  const failing = await bridge('test');
  assert.deepEqual([failing.code, failing.json.rows[0].state], [1, 'failed']);
  const forced = await bridge('compile', PROMPT, '--force', '--operation', 'increment');
  assert.deepEqual([forced.code, forced.json.results[0].status], [0, 'ready']);
  const named = await bridge('test', 'user_stories/increment.md');
  assert.equal(named.json.rows.length, 1);
  const other = await bridge('test', 'user_stories/other.md');
  assert.deepEqual([other.code, other.json.rows.length], [3, 0]);
  const removed = await bridge('invalidate', PROMPT);
  assert.deepEqual([removed.code, removed.json.removed.length], [0, 1]);
  assert.equal((await bridge('status')).json.invalidated, 2);
  const byName = await bridge('compile', '--operation', 'increment');
  assert.deepEqual(byName.json.results.map(item => item.status), ['ready']);
  assert.equal((await bridge('compile', '--operation', 'missing')).json.results.length, 0);
  const empty = scratch(t);
  const none = await run(process.execPath, [BRIDGE, 'compile', '--json', '--root', empty, '--state-dir', stateDir]);
  assert.deepEqual(parseJson(none.stdout).results, []);
  for (const args of [['invalidate'], ['invalidate', PROMPT, '--all'], ['status', 'extra'], ['compile', '--operation', '#x'],
    ['compile', 'a.prompt.md', 'b.prompt.md'], ['invalidate', '--operation', 'increment']]) {
    assert.equal((await bridge(...args)).code, 2, args.join(' '));
  }
});

test('compile with no provider flag uses Story vectors and auto, and explains a missing agent', { skip: needsRuntime }, async t => {
  const root = storyOnlyRepo(scratch(t), [{ op: 'increment', input: { value: 2 }, checks: { 1: [['result', '', '=', 3]] } }]);
  const stateDir = scratch(t);
  const bin = scratch(t);
  symlinkSync(findExecutable('python3'), join(bin, 'python3'));
  const bridge = async (cwd, ...args) => {
    try {
      const { stdout } = await run(process.execPath, [BRIDGE, ...args, '--json', '--root', cwd, '--state-dir', stateDir],
        { env: { ...process.env, PATH: bin } });
      return { code: 0, json: parseJson(stdout) };
    } catch (error) {
      return { code: error.code, json: error.stdout ? parseJson(error.stdout) : null };
    }
  };
  // The authored block lowers with 0 AI calls, validated against the Story-derived vector.
  const compiled = await bridge(root, 'compile');
  assert.deepEqual([compiled.code, compiled.json.provider, compiled.json.results[0].status, compiled.json.ai_generations],
    [0, 'auto', 'ready', 0]);
  const status = await bridge(root, 'status');
  assert.deepEqual([status.json.percent_compiled, status.json.targets[0].vector_source], [100, 'stories']);
  assert.equal((await bridge(root, 'test')).json.rows[0].state, 'passed');
  // No block and no agent on PATH: an actionable message instead of a silent rejection.
  const bare = storyOnlyRepo(scratch(t), [{ op: 'increment', input: { value: 2 }, checks: { 1: [['result', '', '=', 3]] } }]);
  write(bare, PROMPT, readFileSync(join(bare, PROMPT), 'utf8').replace(/```sim-ast[\s\S]*?```\n\n/, ''));
  const missing = await bridge(bare, 'compile');
  assert.equal(missing.code, 1);
  assert.deepEqual(missing.json.results[0].error, { code: 'no-local-agent', message: NO_AGENT_MESSAGE });
  assert.equal((await bridge(bare, 'compile', '--provider', 'gpt')).code, 2);
});

// Runtime Clients that predate the readiness field open a client root without it.
const needsReadiness = needsRuntime || (readFileSync(join(runtime.dir, 'src', 'runtime', 'client-jit-entrypoints.mjs'), 'utf8')
  .includes('client_root_interpret_ready') ? false : 'this Runtime Client does not read client_root_interpret_ready');

test('a server without client_root_interpret_ready gets a hosted Check, never a crash', { skip: needsReadiness }, async t => {
  const root = makeRepo(scratch(t));
  const jit = await createClientJitHost({ root, stateDir: scratch(t), workspace: 'w', projectId: 'p', runtime });
  t.after(() => jit.close());
  const capture = captureRepository(root);
  const [row] = discoverOperations({ sources: capture.sources });
  assert.equal((await jit.inventory.compile(jit.specFor(row, capture))).status, 'ready');
  const server = await startRuntimeServer(runtime, { projectId: 'p', interpretReady: false });
  t.after(() => server.close());
  const result = await runCheck(runtime, jit, server.origin, root);
  assert.deepEqual([result.route, result.state, server.state.hostedInterpretations], ['hosted', 'passed', 1]);
});

// The combined pdd path: PDD_JIT_WORKSPACE is the repository path and the current folder is not the root.
async function bridgeIn(cwd, env, ...args) {
  try {
    const { stdout } = await run(process.execPath, [BRIDGE, ...args, '--json'], { cwd, env });
    return { code: 0, json: parseJson(stdout) };
  } catch (error) {
    return { code: error.code, json: error.stdout ? parseJson(error.stdout) : null, stderr: error.stderr };
  }
}

test('PDD_JIT_WORKSPACE as a repository path and a run from prompts/ give IDs the Runtime Client accepts', { skip: needsRuntime }, async t => {
  const repo = makeRepo(scratch(t));
  const env = { ...process.env, PDD_STATE_DIR: scratch(t), PDD_JIT_WORKSPACE: repo };
  const compiled = await bridgeIn(scratch(t), env, 'compile');
  assert.deepEqual([compiled.code, compiled.json.workspace, compiled.json.results.map(item => item.status)],
    [0, workspaceFor(repo), ['ready']]);
  const fromPrompts = { ...env };
  delete fromPrompts.PDD_JIT_WORKSPACE;
  const status = await bridgeIn(join(repo, 'prompts'), fromPrompts, 'status');
  assert.deepEqual([status.code, status.json.workspace, status.json.operations, status.json.percent_compiled],
    [0, workspaceFor(repo), { total: 1, eligible: 1, compiled: 1 }, 100]);
  assert.equal((await bridgeIn(repo, { ...env, PDD_JIT_WORKSPACE: 'bad id' }, 'status')).code, 2);
  assert.equal((await bridgeIn(repo, env, 'status', '--project-id', 'local/x')).code, 2);
});

test('a new Story input after one compile runs locally with 0 AI generations, and status agrees with test', { skip: needsRuntime }, async t => {
  const repo = storyOnlyRepo(scratch(t), [{ op: 'increment', input: { value: 2 }, checks: { 1: [['result', '', '=', 3]] } }]);
  write(repo, PROMPT, readFileSync(join(repo, PROMPT), 'utf8').replace(/```sim-ast[\s\S]*?```\n\n/, ''));
  const bin = scratch(t);
  const log = join(bin, 'calls.log');
  symlinkSync(findExecutable('python3'), join(bin, 'python3'));
  fakeAgent(bin, 'claude', log, { reply: { schema_version: SIM_AST_ABI, vm_version: '1', classification: 'compilable',
    operations: { increment: { mode: 'ast', entry_fn: 'increment' } }, python_source: 'def increment(inp):\n    return inp["value"] + 1\n' } });
  const stateDir = scratch(t);
  const env = { ...process.env, PATH: bin, PDD_STATE_DIR: stateDir, PDD_JIT_WORKSPACE: repo };
  const agentCalls = () => readFileSync(log, 'utf8').trim().split('\n').length;
  const story = (value, expected) => write(repo, 'tests/increment.json', { story_path: STORY, entry_path: PROMPT,
    steps: [{ op: 'increment', input: { value }, checks: { 1: [['result', '', '=', expected]] } }] });

  const compiled = await bridgeIn(repo, env, 'compile');
  assert.deepEqual([compiled.json.results[0].status, compiled.json.ai_generations, agentCalls()], ['ready', 1, 1]);
  story(41, 42);
  const status = await bridgeIn(repo, env, 'status');
  const checked = await bridgeIn(repo, env, 'test');
  assert.deepEqual([status.json.percent_compiled, checked.code, checked.json.rows[0].state, checked.json.rows[0].steps[0].execution_kind],
    [100, 0, 'passed', 'local-jit']);
  assert.deepEqual([checked.json.summary.local_steps, agentCalls(), (await bridgeIn(repo, env, 'status')).json.ai_generations], [1, 1, 1]);
  // A Story expectation that the artifact does not meet: both commands say it is not ready, and no agent runs.
  story(5, 99);
  const stale = await bridgeIn(repo, env, 'status');
  const notRun = await bridgeIn(repo, env, 'test');
  assert.deepEqual([stale.json.percent_compiled, stale.json.targets[0].compiled, notRun.code, notRun.json.rows[0].reason, agentCalls()],
    [0, false, 3, 'no-local-artifact', 1]);
  // A provider that cannot log in: the compile result says why.
  rmSync(join(bin, 'claude'));
  fakeAgent(bin, 'claude', log, { exit: 1, stderr: 'Not logged in\n' });
  const failed = await bridgeIn(repo, env, 'compile');
  assert.deepEqual([failed.code, failed.json.results[0].status, failed.json.results[0].reason],
    [1, 'rejected', 'claude exited with code 1: Not logged in']);
});

test('a compile that the sandbox refuses names the refused construct', { skip: needsRuntime }, async t => {
  const repo = makeRepo(scratch(t));
  write(repo, PROMPT, readFileSync(join(repo, PROMPT), 'utf8').replace(/```sim-ast[\s\S]*?```\n\n/, ''));
  const bin = scratch(t);
  symlinkSync(findExecutable('python3'), join(bin, 'python3'));
  fakeAgent(bin, 'claude', join(bin, 'calls.log'), { reply: { schema_version: SIM_AST_ABI, vm_version: '1',
    classification: 'compilable', operations: { increment: { mode: 'ast', entry_fn: 'increment' } },
    python_source: 'def increment(inp):\n    v = inp["value"]\n    if v is inp:\n        return 0\n    return v + 1\n' } });
  const env = { ...process.env, PATH: bin, PDD_STATE_DIR: scratch(t), PDD_JIT_WORKSPACE: repo };
  const failed = await bridgeIn(repo, env, 'compile');
  assert.deepEqual([failed.code, failed.json.results[0].status, failed.json.results[0].error.code], [1, 'rejected', 'ast-rejected']);
  assert.match(failed.json.results[0].reason, /\(ast-rejected\): is and is not may only compare with None, True or False/);
});

// Run the fixture against the real host, Runtime Client and a loopback server.
test('Client JIT host fixture', { skip: needsHostedCheck }, async t => {
  const fixture = JSON.parse(readFileSync(join(ROOT, 'test/fixtures/client-jit-host.json'), 'utf8'));
  const root = makeRepo(scratch(t));
  const stateDir = scratch(t);
  const server = await startRuntimeServer(runtime, { projectId: 'story' });
  t.after(() => server.close());
  let jit = await createClientJitHost({ root, stateDir, workspace: 'story', projectId: 'story', runtime });
  t.after(() => jit.close());
  const generations = () => jit.cache.counters('story').generations ?? 0;
  const status = () => jit.cache.status('story').workspaces[0];
  const operations = {
    async check({ value, expected }) {
      write(root, SCENARIO, scenario(value, expected));
      const hosted = server.state.hostedInterpretations;
      const before = generations();
      const result = await runCheck(runtime, jit, server.origin, root);
      return { route: result.route, state: result.state, execution_kinds: result.kinds,
        hosted_ai_calls_added: server.state.hostedInterpretations - hosted, generations_added: generations() - before,
        artifacts: status().artifacts };
    },
    async compile_wrong({ source }) {
      const other = makeRepo(scratch(t), { source });
      const wrong = await createClientJitHost({ root: other, stateDir, workspace: 'wrong', projectId: 'story', runtime, cache: jit.cache });
      const capture = captureRepository(other);
      const [row] = discoverOperations({ sources: capture.sources });
      const outcome = await wrong.inventory.compile(wrong.specFor(row, capture));
      return { status: outcome.status, artifacts: jit.cache.status('wrong').workspaces[0].artifacts };
    },
    async edit_contract({ text, value, expected }) {
      write(root, RULE, text);
      const capture = captureRepository(root);
      const [row] = discoverOperations({ sources: capture.sources });
      const fresh = operationTarget(runtime.protocol, row, capture.sources);
      const [old] = jit.cache.transact('story', state => Object.values(state.records).map(entry =>
        ({ ...entry.record, bytes: Buffer.from(state.blobs[entry.record.artifact_digest], 'base64') })));
      const refusal = await runtime.localHost.executeArtifact(old, { target: fresh, input: { value },
        deadline_at: new Date(Date.now() + 5000).toISOString() }, {}, jit.moduleHost,
      { now: Date.now, timeMs: 5000, outputBytes: 65536, memoryBytes: 1 << 26 });
      const after = await operations.check({ value, expected });
      return { stale_refusal: refusal.error?.code ?? refusal.status, ...after };
    },
    async execute({ source, value, time_ms }) {
      return execute(source.replace('def increment', 'def op'), { value }, {}, { timeMs: time_ms });
    },
    async restart_check(input) {
      jit.close();
      jit = await createClientJitHost({ root, stateDir, workspace: 'story', projectId: 'story', runtime });
      return operations.check(input);
    },
    // `node runtime-jit/bridge.mjs test` through the Runtime Client's own Check path.
    async hosted_loop() {
      const steps = await proveOptionA(runtime, scratch(t));
      return Object.fromEntries(steps.map(({ step, ok, ...details }) => [step, ok || JSON.stringify(details)]));
    },
  };
  const at = (value, path) => path.split('/').slice(1).reduce((item, key) => item?.[key], value);
  for (const step of fixture.steps) {
    const result = await operations[step.operation](step.input);
    for (const check of step.checks) {
      assert.equal(check.op, 'equals');
      assert.deepEqual(at(result, check.path), check.value, step.step_id + ' ' + check.path + ' ' + JSON.stringify(result));
    }
  }
  assert.deepEqual(new Set(fixture.steps.flatMap(step => step.checks.map(check => check.criterion_id))),
    new Set(fixture.criteria.map(item => item.id)));
});

test('loadRuntimeClient resolves the bundled package, honors PDD_PACKAGE_ROOT layouts, and fails closed on a bad override', { skip: needsRuntime }, async t => {
  const env = { PDD_RUNTIME_CLIENT_HOME: scratch(t) };
  const loaded = await loadRuntimeClient({ env });
  assert.ok(loaded, 'expected @promptdriven/runtime-client to resolve without PDD_RUNTIME_CLIENT_PATH');
  assert.equal(loaded.source, 'package');
  assert.match(String(loaded.version), /^2\.\d+\.\d+/);
  assert.equal(hasHostedCheckEntry(loaded), true);

  // Explicit PDD_RUNTIME_CLIENT_PATH always wins and stops looking when invalid.
  const emptyDir = scratch(t);
  assert.equal(await loadRuntimeClient({ env: { ...env, PDD_RUNTIME_CLIENT_PATH: emptyDir } }), null);
  const explicit = await loadRuntimeClient({ env: { ...env, PDD_RUNTIME_CLIENT_PATH: loaded.dir } });
  assert.equal(explicit?.source, 'env');
  assert.equal(explicit?.dir, loaded.dir);

  // Hoisted and nested PDD_PACKAGE_ROOT layouts both resolve cleanly.
  const sandbox = scratch(t);
  for (const [label, pkgRel, rcRel] of [
    ['hoisted', 'hoisted/node_modules/@promptdriven/pdd', 'hoisted/node_modules/@promptdriven/runtime-client'],
    ['nested', 'nested/@promptdriven/pdd', 'nested/@promptdriven/pdd/node_modules/@promptdriven/runtime-client'],
  ]) {
    const pkgDir = join(sandbox, pkgRel);
    const rcDir = join(sandbox, rcRel);
    mkdirSync(pkgDir, { recursive: true });
    mkdirSync(join(rcDir, '..'), { recursive: true });
    writeFileSync(join(pkgDir, 'package.json'), '{"name":"@promptdriven/pdd","version":"0.1.66"}\n');
    cpSync(loaded.dir, rcDir, { recursive: true });
    const viaPkgRoot = await loadRuntimeClient({ env: { ...env, PDD_PACKAGE_ROOT: pkgDir } });
    assert.ok(viaPkgRoot, label);
    assert.equal(viaPkgRoot.source, 'package', label);
    assert.equal(realpathSync(viaPkgRoot.dir), realpathSync(rcDir), label);
  }

  // hostedCheck reports hosted-check-unavailable when neither src/runtime-seam.mjs nor src/runtime/index.mjs exists.
  const noEntry = scratch(t);
  assert.equal(hasHostedCheckEntry({ dir: noEntry }), false);
  const unavailable = await hostedCheck(
    { runtime: { dir: noEntry }, config: {} },
    { root: noEntry, stories: [], env: {}, stateDir: noEntry, origin: 'http://127.0.0.1:1', token: 't', stderr: { write() {} } },
  );
  assert.equal(unavailable.error?.code, 'hosted-check-unavailable');
});

// ---------------------------------------------------------------------------
// Shared starting worlds ($seed + set) capture & expansion parity (#4273)
// ---------------------------------------------------------------------------

test('captureRepository and expandScenario resolve scenario-only $seed worlds, detect base-only digest changes, and preserve shared bases', t => {
  const root = scratch(t);
  // Intentionally NO Markdown link to contracts/world.json anywhere in the repo.
  write(root, 'prompts/sum.prompt.md', '# Sum\n\n### `sum`\n\nReturns world `a` plus world `b`.\n');
  write(root, 'user_stories/sum.md', '# Sum\n\nAs a clerk, I want to add world fields.\n\n## Acceptance criteria\n\n1. Returns world a plus world b.\n');

  const prepare = (baseWorld, scenarioDoc) => {
    if (baseWorld !== null) write(root, 'contracts/world.json', baseWorld);
    write(root, 'tests/sum.json', scenarioDoc);
    const capture = captureRepository(root);
    const files = new Map(capture.sources.map(({ path, bytes }) => [path, bytes]));
    const parsed = parseJson(files.get('tests/sum.json').toString('utf8'));
    const snapshotBefore = stringifyJson(parsed);
    const expanded = expandScenario(parsed, 'tests/sum.json', files);
    assert.equal(stringifyJson(parsed), snapshotBefore, 'expandScenario must not mutate caller JSON');
    const ops = discoverOperations({ sources: capture.sources });
    return { capture, files, expanded, ops };
  };

  const sharedScenario = {
    entry_path: 'prompts/sum.prompt.md',
    initial_world: { $seed: 'contracts/world.json', set: { '/b': 20 } },
    steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 21]] } }],
  };

  // 1. Shared base with scenario-only $seed + override on /b; inherited /a survives and base is preserved.
  const p1 = prepare({ a: 1, b: 2 }, sharedScenario);
  assert(p1.capture.sources.some(file => file.path === 'contracts/world.json'), 'scenario-only $seed must be captured');
  assert.deepEqual(p1.expanded.initial_world, { a: 1, b: 20 });
  assert.deepEqual(parseJson(readFileSync(join(root, 'contracts/world.json'), 'utf8')), { a: 1, b: 2 });
  assert.deepEqual(p1.ops[0].vectors, [{ input: {}, expected: 21, world: { a: 1, b: 20 }, world_fields: ['a', 'b'] }]);
  assert(!p1.ops[0].files.some(file => file.path === 'contracts/world.json'), 'scenario $seed never enters prompt generator closure');

  // 2. Base-only edit to the inherited field changes the capture digest and expanded world.
  const p2 = prepare({ a: 99, b: 2 }, sharedScenario);
  assert.notEqual(p2.capture.sha256, p1.capture.sha256, 'base-only change to inherited field must change capture digest');
  assert.deepEqual(p2.expanded.initial_world, { a: 99, b: 20 });
  assert.deepEqual(p2.ops[0].vectors[0].world, { a: 99, b: 20 });

  // 3. Override-only change also changes the capture digest and expanded world.
  const p3 = prepare({ a: 1, b: 2 }, {
    ...sharedScenario,
    initial_world: { $seed: 'contracts/world.json', set: { '/b': 30 } },
  });
  assert.notEqual(p3.capture.sha256, p1.capture.sha256, 'override-only change must change capture digest');
  assert.deepEqual(p3.expanded.initial_world, { a: 1, b: 30 });

  // 4 & 5. Inline controls agree and respond to inherited-field edits.
  const p4 = prepare(null, {
    entry_path: 'prompts/sum.prompt.md',
    initial_world: { a: 1, b: 20 },
    steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 21]] } }],
  });
  const p5 = prepare(null, {
    entry_path: 'prompts/sum.prompt.md',
    initial_world: { a: 99, b: 20 },
    steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 21]] } }],
  });
  assert.deepEqual(p4.expanded.initial_world, { a: 1, b: 20 });
  assert.deepEqual(p5.expanded.initial_world, { a: 99, b: 20 });
  assert.notEqual(p5.capture.sha256, p4.capture.sha256);

  // 6. Chained $seed, v1 schema_version, RFC 6901 escapes, array replacement, and exact BigInt integers.
  write(root, 'contracts/grand.json', '{"base": 9007199254740993, "arr": [10, 20], "a/b": {"c~d": 1}}\n');
  write(root, 'contracts/child.json', { $seed: 'contracts/grand.json', set: { '/arr/1': 25 } });
  const v1Doc = {
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/sum.md',
    criteria: [{ id: 'AC1', text: 'Returns world a plus world b.' }],
    initial_world: { $seed: 'contracts/child.json', set: { '/a~1b/c~0d': 7 } },
    steps: [{ step_id: 's1', entry_path: 'prompts/sum.prompt.md', operation: 'sum', input: {}, checks: [{ criterion_id: 'AC1', target: 'result', path: '', op: 'equals', value: 1 }] }],
  };
  const chained = prepare(null, v1Doc);
  assert(chained.capture.sources.some(file => file.path === 'contracts/grand.json'));
  assert(chained.capture.sources.some(file => file.path === 'contracts/child.json'));
  assert.deepEqual(chained.expanded.initial_world, { base: 9007199254740993n, arr: [10, 25], 'a/b': { 'c~d': 7 } });
  const grandBefore = chained.capture.sha256;
  write(root, 'contracts/grand.json', '{"base": 9007199254740995, "arr": [10, 20], "a/b": {"c~d": 1}}\n');
  assert.notEqual(captureRepository(root).sha256, grandBefore, 'transitive base-only change must change capture digest');
});

test('expandScenario matches Runtime Client expandSource across all five shared-world and inline preparations', { skip: needsRuntime }, async t => {
  const { expandSource } = await import(pathToFileURL(join(runtime.dir, 'src', 'runtime', 'contract-refs.mjs')).href);
  const root = scratch(t);
  write(root, 'prompts/sum.prompt.md', '# Sum\n\n### `sum`\n\nReturns world `a` plus world `b`.\n');
  write(root, 'user_stories/sum.md', '# Sum\n\nAs a clerk, I want to add world fields.\n\n## Acceptance criteria\n\n1. Returns world a plus world b.\n');

  const rcFiles = {
    stat({ path }) {
      try {
        const st = statSync(join(root, path));
        return { exists: true, is_symlink: false, size: st.size };
      } catch {
        return { exists: false, is_symlink: false, size: 0 };
      }
    },
    read({ path }) {
      return { content: readFileSync(join(root, path), 'utf8') };
    },
  };

  const cases = [
    ['shared-base', { a: 1, b: 2 }, { entry_path: 'prompts/sum.prompt.md', initial_world: { $seed: 'contracts/world.json', set: { '/b': 20 } }, steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 21]] } }] }],
    ['shared-inherited-changed', { a: 99, b: 2 }, { entry_path: 'prompts/sum.prompt.md', initial_world: { $seed: 'contracts/world.json', set: { '/b': 20 } }, steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 21]] } }] }],
    ['shared-override-changed', { a: 1, b: 2 }, { entry_path: 'prompts/sum.prompt.md', initial_world: { $seed: 'contracts/world.json', set: { '/b': 30 } }, steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 31]] } }] }],
    ['inline-control', null, { entry_path: 'prompts/sum.prompt.md', initial_world: { a: 1, b: 20 }, steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 21]] } }] }],
    ['inline-inherited-changed', null, { entry_path: 'prompts/sum.prompt.md', initial_world: { a: 99, b: 20 }, steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 21]] } }] }],
  ];

  const digests = {};
  for (const [label, baseWorld, doc] of cases) {
    if (baseWorld !== null) write(root, 'contracts/world.json', baseWorld);
    write(root, 'tests/sum.json', doc);
    const capture = captureRepository(root);
    digests[label] = capture.sha256;
    const files = new Map(capture.sources.map(({ path, bytes }) => [path, bytes]));
    const rawText = files.get('tests/sum.json').toString('utf8');
    const cliWorld = expandScenario(parseJson(rawText), 'tests/sum.json', files).initial_world;
    const rcWorld = parseJson(expandSource({ path: 'tests/sum.json', text: rawText, format: 'scenario' }, rcFiles).text).initial_world;
    assert.deepEqual(cliWorld, rcWorld, `CLI and Runtime Client must agree for ${label}`);
  }
  assert.notEqual(digests['shared-inherited-changed'], digests['shared-base']);
  assert.notEqual(digests['shared-override-changed'], digests['shared-base']);
  assert.notEqual(digests['inline-inherited-changed'], digests['inline-control']);
});

test('shared starting worlds fail explicitly on missing, unsafe, cyclic, symlinked, or unsupported references', t => {
  const root = scratch(t);
  const outside = scratch(t);
  write(outside, 'secret.json', { leaked: 1 });
  write(root, 'prompts/sum.prompt.md', '# Sum\n\n### `sum`\n\nReturns world `a`.\n');
  write(root, 'user_stories/sum.md', '# Sum\n\n## Acceptance criteria\n\n1. Returns world a.\n');

  const expectError = (initialWorld, expectedCode) => {
    write(root, 'tests/sum.json', {
      entry_path: 'prompts/sum.prompt.md',
      initial_world: initialWorld,
      steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 1]] } }],
    });
    const capture = captureRepository(root);
    const files = new Map(capture.sources.map(({ path, bytes }) => [path, bytes]));
    assert.throws(
      () => expandScenario(parseJson(files.get('tests/sum.json').toString('utf8')), 'tests/sum.json', files),
      error => error.code === expectedCode,
      `expected ${expectedCode} for ${JSON.stringify(initialWorld)}`,
    );
    const [row] = discoverOperations({ sources: capture.sources });
    assert.deepEqual(row.vectors, [], `must not derive vectors on ${expectedCode}`);
    assert.equal(row.declined_vectors?.[0]?.code, expectedCode);
  };

  // Missing file, traversal, fragment, non-JSON, invalid wrapper, unsupported directive.
  expectError({ $seed: 'contracts/missing.json' }, 'contract-missing');
  expectError({ $seed: '../outside.json' }, 'contract-unsafe');
  expectError({ $seed: '/etc/passwd.json' }, 'contract-unsafe');
  expectError({ $seed: 'contracts/world.json#/a' }, 'seed-invalid');
  expectError({ $seed: 'contracts/world.md' }, 'seed-invalid');
  expectError({ $seed: 'contracts/world.json', extra: 1 }, 'seed-invalid');
  expectError({ $ref: 'contracts/world.json' }, 'seed-unsupported');

  // Non-object initial_world is refused with seed-invalid.
  for (const badWorld of [null, [], 42, 'world']) {
    expectError(badWorld, 'seed-invalid');
  }

  // Nested unsupported directives in inline worlds, base files, or set values are refused with seed-unsupported.
  write(root, 'contracts/base.json', { a: 1, arr: [10] });
  write(root, 'contracts/nested-seed.json', { nested: { $seed: 'contracts/base.json' } });
  expectError({ nested: { $seed: 'contracts/base.json' } }, 'seed-unsupported');
  expectError({ nested: { $ref: 'contracts/base.json' } }, 'seed-unsupported');
  expectError({ items: [{ $contract: 'contracts/schema.md#A' }] }, 'seed-unsupported');
  expectError({ $simulation: 'contracts/sim.json' }, 'seed-unsupported');
  expectError({ $seed: 'contracts/base.json', set: { '/a': { $ref: 'contracts/base.json' } } }, 'seed-unsupported');
  expectError({ $seed: 'contracts/nested-seed.json' }, 'seed-unsupported');

  // Protected paths are rejected as contract-unsafe even if present on disk or in files.
  write(root, 'tests/auth.json', { token: 'secret' });
  write(root, 'secrets/world.json', { token: 'secret' });
  write(root, 'pdd-workspace.json', { allowed_paths: ['prompts/'] });
  for (const protectedPath of ['tests/auth.json', 'secrets/world.json', '.pdd/world.json', 'pdd-workspace.json', 'credentials.json']) {
    expectError({ $seed: protectedPath }, 'contract-unsafe');
    const preloaded = new Map([[protectedPath, Buffer.from('{"a":1}\n')]]);
    assert.throws(
      () => expandScenario({
        entry_path: 'prompts/sum.prompt.md',
        initial_world: { $seed: protectedPath },
        steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 1]] } }],
      }, 'tests/sum.json', preloaded),
      error => error.code === 'contract-unsafe',
      `preloaded protected path ${protectedPath} must fail with contract-unsafe`,
    );
  }
  rmSync(join(root, 'pdd-workspace.json'), { force: true });

  // Cycle in chained $seed terminates capture cleanly and fails expansion with contract-cycle.
  write(root, 'contracts/cycle-a.json', { $seed: 'contracts/cycle-b.json' });
  write(root, 'contracts/cycle-b.json', { $seed: 'contracts/cycle-a.json' });
  expectError({ $seed: 'contracts/cycle-a.json' }, 'contract-cycle');

  // Invalid set pointer (missing parent container, out-of-bounds array index, non-object root replacement)
  // and prototype-pollution guards.
  expectError({ $seed: 'contracts/base.json', set: { '/missing/x': 2 } }, 'seed-invalid');
  expectError({ $seed: 'contracts/base.json', set: { '/arr/5': 2 } }, 'seed-invalid');
  expectError({ $seed: 'contracts/base.json', set: { '': 123 } }, 'seed-invalid');
  expectError({ $seed: 'contracts/base.json', set: { '/__proto__/polluted': true } }, 'seed-invalid');
  expectError({ $seed: 'contracts/base.json', set: { '/constructor/prototype/polluted': true } }, 'seed-invalid');
  assert.equal(({}).polluted, undefined);

  // Setting /__proto__ directly defines an own property without mutating Object.prototype.
  write(root, 'tests/sum.json', {
    entry_path: 'prompts/sum.prompt.md',
    initial_world: { $seed: 'contracts/base.json', set: { '/__proto__': { safe: 1 } } },
    steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 1]] } }],
  });
  const protoCapture = captureRepository(root);
  const protoFiles = new Map(protoCapture.sources.map(({ path, bytes }) => [path, bytes]));
  const protoWorld = expandScenario(parseJson(protoFiles.get('tests/sum.json').toString('utf8')), 'tests/sum.json', protoFiles).initial_world;
  assert.equal(({}).safe, undefined);
  assert.equal(Object.getPrototypeOf(protoWorld), Object.prototype);
  assert.equal(Object.hasOwn(protoWorld, '__proto__'), true);
  assert.deepEqual(protoWorld['__proto__'], { safe: 1 });

  // A shared starting world JSON containing a "steps" array is never misclassified as a Story scenario.
  write(root, 'contracts/world-with-steps.json', { a: 1, steps: [{ id: 'workflow-1', label: 'draft' }] });
  write(root, 'tests/sum.json', {
    entry_path: 'prompts/sum.prompt.md',
    initial_world: { $seed: 'contracts/world-with-steps.json', set: { '/a': 5 } },
    steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 5]] } }],
  });
  const stepsWorldCapture = captureRepository(root);
  assert.deepEqual(stepsWorldCapture.stories, [{ story_path: 'user_stories/sum.md', tests: ['tests/sum.json'] }]);
  const stepsWorldFiles = new Map(stepsWorldCapture.sources.map(({ path, bytes }) => [path, bytes]));
  assert.deepEqual(
    expandScenario(parseJson(stepsWorldFiles.get('tests/sum.json').toString('utf8')), 'tests/sum.json', stepsWorldFiles).initial_world,
    { a: 5, steps: [{ id: 'workflow-1', label: 'draft' }] },
  );

  // Symlinked $seed leaf and symlinked ancestor directory report contract-unsafe under !policy.configured.
  mkdirSync(join(root, 'contracts'), { recursive: true });
  symlinkSync(join(outside, 'secret.json'), join(root, 'contracts/link.json'));
  symlinkSync(outside, join(root, 'linked-dir'));
  for (const symlinkSeed of ['contracts/link.json', 'linked-dir/secret.json']) {
    write(root, 'tests/sum.json', {
      entry_path: 'prompts/sum.prompt.md',
      initial_world: { $seed: symlinkSeed },
      steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 1]] } }],
    });
    assert.throws(
      () => captureRepository(root),
      error => error.code === 'contract-unsafe',
      `symlink $seed ${symlinkSeed} must fail with contract-unsafe`,
    );
  }

  // Upload scope in pdd.json blocks unallowlisted $seed files and fails closed on allowlisted symlinks.
  const scoped = scratch(t);
  write(scoped, 'pdd.json', {
    runtime: {
      root: 'runtime',
      upload_allowlist: ['runtime/prompts/**', 'runtime/user_stories/**', 'runtime/tests/**', 'runtime/contracts/**'],
    },
  });
  write(scoped, 'contracts/private-world.json', { a: 1 });
  write(scoped, 'runtime/prompts/sum.prompt.md', '# Sum\n\n### `sum`\n\nReturns world `a`.\n');
  write(scoped, 'runtime/user_stories/sum.md', '# Sum\n\n## Acceptance criteria\n\n1. Returns world a.\n');
  write(scoped, 'runtime/tests/sum.json', {
    entry_path: 'runtime/prompts/sum.prompt.md',
    initial_world: { $seed: 'contracts/private-world.json' },
    steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 1]] } }],
  });
  const scopedCapture = captureRepository(scoped);
  assert(!scopedCapture.sources.some(file => file.path === 'contracts/private-world.json'));
  const scopedFiles = new Map(scopedCapture.sources.map(({ path, bytes }) => [path, bytes]));
  assert.throws(
    () => expandScenario(parseJson(scopedFiles.get('runtime/tests/sum.json').toString('utf8')), 'runtime/tests/sum.json', scopedFiles),
    error => error.code === 'contract-missing',
  );

  // Allowlisted symlink $seed fails closed with runtime-upload-symlink under pdd.json policy.
  mkdirSync(join(scoped, 'runtime/contracts'), { recursive: true });
  symlinkSync(join(outside, 'secret.json'), join(scoped, 'runtime/contracts/link.json'));
  write(scoped, 'runtime/tests/sum.json', {
    entry_path: 'runtime/prompts/sum.prompt.md',
    initial_world: { $seed: 'runtime/contracts/link.json' },
    steps: [{ id: 's1', op: 'sum', input: {}, checks: { 1: [['result', '', '=', 1]] } }],
  });
  assert.throws(
    () => captureRepository(scoped),
    error => error.code === 'runtime-upload-symlink',
  );
});

test('bridge offline compile and test resolve shared starting worlds and report explicit error when missing', { skip: needsRuntime }, async t => {
  const root = scratch(t);
  write(root, 'prompts/add_world.prompt.md', [
    '# Add world',
    '',
    '```sim-ast add_world',
    'def add_world(inp):',
    '    return world_get("a") + world_get("b")',
    '```',
  ].join('\n') + '\n');
  write(root, 'user_stories/add_world.md', '# Add world\n\n## Acceptance criteria\n\n1. Returns world a plus world b.\n');
  write(root, 'contracts/world.json', { a: 1, b: 2 });
  write(root, 'tests/add_world.json', {
    entry_path: 'prompts/add_world.prompt.md',
    initial_world: { $seed: 'contracts/world.json', set: { '/b': 20 } },
    steps: [{ id: 's1', op: 'add_world', input: {}, checks: { 1: [['result', '', '=', 21]] } }],
  });
  const env = { ...process.env, PDD_STATE_DIR: scratch(t), PDD_JIT_WORKSPACE: root };
  const compiled = await bridgeIn(root, env, 'compile');
  assert.deepEqual([compiled.code, compiled.json.results[0].status], [0, 'ready']);
  const tested = await bridgeIn(root, env, 'test', '--offline');
  assert.deepEqual([tested.code, tested.json.rows[0].state, tested.json.rows[0].steps[0].execution_kind], [0, 'passed', 'local-jit']);

  // Changing ONLY the inherited field in the shared base makes the check fail (proving the artifact sees 99 + 20 != 21).
  write(root, 'contracts/world.json', { a: 99, b: 2 });
  const afterBaseEdit = await bridgeIn(root, env, 'test', '--offline');
  assert.equal(afterBaseEdit.code, 3, 'revalidation against updated shared base must fail closed');
  assert.equal(afterBaseEdit.json.rows[0].reason, 'no-local-artifact');

  // A missing $seed reference reports an explicit error in both JSON and human output.
  write(root, 'tests/add_world.json', {
    entry_path: 'prompts/add_world.prompt.md',
    initial_world: { $seed: 'contracts/missing-world.json', set: { '/b': 20 } },
    steps: [{ id: 's1', op: 'add_world', input: {}, checks: { 1: [['result', '', '=', 21]] } }],
  });
  const result = await bridgeIn(root, env, 'test', '--offline');
  assert.equal(result.code, 3);
  assert.equal(result.json.rows[0].state, 'not_run');
  assert.equal(result.json.rows[0].reason, 'unsupported-scenario');
  assert.equal(result.json.rows[0].error?.code, 'contract-missing');

  let humanOut = '';
  let humanCode = 0;
  try {
    const res = await run(process.execPath, [BRIDGE, 'test', '--offline'], { cwd: root, env });
    humanOut = res.stdout;
  } catch (error) {
    humanCode = error.code;
    humanOut = error.stdout ?? '';
  }
  assert.equal(humanCode, 3);
  assert.match(humanOut, /unsupported-scenario:.*missing file contracts\/missing-world\.json/);
});

// ---------------------------------------------------------------------------
// Compact named step inputs (from / patch / set) parity & vector derivation (#4274)
// ---------------------------------------------------------------------------

test('expandScenario and discoverOperations preserve named step inputs with from -> patch -> set precedence across all five variants', t => {
  const root = scratch(t);
  write(root, 'prompts/sum.prompt.md', '# Sum\n\n### `sum`\n\nReturns `a + b`.\n');
  write(root, 'user_stories/sum.md', '# Sum\n\nAs a clerk, I want to add two numbers.\n\n## Acceptance criteria\n\n1. **sum-result** Returns a plus b.\n');

  const variants = [
    ['from-only', {
      entry_path: 'prompts/sum.prompt.md',
      seeds: { base: { a: 10, b: 20 } },
      initial_world: {},
      steps: [{ id: 's1', op: 'sum', from: 'base', checks: { 'sum-result': [['result', '', '=', 30]] } }],
    }, { a: 10, b: 20 }, 30],
    ['from-patch', {
      entry_path: 'prompts/sum.prompt.md',
      seeds: { base: { a: 10, b: 20 } },
      initial_world: {},
      steps: [{ id: 's1', op: 'sum', from: 'base', patch: { b: 25 }, checks: { 'sum-result': [['result', '', '=', 35]] } }],
    }, { a: 10, b: 25 }, 35],
    ['from-patch-set', {
      entry_path: 'prompts/sum.prompt.md',
      seeds: { base: { a: 10, b: 20 } },
      initial_world: {},
      steps: [{ id: 's1', op: 'sum', from: 'base', patch: { b: 25 }, set: { '/b': 40 }, checks: { 'sum-result': [['result', '', '=', 50]] } }],
    }, { a: 10, b: 40 }, 50],
    ['direct-control-1', {
      entry_path: 'prompts/sum.prompt.md',
      initial_world: {},
      steps: [{ id: 's1', op: 'sum', input: { a: 10, b: 20 }, checks: { 'sum-result': [['result', '', '=', 30]] } }],
    }, { a: 10, b: 20 }, 30],
    ['direct-control-2', {
      entry_path: 'prompts/sum.prompt.md',
      initial_world: {},
      steps: [{ id: 's1', op: 'sum', input: { a: 10, b: 40 }, checks: { 'sum-result': [['result', '', '=', 50]] } }],
    }, { a: 10, b: 40 }, 50],
  ];

  for (const [label, doc, expectedInput, expectedResult] of variants) {
    write(root, 'tests/sum.json', doc);
    const capture = captureRepository(root);
    const files = new Map(capture.sources.map(({ path, bytes }) => [path, bytes]));
    const parsed = parseJson(files.get('tests/sum.json').toString('utf8'));
    const before = stringifyJson(parsed);
    const expanded = expandScenario(parsed, 'tests/sum.json', files);
    assert.equal(stringifyJson(parsed), before, `expandScenario must not mutate ${label}`);
    assert.deepEqual(expanded.steps[0].input, expectedInput, `${label} prepared step input`);
    assert.equal(expanded.steps[0].checks[0].criterion_id, 'AC1', `${label} named criterion binding`);
    const [row] = discoverOperations({ sources: capture.sources });
    assert.equal(row.vector_source, 'stories', label);
    assert.deepEqual(row.vectors, [{ input: expectedInput, expected: expectedResult }], `${label} derived validation vector`);
  }
});

test('named step inputs match compact compiler semantics for merge-patch null deletion, pointer escapes, seed chaining, BigInt, and v1 docs', t => {
  const root = scratch(t);
  write(root, 'prompts/sum.prompt.md', '# Sum\n\n### `sum`\n\nHandles structured inputs.\n');
  write(root, 'user_stories/sum.md', '# Sum\n\n## Acceptance criteria\n\n1. Handles structured inputs.\n');

  write(root, 'tests/sum.json', stringifyJson({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/sum.md',
    criteria: [{ id: 'AC1', text: 'Handles structured inputs.' }],
    seeds: {
      root: { big: 9007199254740993n, keep: 1, dropMe: 2, arr: [10, 20], 'a/b': { 'c~d': 3 } },
      derived: { $use: 'root', patch: { dropMe: null, nested: { kept: 1, gone: null } }, set: { '/arr/1': 25 } },
    },
    initial_world: {},
    steps: [
      {
        id: 's1',
        entry_path: 'prompts/sum.prompt.md',
        op: 'sum',
        from: '$seed.derived',
        patch: { keep: 7, nullable: null },
        set: { '/nullable': null, '/arr/-': 30, '/a~1b/c~0d': 9, '/deep/newKey': 'ok' },
        checks: { 1: [['result', '', '=', 1]] },
      },
      {
        id: 's2',
        entry_path: 'prompts/sum.prompt.md',
        op: 'sum',
        from: 'step:s1',
        set: { '/keep': 8 },
        checks: { 1: [['result', '', '=', 2]] },
      },
      {
        id: 's3',
        entry_path: 'prompts/sum.prompt.md',
        op: 'sum',
        from: 'root',
        checks: { 1: [['result', '', '=', 3]] },
      },
    ],
  }, 2) + '\n');

  const capture = captureRepository(root);
  const files = new Map(capture.sources.map(({ path, bytes }) => [path, bytes]));
  const expanded = expandScenario(parseJson(files.get('tests/sum.json').toString('utf8')), 'tests/sum.json', files);

  const expectedS1 = {
    big: 9007199254740993n,
    keep: 7,
    arr: [10, 25, 30],
    'a/b': { 'c~d': 9 },
    nested: { kept: 1 },
    nullable: null,
    deep: { newKey: 'ok' },
  };
  const expectedS2 = { ...expectedS1, keep: 8 };
  const expectedS3 = { big: 9007199254740993n, keep: 1, dropMe: 2, arr: [10, 20], 'a/b': { 'c~d': 3 } };

  assert.deepEqual(expanded.steps.map(step => step.input), [expectedS1, expectedS2, expectedS3]);
  const [row] = discoverOperations({ sources: capture.sources });
  assert.deepEqual(row.vectors, [
    { input: expectedS1, expected: 1 },
    { input: expectedS2, expected: 2 },
    { input: expectedS3, expected: 3 },
  ]);
});

test('unsupported or unresolvable step input forms are refused and decline vector derivation with explicit reasons', t => {
  const root = scratch(t);
  write(root, 'prompts/sum.prompt.md', '# Sum\n\n### `sum`\n\nReturns `a + b`.\n');
  write(root, 'user_stories/sum.md', '# Sum\n\n## Acceptance criteria\n\n1. Returns a plus b.\n');

  const expectExpandRefusal = (doc, expectedCode) => {
    write(root, 'tests/sum.json', doc);
    const capture = captureRepository(root);
    const files = new Map(capture.sources.map(({ path, bytes }) => [path, bytes]));
    assert.throws(
      () => expandScenario(parseJson(files.get('tests/sum.json').toString('utf8')), 'tests/sum.json', files),
      error => error.code === expectedCode,
      `expected ${expectedCode}`,
    );
    const [row] = discoverOperations({ sources: capture.sources });
    assert.deepEqual(row.vectors, [], `must decline vector derivation on ${expectedCode}`);
    assert.equal(row.vector_source, null);
    assert.equal(row.declined_vectors?.[0]?.code, expectedCode);
    assert.ok(row.declined_vectors?.[0]?.reason);
  };

  // Unknown seed in from.
  expectExpandRefusal({
    entry_path: 'prompts/sum.prompt.md',
    seeds: { base: { a: 1, b: 2 } },
    steps: [{ id: 's1', op: 'sum', from: 'missing', checks: { 1: [['result', '', '=', 3]] } }],
  }, 'invalid-seed');

  // Conflicting from + input.
  expectExpandRefusal({
    entry_path: 'prompts/sum.prompt.md',
    seeds: { base: { a: 1, b: 2 } },
    steps: [{ id: 's1', op: 'sum', from: 'base', input: { a: 1 }, checks: { 1: [['result', '', '=', 3]] } }],
  }, 'invalid-step');

  // Unknown step input modifier key (must not silently fall back to {}).
  expectExpandRefusal({
    entry_path: 'prompts/sum.prompt.md',
    seeds: { base: { a: 1, b: 2 } },
    steps: [{ id: 's1', op: 'sum', input_from: 'base', checks: { 1: [['result', '', '=', 3]] } }],
  }, 'invalid-step');

  // Cyclic seeds.
  expectExpandRefusal({
    entry_path: 'prompts/sum.prompt.md',
    seeds: { a: { $use: 'b' }, b: { $use: 'a' } },
    steps: [{ id: 's1', op: 'sum', from: 'a', checks: { 1: [['result', '', '=', 3]] } }],
  }, 'seed-cycle');

  // Invalid set pointer (missing leading slash, bad escape, out-of-bounds array index).
  expectExpandRefusal({
    entry_path: 'prompts/sum.prompt.md',
    seeds: { base: { a: 1, arr: [1] } },
    steps: [{ id: 's1', op: 'sum', from: 'base', set: { b: 2 }, checks: { 1: [['result', '', '=', 3]] } }],
  }, 'invalid-seed');
  expectExpandRefusal({
    entry_path: 'prompts/sum.prompt.md',
    seeds: { base: { a: 1, arr: [1] } },
    steps: [{ id: 's1', op: 'sum', from: 'base', set: { '/arr/9': 2 }, checks: { 1: [['result', '', '=', 3]] } }],
  }, 'invalid-seed');

  // Step input with unresolved $ reference declines vector derivation with explicit reason.
  write(root, 'tests/sum.json', {
    entry_path: 'prompts/sum.prompt.md',
    initial_world: {},
    steps: [{ id: 's1', op: 'sum', input: { a: { $step: 'prev#/a' }, b: 2 }, checks: { 1: [['result', '', '=', 3]] } }],
  });
  let [row] = discoverOperations({ sources: captureRepository(root).sources });
  assert.deepEqual(row.vectors, []);
  assert.equal(row.declined_vectors?.[0]?.code, 'unresolved-input-reference');

  // Non-object resolved step input declines vector derivation with explicit reason.
  write(root, 'tests/sum.json', {
    entry_path: 'prompts/sum.prompt.md',
    seeds: { scalar: 42 },
    initial_world: {},
    steps: [{ id: 's1', op: 'sum', from: 'scalar', checks: { 1: [['result', '', '=', 42]] } }],
  });
  [row] = discoverOperations({ sources: captureRepository(root).sources });
  assert.deepEqual(row.vectors, []);
  assert.equal(row.declined_vectors?.[0]?.code, 'non-object-input');
});

test('bridge offline compile and test validate and run named step input scenarios without empty-input drift', { skip: needsRuntime }, async t => {
  const root = scratch(t);
  write(root, 'prompts/add_pair.prompt.md', [
    '# Add pair',
    '',
    '```sim-ast add_pair',
    'def add_pair(inp):',
    '    return inp["a"] + inp["b"]',
    '```',
  ].join('\n') + '\n');
  write(root, 'user_stories/add_pair.md', '# Add pair\n\nAs a clerk, I want to add two numbers.\n\n## Acceptance criteria\n\n1. **sum-result** Returns a plus b.\n');
  write(root, 'tests/add_pair.json', {
    entry_path: 'prompts/add_pair.prompt.md',
    seeds: { base: { a: 10, b: 20 } },
    initial_world: {},
    steps: [{
      id: 's1',
      op: 'add_pair',
      from: 'base',
      patch: { b: 25 },
      set: { '/b': 40 },
      checks: { 'sum-result': [['result', '', '=', 50]] },
    }],
  });
  const env = { ...process.env, PDD_STATE_DIR: scratch(t), PDD_JIT_WORKSPACE: root };
  const compiled = await bridgeIn(root, env, 'compile');
  assert.deepEqual([compiled.code, compiled.json.results[0].status], [0, 'ready']);
  const tested = await bridgeIn(root, env, 'test', '--offline');
  assert.deepEqual([tested.code, tested.json.rows[0].state, tested.json.rows[0].steps[0].execution_kind], [0, 'passed', 'local-jit']);

  // A broken artifact that only works for empty input {} is rejected against the resolved { a: 10, b: 40 } vector.
  const wrongRoot = scratch(t);
  write(wrongRoot, 'prompts/add_pair.prompt.md', [
    '# Add pair',
    '',
    '```sim-ast add_pair',
    'def add_pair(inp):',
    '    return 50 if inp == {} else 0',
    '```',
  ].join('\n') + '\n');
  write(wrongRoot, 'user_stories/add_pair.md', '# Add pair\n\n## Acceptance criteria\n\n1. **sum-result** Returns a plus b.\n');
  write(wrongRoot, 'tests/add_pair.json', {
    entry_path: 'prompts/add_pair.prompt.md',
    seeds: { base: { a: 10, b: 20 } },
    initial_world: {},
    steps: [{
      id: 's1',
      op: 'add_pair',
      from: 'base',
      patch: { b: 25 },
      set: { '/b': 40 },
      checks: { 'sum-result': [['result', '', '=', 50]] },
    }],
  });
  const wrongEnv = { ...process.env, PDD_STATE_DIR: scratch(t), PDD_JIT_WORKSPACE: wrongRoot };
  const rejected = await bridgeIn(wrongRoot, wrongEnv, 'compile');
  assert.deepEqual([rejected.code, rejected.json.results[0].status, rejected.json.results[0].error?.code], [1, 'rejected', 'vector-mismatch']);

  // An unknown seed fails offline test explicitly instead of running with {}.
  write(root, 'tests/add_pair.json', {
    entry_path: 'prompts/add_pair.prompt.md',
    seeds: { base: { a: 10, b: 20 } },
    initial_world: {},
    steps: [{ id: 's1', op: 'add_pair', from: 'missing', checks: { 'sum-result': [['result', '', '=', 50]] } }],
  });
  const bad = await bridgeIn(root, env, 'test', '--offline');
  assert.equal(bad.code, 3);
  assert.equal(bad.json.rows[0].state, 'not_run');
  assert.equal(bad.json.rows[0].reason, 'unsupported-scenario');
  assert.equal(bad.json.rows[0].error?.code, 'invalid-seed');
});


test('issue #4285: compiler model, effort, provenance, cache reuse, strict mode, and blind boundary', { skip: needsRuntime }, async t => {
  const { evaluateCompilerReceipt, parseProviderMetadata, sanitizeCompilerToken } = await import('../runtime-jit/module-host.mjs');
  const { runBridge } = await import('../runtime-jit/bridge.mjs');

  // Helper: controlled provider binary that logs every invocation (proving exact args and 0 extra model calls)
  // and emits controlled stdout/stderr metadata.
  function installControlledProvider(binDir, name, callLog, cfg) {
    const file = join(binDir, name);
    const script = [
      '#!' + process.execPath,
      "const fs = require('node:fs');",
      "let prompt = '';",
      "process.stdin.on('data', d => { prompt += d; });",
      "process.stdin.on('end', () => {",
      `  const cfg = ${JSON.stringify(cfg)};`,
      `  fs.appendFileSync(${JSON.stringify(callLog)}, JSON.stringify({ name: ${JSON.stringify(name)}, args: process.argv.slice(2), stdin: prompt }) + '\\n');`,
      "  if (cfg.stderr) process.stderr.write(cfg.stderr);",
      "  if (cfg.stdout !== undefined) process.stdout.write(typeof cfg.stdout === 'string' ? cfg.stdout : JSON.stringify(cfg.stdout));",
      "  if (cfg.exit !== undefined && cfg.exit !== 0) { process.exitCode = cfg.exit; return; }",
      '});',
    ].join('\n');
    writeFileSync(file, script);
    chmodSync(file, 0o755);
  }

  const goodArtifact = {
    schema_version: SIM_AST_ABI,
    vm_version: '1',
    classification: 'compilable',
    operations: { increment: { mode: 'ast', entry_fn: 'increment' } },
    python_source: 'def increment(inp):\n    return inp["value"] + 1\n',
  };
  const badArtifact = {
    schema_version: SIM_AST_ABI,
    vm_version: '1',
    classification: 'compilable',
    operations: { increment: { mode: 'ast', entry_fn: 'increment' } },
    python_source: 'def increment(inp):\n    return 999\n',
  };

  function makePlainRepo(dir) {
    makeRepo(dir);
    // Plain prose prompt (no sim-ast fence) so local provider runs.
    writeFileSync(
      join(dir, 'prompts/increment.prompt.md'),
      '# Increment\n\nReturn the supplied value plus one.\n\n## Dependencies\n\n- [Increment rule](../contracts/increment.md).\n',
    );
    return dir;
  }

  async function runCompile(repo, stateDir, binDir, extraArgs) {
    let out = '';
    let err = '';
    const code = await runBridge(
      ['compile', '--root', repo, '--state-dir', stateDir, ...extraArgs, '--json'],
      {
        env: { ...process.env, PATH: binDir + ':' + process.env.PATH },
        stdout: { write: chunk => { out += chunk; } },
        stderr: { write: chunk => { err += chunk; } },
      },
    );
    return { code, json: out.trim() ? JSON.parse(out.trim()) : null, err, rawOut: out };
  }

  const readCalls = log => {
    try { return readFileSync(log, 'utf8').trim().split('\n').filter(Boolean).map(l => JSON.parse(l)); }
    catch { return []; }
  };

  // 1. Inherited defaults (codex): no --model/--effort passed; single model call; metadata observed from stderr.
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, {
      stderr: 'OpenAI Codex\nmodel: gpt-5.3-codex\nreasoning effort: medium\nsession id: sess_secret_999\npath: /home/private/secret.txt\n',
      stdout: goodArtifact,
    });
    const res = await runCompile(repo, state, bin, ['--provider', 'codex']);
    assert.equal(res.code, 0, res.err);
    assert.equal(readCalls(log).length, 1, 'must make exactly one provider call (zero extra probe calls)');
    assert.deepEqual(readCalls(log)[0].args, ['exec', '--skip-git-repo-check', '--sandbox', 'read-only', '-']);
    const c = res.json.results[0].compiler;
    assert.equal(c.outcome, 'generated');
    assert.equal(c.provider, 'codex');
    assert.equal(c.requested_model, null);
    assert.equal(c.requested_effort, null);
    assert.equal(c.observed_model, 'gpt-5.3-codex');
    assert.equal(c.observed_effort, 'medium');
    assert.equal(c.verified, true);
    assert.equal(c.mismatch, false);
    // Blind boundary: no session ID, path, prompt prose, or vector expected value in receipt.
    assert.doesNotMatch(res.rawOut, /sess_secret_999|\/home\/private|Return the supplied value/);
    assert.doesNotMatch(JSON.stringify(res.json.results), /\b42\b/);
  }

  // 2. Explicit matching model + effort + strict mode (codex) AND cache reuse provenance separation!
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, {
      stderr: 'model: gpt-5.4\nreasoning effort: high\n',
      stdout: goodArtifact,
    });

    // Run 1: explicit matching compile with --strict-compiler
    const r1 = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--effort', 'high', '--strict-compiler']);
    assert.equal(r1.code, 0, r1.err);
    assert.equal(readCalls(log).length, 1);
    assert.deepEqual(readCalls(log)[0].args, [
      'exec', '--skip-git-repo-check', '--sandbox', 'read-only',
      '--model', 'gpt-5.4', '-c', 'model_reasoning_effort="high"', '-',
    ]);
    assert.equal(r1.json.results[0].compiler.outcome, 'generated');
    assert.equal(r1.json.results[0].compiler.verified, true);

    // Run 2: cache hit with DIFFERENT caller requested model/effort in ordinary mode -> 0 extra calls,
    // distinguishes caller request from cached artifact provenance!
    const r2 = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4-mini', '--effort', 'low']);
    assert.equal(r2.code, 0, r2.err);
    assert.equal(readCalls(log).length, 1, 'cache hit must make 0 additional provider calls');
    const c2 = r2.json.results[0].compiler;
    assert.equal(c2.outcome, 'reused');
    assert.equal(c2.requested_model, 'gpt-5.4-mini');
    assert.equal(c2.requested_effort, 'low');
    assert.equal(c2.observed_model, 'gpt-5.4');
    assert.equal(c2.observed_effort, 'high');
    assert.equal(c2.provenance.requested_model, 'gpt-5.4');
    assert.equal(c2.provenance.observed_model, 'gpt-5.4');
    assert.equal(c2.mismatch, true);
    assert.equal(c2.verified, false);

    // Run 3: cache hit with DIFFERENT caller settings under --strict-compiler -> rejected (0 extra calls)
    const r3 = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4-mini', '--effort', 'low', '--strict-compiler']);
    assert.equal(r3.code, 1);
    assert.equal(readCalls(log).length, 1);
    assert.equal(r3.json.ok, false);
    assert.equal(r3.json.results[0].status, 'rejected');
    assert.equal(r3.json.results[0].compiler.outcome, 'reused');
    assert.equal(r3.json.results[0].error.code, 'compiler_mismatch');

    // Run 4: cache hit with MATCHING caller settings under --strict-compiler -> accepted (0 extra calls)
    const r4 = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--effort', 'high', '--strict-compiler']);
    assert.equal(r4.code, 0, r4.err);
    assert.equal(readCalls(log).length, 1);
    assert.equal(r4.json.results[0].compiler.outcome, 'reused');
    assert.equal(r4.json.results[0].compiler.verified, true);
  }

  // 3. Claude `--output-format json` envelope extracts modelUsage without leaking session_id/account/paths.
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'claude', log, {
      stdout: {
        type: 'result',
        subtype: 'success',
        session_id: 'claude_sess_private_xyz',
        result: JSON.stringify(goodArtifact),
        modelUsage: { 'claude-sonnet-4-6': { inputTokens: 100, outputTokens: 50 } },
      },
    });
    const res = await runCompile(repo, state, bin, ['--provider', 'claude', '--model', 'claude-sonnet-4-6', '--strict-compiler']);
    assert.equal(res.code, 0, res.err);
    assert.equal(readCalls(log).length, 1);
    assert.deepEqual(readCalls(log)[0].args, ['-p', '--model', 'claude-sonnet-4-6', '--output-format', 'json']);
    assert.equal(res.json.results[0].compiler.observed_model, 'claude-sonnet-4-6');
    assert.equal(res.json.results[0].compiler.observed_effort, 'unknown');
    assert.equal(res.json.results[0].compiler.verified, true);
    assert.doesNotMatch(res.rawOut, /claude_sess_private_xyz/);
  }

  // 4. Unsupported settings (builtin + --model, invalid effort, and provider-rejected model).
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, {
      exit: 1,
      stderr: 'Error: unsupported model "gpt-nonexistent"\n',
      stdout: '',
    });

    const rBuiltin = await runCompile(repo, state, bin, ['--provider', 'builtin', '--model', 'gpt-5.4']);
    assert.equal(rBuiltin.code, 1);
    assert.equal(rBuiltin.json.results[0].status, 'unsupported');
    assert.equal(rBuiltin.json.results[0].compiler.outcome, 'unsupported');

    const rBadEffort = await runCompile(repo, state, bin, ['--provider', 'codex', '--effort', 'turbo']);
    assert.equal(rBadEffort.code, 1);
    assert.equal(readCalls(log).length, 0, 'invalid effort rejected before spawning provider');
    assert.equal(rBadEffort.json.results[0].status, 'unsupported');
    assert.equal(rBadEffort.json.results[0].compiler.outcome, 'unsupported');

    const rProvUnsup = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-nonexistent']);
    assert.equal(rProvUnsup.code, 1);
    assert.equal(readCalls(log).length, 1);
    assert.equal(rProvUnsup.json.results[0].status, 'unsupported');
    assert.equal(rProvUnsup.json.results[0].compiler.outcome, 'unsupported');
  }

  // 5. Mismatch and missing metadata: strict mode rejects BEFORE caching; ordinary mode accepts & reports honestly.
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, {
      stderr: 'model: gpt-5.3-codex\nreasoning effort: high\n',
      stdout: goodArtifact,
    });

    // Strict mismatch -> rejected, NOTHING stored in cache!
    const rStrictMismatch = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--effort', 'high', '--strict-compiler']);
    assert.equal(rStrictMismatch.code, 1);
    assert.equal(rStrictMismatch.json.results[0].status, 'rejected');
    assert.equal(rStrictMismatch.json.results[0].compiler.mismatch, true);
    assert.equal(rStrictMismatch.json.results[0].compiler.observed_model, 'gpt-5.3-codex');
    assert.equal(rStrictMismatch.json.results[0].error.code, 'compiler_mismatch');

    // Ordinary mismatch -> accepted, honestly flags mismatch=true and verified=false.
    const rOrdMismatch = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--effort', 'high']);
    assert.equal(rOrdMismatch.code, 0);
    assert.equal(rOrdMismatch.json.results[0].status, 'ready');
    assert.equal(rOrdMismatch.json.results[0].compiler.outcome, 'generated');
    assert.equal(rOrdMismatch.json.results[0].compiler.mismatch, true);
    assert.equal(rOrdMismatch.json.results[0].compiler.verified, false);
  }

  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, { stderr: '', stdout: goodArtifact });

    // Strict missing metadata -> rejected BEFORE caching!
    const rStrictMissing = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--strict-compiler']);
    assert.equal(rStrictMissing.code, 1);
    assert.equal(rStrictMissing.json.results[0].status, 'rejected');
    assert.equal(rStrictMissing.json.results[0].compiler.observed_model, 'unknown');
    assert.equal(rStrictMissing.json.results[0].compiler.observed_effort, 'unknown');
    assert.equal(rStrictMissing.json.results[0].error.code, 'compiler_unverified');

    // Ordinary missing metadata -> accepted with observed_model="unknown" (never fabricated from requested_model!)
    const rOrdMissing = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4']);
    assert.equal(rOrdMissing.code, 0);
    assert.equal(rOrdMissing.json.results[0].status, 'ready');
    assert.equal(rOrdMissing.json.results[0].compiler.requested_model, 'gpt-5.4');
    assert.equal(rOrdMissing.json.results[0].compiler.observed_model, 'unknown');
    assert.equal(rOrdMissing.json.results[0].compiler.verified, false);
    assert.equal(rOrdMissing.json.results[0].compiler.mismatch, false);
  }

  // 6. Rejected compile (vector mismatch after generation) still reports compiler outcome="failed" + observed metadata.
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, {
      stderr: 'model: gpt-5.4\nreasoning effort: high\n',
      stdout: badArtifact,
    });
    const rRejected = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--effort', 'high']);
    assert.equal(rRejected.code, 1);
    assert.equal(rRejected.json.results[0].status, 'rejected');
    assert.equal(rRejected.json.results[0].compiler.outcome, 'failed');
    assert.equal(rRejected.json.results[0].compiler.observed_model, 'gpt-5.4');
    assert.equal(rRejected.json.results[0].compiler.observed_effort, 'high');
    assert.equal(rRejected.json.results[0].error.code, 'vector-mismatch');
  }

  // 7. Token sanitizer & provider-specific independent observation (header-bounded, unambiguous).
  assert.equal(sanitizeCompilerToken('sk-secret-123'), 'unknown');
  assert.equal(sanitizeCompilerToken('/home/ubuntu/model'), 'unknown');
  assert.equal(sanitizeCompilerToken('models/../etc/passwd'), 'unknown');
  assert.equal(sanitizeCompilerToken('--dangerously-skip'), 'unknown');
  assert.equal(sanitizeCompilerToken('gpt-5.4'), 'gpt-5.4');
  assert.equal(parseProviderMetadata('codex', '', 'model: /Users/me/x\n').observed_model, 'unknown');
  assert.equal(evaluateCompilerReceipt({ run_kind: 'generated', strict: true }).error_code, 'compiler_unverified');

  // Claude multi-model modelUsage without explicit top-level `model` stays "unknown" (never guesses).
  const multiModelMeta = parseProviderMetadata('claude', JSON.stringify({
    type: 'result',
    result: 'ok',
    modelUsage: { 'claude-sonnet-4-6': { outputTokens: 10 }, 'claude-opus-4-6': { outputTokens: 500 } },
  }), 'model: spoofed-from-stderr\n');
  assert.equal(multiModelMeta.observed_model, 'unknown');
  assert.equal(multiModelMeta.observed_effort, 'unknown');

  // Codex never interprets stdout as Claude JSON and ignores spoofed lines after the header separator.
  const spoofedCodex = parseProviderMetadata('codex', JSON.stringify({
    type: 'result',
    model: 'spoofed-claude',
    result: 'ok',
  }), 'OpenAI Codex\n--------\nmodel: gpt-5.4\n--------\nuser\nreasoning effort: high\n');
  assert.equal(spoofedCodex.observed_model, 'gpt-5.4');
  assert.equal(spoofedCodex.observed_effort, 'unknown');

  // 8. Unsafe requested --model/--effort rejected before spawn and never persisted in JSON or SQLite.
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, { stderr: 'model: gpt-5.4\n', stdout: goodArtifact });
    for (const badModel of ['--dangerously-bypass-approvals-and-sandbox', 'sk-secret123', '/etc/passwd', 'a/../b']) {
      const rBad = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', badModel]);
      assert.equal(rBad.code, 2, `badModel=${badModel} must exit 2`);
      assert.equal(rBad.rawOut.includes(badModel), false);
    }
    assert.equal(readCalls(log).length, 0);
  }

  // 9. Codex >6KB stderr reasoning after header still preserves header, proves blind compiler stdin,
  //    attaches provenance atomically to SQLite record, and strict cache hit with unknown provenance fails closed.
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    const longReasoning = 'thinking\n' + 'x'.repeat(6000) + '\nreasoning effort: low\n';
    installControlledProvider(bin, 'codex', log, {
      stderr: 'OpenAI Codex\n--------\nmodel: gpt-5.4\nreasoning effort: high\n--------\n' + longReasoning,
      stdout: goodArtifact,
    });
    const rLong = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--effort', 'high', '--strict-compiler']);
    assert.equal(rLong.code, 0);
    assert.equal(rLong.json.results[0].compiler.observed_model, 'gpt-5.4');
    assert.equal(rLong.json.results[0].compiler.observed_effort, 'high');

    // Blind compiler boundary proof: actual provider stdin contains prompt text, NEVER Story/scenario/expected values.
    const calls = readCalls(log);
    assert.equal(calls.length, 1);
    assert.equal(calls[0].stdin.includes('Return the supplied value plus one'), true);
    assert.equal(calls[0].stdin.includes('user_stories'), false);
    assert.equal(calls[0].stdin.includes('"expected"'), false);

    // Atomic provenance proof: stored directly on the accepted SQLite record in state.records (no detached table).
    const cache = openArtifactCache({ stateDir: state });
    try {
      const ws = workspaceFor(repo);
      const storedEntries = cache.transact(ws, st => Object.values(st.records ?? {}));
      assert.equal(storedEntries.length, 1);
      assert.equal(storedEntries[0].compiler_provenance.observed_model, 'gpt-5.4');
      assert.equal(storedEntries[0].compiler_provenance.observed_effort, 'high');
      // Simulate a legacy cache record with missing provenance -> strict reuse must reject with compiler_unverified & 0 calls.
      cache.transact(ws, st => {
        for (const entry of Object.values(st.records ?? {})) delete entry.compiler_provenance;
      });
    } finally {
      cache.close();
    }
    const rUnknownReuse = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--strict-compiler']);
    assert.equal(rUnknownReuse.code, 1);
    assert.equal(rUnknownReuse.json.results[0].status, 'rejected');
    assert.equal(rUnknownReuse.json.results[0].compiler.outcome, 'reused');
    assert.equal(rUnknownReuse.json.results[0].compiler.observed_model, 'unknown');
    assert.equal(rUnknownReuse.json.results[0].compiler.error_code, 'compiler_unverified');
    assert.equal(readCalls(log).length, 1);
  }

  // 10. Claude structured JSON error (`is_error: true`) classifies unsupported settings cleanly without leaking raw paths/stderr.
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'claude', log, {
      exit: 1,
      stderr: '/home/private/secret/stacktrace line\n',
      stdout: { type: 'result', is_error: true, result: 'Unsupported model claude-nonexistent for /home/private/secret' },
    });
    const rClaudeErr = await runCompile(repo, state, bin, ['--provider', 'claude', '--model', 'claude-nonexistent']);
    assert.equal(rClaudeErr.code, 1);
    assert.equal(rClaudeErr.json.results[0].status, 'unsupported');
    assert.equal(rClaudeErr.json.results[0].compiler.outcome, 'unsupported');
    assert.equal(rClaudeErr.json.results[0].error.code, 'unsupported_compiler_setting');
    assert.equal(rClaudeErr.rawOut.includes('/home/private/secret'), false);
  }

  // 11. Per-target backoff isolation: a compiler_mismatch refusal on op B NEVER clears op A's validation backoff in SQLite.
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    // Seed an unrelated operation's retryAt backoff record directly in the workspace SQLite state.
    const cache = openArtifactCache({ stateDir: state });
    const ws = workspaceFor(repo);
    const unrelatedRetryAt = Date.now() + 60_000;
    try {
      cache.transact(ws, st => {
        Object.assign(st, {
          records: {
            'unrelated-op-key': {
              fingerprint: 'f'.repeat(64),
              retryAt: unrelatedRetryAt,
              expires: unrelatedRetryAt,
            },
          },
          blobs: {},
          pins: {},
          revocations: {},
          demand: {},
          attempts: [],
          lease: null,
        });
      });
    } finally {
      cache.close();
    }
    installControlledProvider(bin, 'codex', log, {
      stderr: 'model: gpt-5.3-codex\nreasoning effort: medium\n',
      stdout: goodArtifact,
    });
    const rMismatch = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--strict-compiler']);
    assert.equal(rMismatch.code, 1);
    assert.equal(rMismatch.json.results[0].error.code, 'compiler_mismatch');

    const cacheAfter = openArtifactCache({ stateDir: state });
    try {
      const records = cacheAfter.transact(ws, st => ({ ...(st.records ?? {}) }));
      assert.equal(records['unrelated-op-key']?.retryAt, unrelatedRetryAt, 'unrelated operation backoff must be preserved');
      assert.equal(Object.keys(records).length, 1, 'compiler_mismatch target itself must not leave a backoff record');
    } finally {
      cacheAfter.close();
    }
  }

  // 12. Round 3 security & correctness regressions:
  //   a) Reserved sentinel "unknown", Windows drive paths, and direct createPddModuleHost invalid inputs fail closed.
  assert.throws(() => createPddModuleHost({ provider: 'codex', model: 'unknown' }), /Invalid Client JIT compiler model/);
  assert.throws(() => createPddModuleHost({ provider: 'codex', model: 'C:/work/private/model' }), /Invalid Client JIT compiler model/);
  assert.throws(() => createPddModuleHost({ provider: 'codex', effort: 'unknown' }), /Invalid Client JIT compiler effort/);
  assert.throws(() => createPddModuleHost({ provider: 'codex', effort: 'sk-secret123' }), /Invalid Client JIT compiler effort/);
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, { stderr: 'model: gpt-5.4\n', stdout: goodArtifact });
    const rUnk = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'unknown', '--strict-compiler']);
    assert.equal(rUnk.code, 2);
    const rWin = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'C:/work/private/model']);
    assert.equal(rWin.code, 2);
    assert.equal(readCalls(log).length, 0);
  }

  //   b) Unstructured leading diagnostic stderr before `model:` is ignored, case-insensitive "UNKNOWN"
  //      normalizes to "unknown", and conflicting Codex header model/effort lines fail closed to "unknown".
  assert.equal(
    parseProviderMetadata('codex', '', 'Connecting to proxy...\nmodel: spoofed-model\nreasoning effort: high\n').observed_model,
    'unknown',
  );
  assert.equal(sanitizeCompilerToken('UNKNOWN'), 'unknown');
  assert.equal(sanitizeCompilerToken('Unknown'), 'unknown');
  assert.equal(evaluateCompilerReceipt({ run_kind: 'generated', strict: true, observed_model: 'UNKNOWN' }).accepted, false);
  assert.equal(evaluateCompilerReceipt({ run_kind: 'generated', strict: true, observed_model: 'UNKNOWN' }).error_code, 'compiler_unverified');
  const conflictingCodex = parseProviderMetadata(
    'codex',
    '',
    'OpenAI Codex\n--------\nmodel: gpt-5.4\nmodel: gpt-5.3-codex\nreasoning effort: high\nreasoning effort: low\n--------\n',
  );
  assert.equal(conflictingCodex.observed_model, 'unknown');
  assert.equal(conflictingCodex.observed_effort, 'unknown');

  //   c) Ordinary failure with private prompt prose + "invalid model" when NO --model/--effort was requested:
  //      never leaks private prose and never misclassifies as unsupported_compiler_setting.
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, {
      exit: 1,
      stderr: 'Private prompt quote discussing invalid model fallback\nSecret prose line: Return the supplied value plus one\n',
    });
    const rOrdFail = await runCompile(repo, state, bin, ['--provider', 'codex']);
    assert.equal(rOrdFail.code, 1);
    assert.equal(rOrdFail.json.results[0].status, 'rejected');
    assert.equal(rOrdFail.json.results[0].compiler.outcome, 'failed');
    assert.equal(rOrdFail.json.results[0].error.code, 'provider-failed');
    assert.equal(rOrdFail.rawOut.includes('Private prompt quote'), false);
    assert.equal(rOrdFail.rawOut.includes('Secret prose line'), false);
  }

  //   d) Identical artifact bytes across two distinct targets never cross-attach provenance!
  {
    const dir = scratch(t);
    const repo = makePlainRepo(join(dir, 'repo'));
    const state = join(dir, 'state');
    const bin = join(dir, 'bin');
    mkdirSync(bin, { recursive: true });
    const log = join(dir, 'calls.log');
    installControlledProvider(bin, 'codex', log, {
      stderr: 'OpenAI Codex\n--------\nmodel: gpt-5.4\nreasoning effort: high\n--------\n',
      stdout: goodArtifact,
    });
    // First compile to obtain the real artifact_digest for goodArtifact.
    const rFirst = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--effort', 'high', '--strict-compiler']);
    assert.equal(rFirst.code, 0);
    const cache = openArtifactCache({ stateDir: state });
    const ws = workspaceFor(repo);
    let realDigest;
    try {
      cache.transact(ws, st => {
        const entries = Object.entries(st.records ?? {});
        assert.equal(entries.length, 1);
        const [realKey, realEntry] = entries[0];
        realDigest = realEntry.record.artifact_digest;
        // Replace with an older record for a DIFFERENT target that shares the EXACT SAME artifact_digest
        // and has NO compiler_provenance, then force-recompile the real target.
        const otherTargetEntry = structuredClone(realEntry);
        otherTargetEntry.record.target = { path: 'prompts/other.prompt.md', operation: 'increment', semantic_digest: 'b'.repeat(64) };
        delete otherTargetEntry.compiler_provenance;
        st.records = { '0000-older-other-target': otherTargetEntry };
        delete st.records[realKey];
      });
    } finally {
      cache.close();
    }
    const rSecond = await runCompile(repo, state, bin, ['--provider', 'codex', '--model', 'gpt-5.4', '--effort', 'high', '--strict-compiler']);
    assert.equal(rSecond.code, 0);
    const cacheCheck = openArtifactCache({ stateDir: state });
    try {
      const records = cacheCheck.transact(ws, st => ({ ...(st.records ?? {}) }));
      assert.equal(records['0000-older-other-target']?.compiler_provenance, undefined, 'older distinct target must NOT steal provenance');
      const compiledEntries = Object.entries(records).filter(([k]) => k !== '0000-older-other-target');
      assert.equal(compiledEntries.length, 1);
      assert.equal(compiledEntries[0][1].record.artifact_digest, realDigest);
      assert.equal(compiledEntries[0][1].compiler_provenance?.observed_model, 'gpt-5.4');
    } finally {
      cacheCheck.close();
    }
  }
});
