import './helpers/test-home.mjs';
import { test, after } from 'node:test';
import assert from 'node:assert/strict';
import http from 'node:http';
import { mkdtempSync, mkdirSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';
import { parseScenarioJson, preflight, stringifyScenarioJson } from '../src/runtime-seam.mjs';
import { normalizeBindingSpec, resolveCodeBinding, validateCommandSpec, validateTargetUrl } from '../src/core/code-binding.mjs';
import { evaluateCodeCheck, parseStrictScenarioJson, resolveJsonPointer, resolveStepInputRefs } from '../src/core/code-checks.mjs';
import { executeCodeTestReport } from '../src/compiled-test.mjs';
import { compareTargets, runTargetBoth } from '../src/core/target-both.mjs';
import { compareBuilds, isHarnessOrInfraFailure, runBlindBuild } from '../src/core/blind-build.mjs';

const bin = join(process.cwd(), 'bin/pdd.mjs');
const roots = [];
after(() => { for (const root of roots) rmSync(root, { recursive: true, force: true }); });
const tempDir = prefix => { const dir = mkdtempSync(join(tmpdir(), prefix)); roots.push(dir); return dir; };
const capture = () => ({ text: '', write(value) { this.text += String(value); return true; } });
const cleanEnv = { ...process.env, GH_TOKEN: '', GITHUB_TOKEN: '', PDD_RUNTIME_URL: 'http://127.0.0.1:1' };

function initRepo(prefix) {
  const root = tempDir(prefix);
  spawnSync('git', ['init', '-q', root]);
  for (const d of ['prompts', 'tests', 'user_stories']) mkdirSync(join(root, d), { recursive: true });
  return root;
}

function commitAll(root, msg = 'fixture') {
  spawnSync('git', ['add', '-A'], { cwd: root });
  spawnSync('git', ['-c', 'user.name=test', '-c', 'user.email=test@example.com', 'commit', '-qm', msg], { cwd: root });
}

function runPdd(root, args) {
  return spawnSync(process.execPath, [bin, ...args], { cwd: root, encoding: 'utf8', env: cleanEnv });
}

test('code-binding: unified targets/entries/commands/door resolution and shell:false command security', () => {
  assert.equal(validateCommandSpec('node app.mjs').ok, true);
  assert.equal(validateCommandSpec('node app.mjs; rm -rf /').ok, false);
  assert.equal(validateCommandSpec('node app.mjs\nwhoami').ok, false);
  assert.equal(validateCommandSpec('node app.mjs\0bad').ok, false);
  assert.equal(validateCommandSpec(['node', 'app.mjs', 'a;b']).ok, false);
  assert.equal(validateCommandSpec(['node', 'app.mjs', 'bad\narg']).ok, false);
  assert.equal(validateCommandSpec(['node', 'app.mjs', 'bad\0arg']).ok, false);
  assert.equal(validateCommandSpec(['python3', 'srv.py', '{port}'], { allowPortPlaceholder: false }).ok, false);
  assert.equal(validateCommandSpec(['python3', 'srv.py', '{port}'], { allowPortPlaceholder: true }).ok, true);
  assert.equal(validateCommandSpec(['python3', 'srv.py', '{other}'], { allowPortPlaceholder: true }).ok, false);

  assert.equal(validateTargetUrl('http://127.0.0.1:8080/api/').url, 'http://127.0.0.1:8080/api');
  assert.equal(validateTargetUrl('http://user:pass@127.0.0.1:8080').ok, false);
  assert.equal(validateTargetUrl('file:///etc/passwd').ok, false);

  assert.equal(normalizeBindingSpec({ kind: 'http', command: ['node', 's.mjs'], url: 'http://127.0.0.1:9000' }).ok, false);
  assert.equal(normalizeBindingSpec({ kind: 'http' }).ok, false);
  const door = normalizeBindingSpec({ kind: 'door', command: ['python3', '-m', 'app.door'] });
  assert.equal(door.ok, true);
  assert.equal(door.binding.kind, 'door');

  const codeConfig = {
    targets: {
      'prompts/api/*.prompt.md': { kind: 'http', command: ['node', 'api.mjs', '--port', '{port}'], ready: '/health' },
      '*': { kind: 'door', command: ['node', 'door.mjs'] },
    },
    entries: {
      'prompts/mcp.prompt.md': { kind: 'mcp', command: ['node', 'mcp.mjs'] },
    },
    commands: {
      'prompts/cli.prompt.md': 'node cli.mjs',
    },
  };
  assert.equal(resolveCodeBinding({ entryPath: 'prompts/api/books.prompt.md', codeConfig }).binding.kind, 'http');
  assert.equal(resolveCodeBinding({ entryPath: 'prompts/mcp.prompt.md', codeConfig }).binding.kind, 'door');
  const entriesOnly = { targets: {}, entries: codeConfig.entries, commands: codeConfig.commands };
  assert.equal(resolveCodeBinding({ entryPath: 'prompts/mcp.prompt.md', codeConfig: entriesOnly }).binding.kind, 'mcp');
  assert.equal(resolveCodeBinding({ entryPath: 'prompts/cli.prompt.md', codeConfig: entriesOnly }).binding.kind, 'cli');
});

test('code-checks: exact BigInt, Unicode code points & casefold, all 16 ops, json_path dup-key rejection, and $step_result', () => {
  const big = 9007199254740993n;
  const obs = {
    result: {
      id: big,
      text: 'Straße 😀',
      tags: ['a', 'b'],
      payload: '{"id":9007199254740993,"count":2}',
      dupPayload: '{"a":1,"a":2}',
      subtotal: 10000000000000001n,
      tax: 2n,
      total: 10000000000000003n,
    },
    input: { expected_id: big },
    error: null,
    hasError: false,
    world: undefined,
    calls: undefined,
    worldAvailable: false,
    callsAvailable: false,
  };

  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/id', op: 'equals', value: 9007199254740993n }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/id', op: 'equals', value: 9007199254740992n }, obs).status, 'failed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/id', op: 'not_equals', value: 9007199254740992n }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/id', op: 'gt', value: 9007199254740992n }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/id', op: 'at_least', value: 9007199254740993n }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/id', op: 'at_most', value: 9007199254740993n }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/id', op: 'one_of', value: [9007199254740992n, 9007199254740993n] }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/tags', op: 'all_in', value: ['a', 'b', 'c'] }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/text', op: 'contains', value: '😀' }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/text', op: 'not_contains', value: 'zzz' }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/text', op: 'equals_ignore_case', value: 'STRASSE 😀' }, obs).status, 'passed');
  // "Straße 😀" is 8 Unicode code points (S-t-r-a-ß-e-space-😀), even though UTF-16 .length is 9.
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/text', op: 'count', value: 8 }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/text', op: 'at_most', measure: 'length', value: 8 }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/payload', json_path: '/id', op: 'equals', value: 9007199254740993n }, obs).status, 'passed');
  assert.equal(evaluateCodeCheck({ criterion_id: 'C1', target: 'result', path: '/dupPayload', json_path: '/a', op: 'equals', value: 2 }, obs).status, 'failed');
  assert.equal(parseStrictScenarioJson('{"a":1,"a":2}').ok, false);
  assert.equal(resolveJsonPointer({ a: 1 }, '/toString').found, false);

  const rel = evaluateCodeCheck({
    criterion_id: 'C1',
    target: 'result',
    path: '',
    op: 'integer_relation',
    value: {
      left: { sum: [{ field: '/subtotal' }, { field: '/tax' }] },
      compare: 'eq',
      right: { field: '/total' },
    },
  }, obs);
  assert.equal(rel.status, 'passed');

  // Unbridged world/calls checks report honest not run.
  const worldCheck = evaluateCodeCheck({ criterion_id: 'C1', target: 'world', path: '/k', op: 'equals', value: 1 }, obs);
  assert.equal(worldCheck.status, 'not run');
  assert.match(worldCheck.reason, /world snapshot bridge/i);
  const callsCheck = evaluateCodeCheck({ criterion_id: 'C1', target: 'calls', path: '/resources/db-save', op: 'equals', value: 1 }, obs);
  assert.equal(callsCheck.status, 'not run');
  assert.match(callsCheck.reason, /resource call counts/i);

  // $step_result chaining preserves exact BigInt.
  const prior = new Map([['s1', { result: { id: 9007199254740993n } }]]);
  const chained = resolveStepInputRefs({ target_id: { $step_result: { step_id: 's1', path: '/id' } } }, prior);
  assert.equal(chained.ok, true);
  assert.equal(chained.value.target_id, 9007199254740993n);
});

test('target-both: fixes all 4 blocking bugs (exact BigInt, no actual fabrication, real check targets, --no-jit & execution_kind guard)', async () => {
  const root = initRepo('pdd-target-both-3741-');
  writeFileSync(join(root, 'app.mjs'), "process.stdout.write('{\"id\":9007199254740993,\"score\":42,\"msg\":\"hello world\"}\\n');\n");
  writeFileSync(join(root, 'pdd.json'), JSON.stringify({ code: { commands: { 'prompts/app.prompt.md': 'node app.mjs' } } }));
  writeFileSync(join(root, 'prompts/app.prompt.md'), '# App\n\nPrints JSON with an exact 64-bit id.\n');
  writeFileSync(join(root, 'user_stories/demo.md'), '# Demo\n\n## Acceptance criteria\n\n1. Emits exact BigInt id and score.\n');
  writeFileSync(join(root, 'tests/demo.json'), `{
    "schema_version": "prompt-runtime.program-scenario.v1",
    "story_path": "user_stories/demo.md",
    "criteria": [{"id": "AC1", "text": "Emits exact BigInt id and score."}],
    "initial_world": {},
    "simulation": {},
    "steps": [{
      "step_id": "s1",
      "entry_path": "prompts/app.prompt.md",
      "operation": "main",
      "input": {"argv": []},
      "checks": [
        {"criterion_id": "AC1", "target": "result", "path": "/stdout", "json_path": "/id", "op": "equals", "value": 9007199254740993},
        {"criterion_id": "AC1", "target": "result", "path": "/stdout", "json_path": "/score", "op": "at_least", "value": 10},
        {"criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "contains", "value": "hello"}
      ]
    }]
  }`);
  commitAll(root);

  // 1) Exact BigInt preservation & real measured actual (no fabricating actual = expected on at_least/contains).
  const okInterp = async (req, { stdout }) => {
    assert.equal(req.options['--no-jit'], true, 'must pass --no-jit to interpreter');
    stdout.write(stringifyScenarioJson({
      batch: 'b1',
      exit_code: 0,
      rows: [{ story: 'demo', test: 'tests/demo.json', state: 'passed', execution_kind: 'interpreter', failed_checks: [], calls: 1 }],
    }) + '\n');
    return 0;
  };
  const out1 = capture(), err1 = capture();
  const exit1 = await runTargetBoth({ root, words: ['demo'], options: {}, json: true }, { stdout: out1, stderr: err1, env: {}, check: okInterp });
  assert.equal(exit1, 0, err1.text + out1.text);
  const report1 = parseScenarioJson(out1.text);
  const idCheck = report1.stories[0].checks.find(c => c.json_path === '/id');
  const scoreCheck = report1.stories[0].checks.find(c => c.json_path === '/score');
  const containsCheck = report1.stories[0].checks.find(c => c.op === 'contains');
  assert.equal(idCheck.code.actual, 9007199254740993n);
  assert.equal(idCheck.interpreter.actual, 9007199254740993n);
  assert.equal(scoreCheck.code.actual, 42, 'must keep real measured code actual 42, not expected 10');
  assert.equal(Object.hasOwn(scoreCheck.interpreter, 'actual'), false, 'must not fabricate interpreter actual = expected 10 on at_least');
  assert.equal(containsCheck.code.actual, '{"id":9007199254740993,"score":42,"msg":"hello world"}\n');
  assert.equal(Object.hasOwn(containsCheck.interpreter, 'actual'), false, 'must not fabricate interpreter actual = expected on contains');

  // 2) Exact BigInt disagreement when interpreter fails with 9007199254740992 vs code failing with 9007199254740993.
  const bigCode = {
    stories: [{
      story: 'user_stories/demo.md',
      status: 'failed',
      steps: [{
        step_id: 's1',
        scenario: 'tests/demo.json',
        status: 'failed',
        checks: [{ criterion_id: 'AC1', target: 'result', path: '/id', status: 'failed', expected: 9007199254740995n, actual: 9007199254740993n }],
      }],
    }],
  };
  const bigInterp = {
    rows: [{
      story: 'demo',
      test: 'tests/demo.json',
      state: 'failed',
      execution_kind: 'interpreter',
      failed_checks: [{ criterion_id: 'AC1', step_id: 's1', target: 'result', path: '/id', expected: 9007199254740995n, actual: 9007199254740992n }],
    }],
  };
  assert.equal(compareTargets(bigCode, bigInterp).stories[0].status, 'disagree');

  // 3) Preserves non-result targets (world, calls, error, input) instead of hardcoding target: 'result'.
  const multiTargetCode = {
    stories: [{
      story: 'user_stories/demo.md',
      status: 'passed',
      steps: [{
        step_id: 's1',
        scenario: 'tests/demo.json',
        status: 'passed',
        checks: [
          { criterion_id: 'AC1', target: 'world', path: '/count', status: 'passed', expected: 1, actual: 1 },
          { criterion_id: 'AC1', target: 'calls', path: '/resources/db-put', status: 'passed', expected: 1, actual: 1 },
          { criterion_id: 'AC1', target: 'error', path: '/code', status: 'passed', expected: 'bad', actual: 'bad' },
          { criterion_id: 'AC1', target: 'input', path: '/x', status: 'passed', expected: 5, actual: 5 },
        ],
      }],
    }],
  };
  const multiTargetInterp = {
    rows: [{
      story: 'demo',
      test: 'tests/demo.json',
      state: 'failed',
      execution_kind: 'interpreter',
      checks: { passed: 3, total: 4 },
      failed_checks: [{ criterion_id: 'AC1', step_id: 's1', target: 'world', path: '/count', expected: 1, actual: 2 }],
    }],
  };
  const comparedTargets = compareTargets(multiTargetCode, multiTargetInterp);
  assert.equal(comparedTargets.summary.compared, 4);
  assert.equal(comparedTargets.summary.agree, 3);
  assert.equal(comparedTargets.summary.disagree, 1);
  assert.equal(comparedTargets.stories[0].checks.find(c => c.group === 'disagree').target, 'world');

  // 4) Refuses jit_local: true and execution_kind: 'compiled' rows cleanly.
  for (const badRow of [
    { story: 'demo', test: 'tests/demo.json', state: 'passed', jit_local: true, failed_checks: [], calls: 0 },
    { story: 'demo', test: 'tests/demo.json', state: 'passed', execution_kind: 'compiled', failed_checks: [], calls: 0 },
  ]) {
    const outBad = capture(), errBad = capture();
    const exitBad = await runTargetBoth(
      { root, words: ['demo'], options: {}, json: true },
      {
        stdout: outBad,
        stderr: errBad,
        env: {},
        check: async (_req, { stdout }) => { stdout.write(JSON.stringify({ batch: 'b2', exit_code: 0, rows: [badRow] }) + '\n'); return 0; },
      },
    );
    assert.equal(exitBad, 1);
    const repBad = parseScenarioJson(outBad.text);
    assert.equal(repBad.stories[0].status, 'not compared');
    assert.equal(repBad.summary.compared, 0);
    assert.match(repBad.stories[0].not_compared[0].reason, /JIT|execution_kind/i);
  }
});

test('http transport: managed server ({port} + /health), pre-running url, $step_result, exact BigInt, and planted bug catch', async () => {
  const root = initRepo('pdd-http-transport-');
  const serverScript = `
import http from 'node:http';
const port = Number(process.argv[2] || process.env.PORT);
const items = new Map();
const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://127.0.0.1');
  if (req.method === 'GET' && url.pathname === '/health') {
    res.writeHead(200, { 'content-type': 'application/json' });
    res.end('{"ok":true}');
    return;
  }
  if (req.method === 'POST' && url.pathname === '/items') {
    let raw = '';
    for await (const c of req) raw += c;
    const match = /"amount":\\s*([0-9]+)/.exec(raw);
    const amountStr = match ? match[1] : '0';
    const nextStr = (BigInt(amountStr) + 1n).toString();
    items.set('i1', nextStr);
    res.writeHead(201, { 'content-type': 'application/json' });
    res.end('{"id":"i1","next":' + nextStr + '}');
    return;
  }
  if (req.method === 'GET' && url.pathname.startsWith('/items/')) {
    const id = url.pathname.slice('/items/'.length);
    const val = items.get(id);
    if (!val) {
      res.writeHead(404, { 'content-type': 'application/json' });
      res.end('{"code":"not-found","message":"missing"}');
      return;
    }
    res.writeHead(200, { 'content-type': 'application/json' });
    res.end('{"id":"' + id + '","next":' + val + '}');
    return;
  }
  res.writeHead(404);
  res.end('not found');
});
server.listen(port, '127.0.0.1');
`;
  writeFileSync(join(root, 'server.mjs'), serverScript);
  writeFileSync(join(root, 'pdd.json'), JSON.stringify({
    code: {
      targets: {
        'prompts/api.prompt.md': { kind: 'http', command: [process.execPath, 'server.mjs', '{port}'], ready: '/health' },
      },
    },
  }));
  writeFileSync(join(root, 'prompts/api.prompt.md'), '# API\n\nHTTP service storing exact 64-bit integer balances.\n');
  writeFileSync(join(root, 'user_stories/api.md'), '# API\n\n## Acceptance criteria\n\n1. Creates and reads back exact BigInt values.\n2. Missing item returns not-found error.\n');
  writeFileSync(join(root, 'tests/api.json'), `{
    "schema_version": "prompt-runtime.program-scenario.v1",
    "story_path": "user_stories/api.md",
    "criteria": [
      {"id": "AC1", "text": "Creates and reads back exact BigInt values."},
      {"id": "AC2", "text": "Missing item returns not-found error."}
    ],
    "initial_world": {},
    "simulation": {},
    "steps": [
      {
        "step_id": "create",
        "entry_path": "prompts/api.prompt.md",
        "operation": "create",
        "input": {"method": "POST", "path": "/items", "body": {"amount": 9007199254740992}},
        "checks": [
          {"criterion_id": "AC1", "target": "result", "path": "/status", "op": "equals", "value": 201},
          {"criterion_id": "AC1", "target": "result", "path": "/body/next", "op": "equals", "value": 9007199254740993}
        ]
      },
      {
        "step_id": "read",
        "entry_path": "prompts/api.prompt.md",
        "operation": "get",
        "input": {"method": "GET", "path": "/items/:id", "params": {"id": {"$step_result": {"step_id": "create", "path": "/body/id"}}}},
        "checks": [
          {"criterion_id": "AC1", "target": "result", "path": "/status", "op": "equals", "value": 200},
          {"criterion_id": "AC1", "target": "result", "path": "/body/next", "op": "equals", "value": 9007199254740993}
        ]
      },
      {
        "step_id": "missing",
        "entry_path": "prompts/api.prompt.md",
        "operation": "get",
        "input": {"method": "GET", "path": "/items/nope"},
        "expected_error": "not-found",
        "checks": [
          {"criterion_id": "AC2", "target": "error", "path": "/code", "op": "equals", "value": "not-found"}
        ]
      }
    ]
  }`);
  commitAll(root);

  const passRes = runPdd(root, ['test', '--target', 'code', 'api', '--json']);
  assert.equal(passRes.status, 0, passRes.stderr + passRes.stdout);
  const passReport = parseScenarioJson(passRes.stdout);
  assert.equal(passReport.stories[0].status, 'passed');
  assert.equal(passReport.stories[0].steps[0].checks[1].actual, 9007199254740993n);

  // Plant a bug (+ 2n instead of + 1n) and verify clean failure (exit 1).
  writeFileSync(join(root, 'server.mjs'), serverScript.replace('BigInt(amountStr) + 1n', 'BigInt(amountStr) + 2n'));
  const failRes = runPdd(root, ['test', '--target', 'code', 'api', '--json']);
  assert.equal(failRes.status, 1);
  const failReport = parseScenarioJson(failRes.stdout);
  assert.equal(failReport.stories[0].status, 'failed');
  assert.equal(failReport.stories[0].steps[0].checks[1].actual, 9007199254740994n);

  // Pre-running server via url binding.
  const liveServer = http.createServer((req, res) => {
    res.writeHead(200, { 'content-type': 'application/json' });
    res.end('{"id":"i1","next":9007199254740993}');
  });
  await new Promise(resolve => liveServer.listen(0, '127.0.0.1', resolve));
  try {
    const livePort = liveServer.address().port;
    const urlRepo = initRepo('pdd-http-url-');
    writeFileSync(join(urlRepo, 'pdd.json'), JSON.stringify({
      code: { entries: { 'prompts/api.prompt.md': { kind: 'http', url: `http://127.0.0.1:${livePort}` } } },
    }));
    writeFileSync(join(urlRepo, 'prompts/api.prompt.md'), '# API\n\nLive HTTP endpoint.\n');
    writeFileSync(join(urlRepo, 'user_stories/api.md'), '# API\n\n## Acceptance criteria\n\n1. Returns exact BigInt.\n');
    writeFileSync(join(urlRepo, 'tests/api.json'), `{
      "schema_version": "prompt-runtime.program-scenario.v1",
      "story_path": "user_stories/api.md",
      "criteria": [{"id": "AC1", "text": "Returns exact BigInt."}],
      "initial_world": {},
      "simulation": {},
      "steps": [{
        "step_id": "get",
        "entry_path": "prompts/api.prompt.md",
        "operation": "get",
        "input": {"method": "GET", "path": "/items/i1"},
        "checks": [
          {"criterion_id": "AC1", "target": "result", "path": "/status", "op": "equals", "value": 200},
          {"criterion_id": "AC1", "target": "result", "path": "/body/next", "op": "equals", "value": 9007199254740993}
        ]
      }]
    }`);
    commitAll(urlRepo);
    const urlRes = await executeCodeTestReport({ root: urlRepo, words: ['api'] });
    assert.equal(urlRes.exit, 0);
    assert.equal(urlRes.report.stories[0].status, 'passed');
  } finally {
    await new Promise(resolve => liveServer.close(resolve));
  }
});

test('mcp transport: stdio JSON-RPC 2.0 initialize + tools/call with exact BigInt and error handling', () => {
  const root = initRepo('pdd-mcp-transport-');
  writeFileSync(join(root, 'mcp-server.mjs'), `
import { createInterface } from 'node:readline';
const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on('line', line => {
  if (!line.trim()) return;
  const msg = JSON.parse(line, (_k, v, ctx) => typeof v === 'number' && !Number.isSafeInteger(v) && /^-?\\d+$/.test(ctx?.source ?? '') ? BigInt(ctx.source) : v);
  if (msg.method === 'initialize') {
    process.stdout.write(JSON.stringify({ jsonrpc: '2.0', id: msg.id, result: { protocolVersion: '2025-03-26', capabilities: { tools: {} }, serverInfo: { name: 'demo', version: '1.0.0' } } }) + '\\n');
    return;
  }
  if (msg.method === 'tools/call') {
    const { name, arguments: args } = msg.params;
    if (name === 'add_big') {
      const sum = BigInt(args.a) + BigInt(args.b);
      const inner = JSON.stringify('{"sum":' + sum.toString() + '}');
      process.stdout.write('{"jsonrpc":"2.0","id":' + msg.id + ',"result":{"content":[{"type":"text","text":' + inner + '}],"structuredContent":{"sum":' + sum.toString() + '}}}\\n');
      return;
    }
    process.stdout.write(JSON.stringify({ jsonrpc: '2.0', id: msg.id, result: { isError: true, content: [{ type: 'text', text: '{"code":"unknown-tool","message":"nope"}' }] } }) + '\\n');
  }
});
`);
  writeFileSync(join(root, 'pdd.json'), JSON.stringify({
    code: { targets: { 'prompts/mcp.prompt.md': { kind: 'mcp', command: [process.execPath, 'mcp-server.mjs'] } } },
  }));
  writeFileSync(join(root, 'prompts/mcp.prompt.md'), '# MCP\n\nAdds exact 64-bit integers.\n');
  writeFileSync(join(root, 'user_stories/mcp.md'), '# MCP\n\n## Acceptance criteria\n\n1. Adds exact BigInt via MCP tool.\n2. Unknown tool reports error.\n');
  writeFileSync(join(root, 'tests/mcp.json'), `{
    "schema_version": "prompt-runtime.program-scenario.v1",
    "story_path": "user_stories/mcp.md",
    "criteria": [
      {"id": "AC1", "text": "Adds exact BigInt via MCP tool."},
      {"id": "AC2", "text": "Unknown tool reports error."}
    ],
    "initial_world": {},
    "simulation": {},
    "steps": [
      {
        "step_id": "sum",
        "entry_path": "prompts/mcp.prompt.md",
        "operation": "add_big",
        "input": {"a": 9007199254740992, "b": 1},
        "checks": [
          {"criterion_id": "AC1", "target": "result", "path": "/structuredContent/sum", "op": "equals", "value": 9007199254740993},
          {"criterion_id": "AC1", "target": "result", "path": "/content/0/text", "json_path": "/sum", "op": "equals", "value": 9007199254740993}
        ]
      },
      {
        "step_id": "err",
        "entry_path": "prompts/mcp.prompt.md",
        "operation": "bad_tool",
        "input": {},
        "expected_error": "unknown-tool",
        "checks": [
          {"criterion_id": "AC2", "target": "error", "path": "/code", "op": "equals", "value": "unknown-tool"}
        ]
      }
    ]
  }`);
  commitAll(root);

  const res = runPdd(root, ['test', '--target', 'code', 'mcp', '--json']);
  assert.equal(res.status, 0, res.stderr + res.stdout);
  const report = parseScenarioJson(res.stdout);
  assert.equal(report.stories[0].status, 'passed');
  assert.equal(report.stories[0].steps[0].checks[0].actual, 9007199254740993n);
});

test('--ports real runs result/error checks directly and honestly reports unbridged world/calls as not run (never faking pass)', () => {
  const root = initRepo('pdd-ports-real-');
  writeFileSync(join(root, 'app.mjs'), "process.stdout.write('saved\\n');\n");
  writeFileSync(join(root, 'pdd.json'), JSON.stringify({ code: { commands: { 'prompts/app.prompt.md': 'node app.mjs' } } }));
  writeFileSync(join(root, 'prompts/app.prompt.md'), '# App\n\nSaves a record.\n');
  writeFileSync(join(root, 'user_stories/real.md'), '# Real\n\n## Acceptance criteria\n\n1. Prints saved and records state.\n');
  writeFileSync(join(root, 'tests/real.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/real.md',
    criteria: [{ id: 'AC1', text: 'Prints saved and records state.' }],
    initial_world: { items: {} },
    simulation: {},
    steps: [{
      step_id: 's1',
      entry_path: 'prompts/app.prompt.md',
      operation: 'main',
      input: { argv: [] },
      checks: [
        { criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'saved\n' },
        { criterion_id: 'AC1', target: 'world', path: '/items/a', op: 'equals', value: 1 },
        { criterion_id: 'AC1', target: 'calls', path: '/resources/db-save', op: 'equals', value: 1 },
      ],
    }],
  }));
  commitAll(root);

  // Without --ports real: fail-closed before executing (no selected Story can run on code -> exit 5).
  const simRes = runPdd(root, ['test', '--target', 'code', 'real', '--json']);
  assert.equal(simRes.status, 5);
  const simReport = JSON.parse(simRes.stdout);
  assert.equal(simReport.stories[0].steps[0].status, 'not run');
  assert.equal(simReport.stories[0].steps[0].checks, undefined);

  // With --ports real: result check passes with measured actual; world and calls report honest not run (exit 1, never fake pass).
  const realRes = runPdd(root, ['test', '--target', 'code', '--ports', 'real', 'real', '--json']);
  assert.equal(realRes.status, 1, realRes.stderr + realRes.stdout);
  const realReport = JSON.parse(realRes.stdout);
  assert.equal(realReport.ports, 'real');
  const checks = realReport.stories[0].steps[0].checks;
  assert.equal(checks[0].status, 'passed');
  assert.equal(checks[0].actual, 'saved\n');
  assert.equal(checks[1].target, 'world');
  assert.equal(checks[1].status, 'not run');
  assert.match(checks[1].reason, /world snapshot bridge/i);
  assert.equal(checks[2].target, 'calls');
  assert.equal(checks[2].status, 'not run');
  assert.match(checks[2].reason, /resource call counts/i);
  assert.equal(realReport.stories[0].status, 'not run');

  // --ports without --target code|both is rejected cleanly with exit 2.
  const badPorts = runPdd(root, ['test', '--ports', 'real', 'real']);
  assert.equal(badPorts.status, 2);
  assert.match(badPorts.stderr, /--ports requires --target code or --target both/);
});

test('blind-build: never counts infra/harness errors as agreement, and compares real HTTP server builds cleanly', async () => {
  for (const errResult of [
    { error: { code: 'door-timeout', message: 'timed out' } },
    { error: { code: 'transport-http-error', message: 'ECONNREFUSED' } },
    { error: { code: 'unbound-port', message: 'db.save' } },
    { error: { code: 'fixture-lookup-miss', message: 'no match' } },
    { error: { code: 'spawn-error', message: 'ENOENT' } },
    { not_run: 'Command did not complete: ENOENT' },
  ]) {
    assert.equal(isHarnessOrInfraFailure(errResult), true);
    const { comparison, keys } = await compareBuilds(
      [{ build: 1, folder: '/tmp/b1' }, { build: 2, folder: '/tmp/b2' }],
      {
        inputs: [{
          key: 'k1',
          source: 'probe',
          topic: 'infra',
          entry: { entry_path: 'prompts/a.prompt.md', operation: 'main', kind: 'cli', words: ['node', 'a.mjs'] },
          input: { argv: [] },
        }],
        dropped: [],
      },
      { invokeStep: async () => errResult },
    );
    assert.equal(comparison.agreed, 0, `infra error ${JSON.stringify(errResult)} must never count as agreed`);
    assert.equal(comparison.differences.length, 0);
    assert.equal(comparison.inconclusive.length, 1);
    assert.equal(keys.get('k1'), null);
  }

  // Real HTTP blind-build end-to-end with two builds that disagree on a probe input.
  const root = initRepo('pdd-blind-http-');
  writeFileSync(join(root, 'pdd.json'), JSON.stringify({
    code: { targets: { 'prompts/api.prompt.md': { kind: 'http', command: [process.execPath, 'srv.mjs', '{port}'], ready: '/health' } } },
  }));
  writeFileSync(join(root, 'prompts/api.prompt.md'), '# API\n\nGET /upper?w=WORD returns JSON {"word": WORD.toUpperCase()}.\n');
  writeFileSync(join(root, 'user_stories/api.md'), '# API\n\n## Acceptance criteria\n\n1. Upper-cases a word over HTTP.\n');
  writeFileSync(join(root, 'tests/api.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/api.md',
    criteria: [{ id: 'AC1', text: 'Upper-cases a word over HTTP.' }],
    initial_world: {},
    simulation: {},
    steps: [{
      step_id: 's1',
      entry_path: 'prompts/api.prompt.md',
      operation: 'upper',
      input: { method: 'GET', path: '/upper', query: { w: 'hi' } },
      checks: [
        { criterion_id: 'AC1', target: 'result', path: '/status', op: 'equals', value: 200 },
        { criterion_id: 'AC1', target: 'result', path: '/body/word', op: 'equals', value: 'HI' },
      ],
    }],
  }));
  commitAll(root);

  const makeServer = trim => `
import http from 'node:http';
const port = Number(process.argv[2] || process.env.PORT);
http.createServer((req, res) => {
  const u = new URL(req.url, 'http://127.0.0.1');
  if (u.pathname === '/health') { res.writeHead(200); res.end('ok'); return; }
  const raw = u.searchParams.get('w') ?? '';
  const w = ${trim ? 'raw.trim()' : 'raw'}.toUpperCase();
  res.writeHead(200, { 'content-type': 'application/json' });
  res.end(JSON.stringify({ word: w }));
}).listen(port, '127.0.0.1');
`;
  let buildNum = 0;
  const runAgent = async req => {
    if (req.input.includes('Do not write code')) {
      writeFileSync(join(req.cwd, 'pdd-probes.json'), JSON.stringify([{
        topic: 'leading spaces',
        readings: ['preserve spaces', 'trim spaces'],
        inputs: [{ entry_path: 'prompts/api.prompt.md', operation: 'upper', input: { method: 'GET', path: '/upper', query: { w: ' hi ' } }, outcomes: ['" HI "', '"HI"'] }],
      }]));
    } else {
      buildNum++;
      writeFileSync(join(req.cwd, 'srv.mjs'), makeServer(buildNum === 2));
      writeFileSync(join(req.cwd, 'pdd-decisions.json'), JSON.stringify([]));
    }
    writeFileSync(join(req.cwd, 'pdd-progress.json'), JSON.stringify({ status: 'done', done: ['all'], doing: null, stuck_on: null }));
    return { code: 0 };
  };
  const out = capture(), err = capture();
  const exit = await runBlindBuild(
    { root, words: ['api'], builds: 2, json: true },
    { stdout: out, stderr: err, agents: [{ name: 'Fake', id: 'fake', kind: 'codex', command: 'fake', env: {} }], tmpdir: tempDir('pdd-blind-http-tmp-'), env: cleanEnv, runAgent, id: () => 'http-run' },
  );
  assert.equal(exit, 1, err.text + out.text);
  const report = parseScenarioJson(out.text);
  assert.equal(report.builds[0].cases.passed, 1);
  assert.equal(report.builds[1].cases.passed, 1);
  assert.equal(report.comparison.agreed, 1, 'identical /upper?w=hi must agree despite volatile Date headers');
  assert.equal(report.comparison.differences.length, 1, 'probe /upper?w= hi  must catch trim vs preserve disagreement');
  assert.equal(report.comparison.inconclusive.length, 0);
});

test('compiled-test performance: multi-scenario Story (K=20 siblings) batches preflight into 1 call instead of O(K^2)', async () => {
  const root = initRepo('pdd-compiled-batch-');
  const K = 20;
  writeFileSync(join(root, 'app.mjs'), "process.stdout.write((process.argv[2] ?? '') + '\\n');\n");
  writeFileSync(join(root, 'pdd.json'), JSON.stringify({ code: { commands: { 'prompts/app.prompt.md': 'node app.mjs' } } }));
  writeFileSync(join(root, 'prompts/app.prompt.md'), '# App\n\nEchoes its first argument.\n');
  const criteria = Array.from({ length: K }, (_, i) => ({ id: `AC${i + 1}`, text: `Handles case ${i + 1}.` }));
  writeFileSync(join(root, 'user_stories/multi.md'), '# Multi\n\n## Acceptance criteria\n\n' + criteria.map((c, i) => `${i + 1}. ${c.text}`).join('\n') + '\n');
  for (let i = 0; i < K; i++) {
    writeFileSync(join(root, `tests/multi.c${String(i + 1).padStart(2, '0')}.json`), JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/multi.md',
      criteria,
      initial_world: {},
      simulation: {},
      steps: [{
        step_id: `s${i + 1}`,
        entry_path: 'prompts/app.prompt.md',
        operation: 'main',
        input: { argv: [`v${i + 1}`] },
        checks: [{ criterion_id: `AC${i + 1}`, target: 'result', path: '/stdout', op: 'equals', value: `v${i + 1}\n` }],
      }],
    }));
  }
  commitAll(root);

  let preflightCalls = 0;
  const countingPreflight = args => {
    preflightCalls++;
    return preflight(args);
  };
  const started = Date.now();
  const res = await executeCodeTestReport({ root, words: ['multi'], dry: true }, { preflight: countingPreflight });
  const elapsedMs = Date.now() - started;
  assert.equal(res.error, null);
  assert.equal(res.runs.length, K);
  assert.equal(preflightCalls, 1, `Expected 1 batched preflight call for K=${K} siblings, got ${preflightCalls}`);
  assert.ok(elapsedMs < 5000, `Expected fast linear batch preflight (<5000ms), took ${elapsedMs}ms`);
});
