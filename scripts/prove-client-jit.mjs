#!/usr/bin/env node
// End-to-end Client JIT proof: this repository's runtime-jit host plus the real Runtime Client
// (prepareClientJit, createArtifactInventory, executeArtifact) against a loopback HTTP server
// that speaks Client JIT v1. No model call and no network outside 127.0.0.1.
//
//   PDD_RUNTIME_CLIENT_PATH=/path/to/runtime-client node scripts/prove-client-jit.mjs [--json]

import { execFile } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, symlinkSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:http';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { setTimeout as sleep } from 'node:timers/promises';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { promisify } from 'node:util';
import { createClientJitHost, loadRuntimeClient, operationTarget } from '../runtime-jit/bridge.mjs';
import { findExecutable, parseJson, stringifyJson } from '../runtime-jit/module-host.mjs';
import { startHostedServer } from '../test/helpers/client-jit-server.mjs';
import { captureRepository, discoverOperations } from '../runtime-jit/operations.mjs';
import { makeRepo, PROMPT, RULE, scenario, SCENARIO, SOURCE, VECTORS, write } from '../test/helpers/client-jit-repo.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
const BRIDGE = join(HERE, '..', 'runtime-jit', 'bridge.mjs');
const OWNER = 'prove-owner';
const run = promisify(execFile);

async function node(args, options) {
  try {
    const { stdout, stderr } = await run(process.execPath, args, { encoding: 'utf8', timeout: 60_000, ...options });
    return { status: 0, stdout, stderr };
  } catch (error) {
    return { status: error.code ?? null, stdout: error.stdout ?? '', stderr: error.stderr ?? '' };
  }
}

// ---------------------------------------------------------------------------
// Loopback Runtime server with the Client JIT v1 routes that a Check uses.
// ---------------------------------------------------------------------------
export async function startRuntimeServer(runtime, { projectId, interpretReady = true }) {
  const protocol = runtime.protocol;
  const state = {
    sources: new Map(), sessions: new Map(), checks: [], hostedInterpretations: 0, coldScopes: [], hints: [],
  };
  function hintsFor(sourceDigest) {
    const sources = state.sources.get(sourceDigest);
    return discoverOperations({ sources }).map(row => ({
      version: 1, project_id: projectId, source_digest: sourceDigest,
      target: operationTarget(protocol, row, sources), policy_version: 'pdd-client-jit-host-1',
      eligible_runs: 2, window_s: 300, expires_at: new Date(Date.now() + 60_000).toISOString(),
    })).filter(hint => protocol.validateRecord('compile_hint', hint));
  }
  // The hosted interpreter stand-in: each step is one counted hosted AI call.
  function interpret(step) {
    state.hostedInterpretations++;
    return step.operation === 'increment' ? step.input.value + 1 : null;
  }
  const routes = async (method, path, headers, body) => {
    if (method === 'GET' && path === '/v1/version') {
      const jit = headers['x-pdd-features'] === 'client-jit-v1';
      return [200, { interpreter_only_host: jit, client_root_interpret_ready: jit && interpretReady }];
    }
    if (method === 'POST' && path === '/v1/sources') {
      const sources = body.sources.map(file => ({ path: file.path, bytes: Buffer.from(file.base64, 'base64') }));
      state.sources.set(headers['x-source-sha256'], sources);
      return [200, { source_sha256: headers['x-source-sha256'] }];
    }
    if (method === 'POST' && path === '/v1/client-jit/sessions') {
      if (body.manifest_digest !== protocol.manifestDigest(body.targets)) return [422, { error: { code: 'manifest-digest' } }];
      if (body.root_owner === 'server' && !state.sources.has(body.source_digest)) return [409, { error: { code: 'source-not-admitted' } }];
      const session = { ...body, session_id: randomUUID(), epoch: 1, interpreter_only_host: true,
        expires_at: new Date(Date.now() + 120_000).toISOString() };
      if (!protocol.validateRecord('session_capabilities', session)) return [422, { error: { code: 'session-invalid' } }];
      state.sessions.set(session.session_id, session);
      if (body.root_owner === 'server' && !body.targets.length) state.coldScopes.push(session.session_id);
      return [201, session];
    }
    if (method === 'GET' && /^\/v1\/client-jit\/sessions\/[^/]+\/pending$/.test(path)) return [200, { call: null }];
    if (method === 'GET' && path.startsWith('/v1/client-jit/hints')) {
      const query = new URL(path, 'http://127.0.0.1').searchParams;
      return [200, { compile_hints: hintsFor(query.get('source_digest')), next: null }];
    }
    if (method === 'POST' && path === '/v1/check') {
      state.checks.push(body);
      if (!state.sources.has(body.source_sha256)) return [404, { error: { code: 'source-not-found' } }];
      const passed = body.scenario.steps.every(step => step.checks.every(check =>
        check.op === 'equals' && interpret(step) === check.value));
      const hints = hintsFor(body.source_sha256);
      state.hints.push(...hints);
      return [200, { state: passed ? 'passed' : 'failed', result: { report: { compile_hints: hints } } }];
    }
    return [404, { error: { code: 'not-found' } }];
  };
  const server = createServer(async (request, response) => {
    const chunks = [];
    for await (const chunk of request) chunks.push(chunk);
    const text = Buffer.concat(chunks).toString('utf8');
    let status = 400;
    let payload = { error: { code: 'bad-request' } };
    try { [status, payload] = await routes(request.method, request.url, request.headers, text ? parseJson(text) : null); }
    catch { /* keep the 400 */ }
    response.writeHead(status, { 'content-type': 'application/json' });
    response.end(stringifyJson(payload));
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  return { origin: 'http://127.0.0.1:' + server.address().port, state, close: () => new Promise(resolve => server.close(resolve)) };
}

function clientPorts(origin) {
  return {
    owner: () => OWNER, now: Date.now, newId: randomUUID,
    sleep: (ms, signal) => sleep(ms, undefined, { signal }).catch(() => {}),
    async request({ method, path, body, headers = {}, signal }) {
      const response = await fetch(origin + path, {
        method, signal, headers: { ...headers, ...(body === undefined ? {} : { 'content-type': 'application/json' }) },
        body: body === undefined ? undefined : stringifyJson(body),
      });
      const text = await response.text();
      return { status: response.status, json: text ? parseJson(text) : null };
    },
  };
}

// One Check the way the Runtime Client host runs it: local client root when a pinned artifact covers
// the Story, otherwise upload the capture, open the observation scope and ask the hosted interpreter.
export async function runCheck(runtime, host, origin, root) {
  const capture = captureRepository(root);
  const ports = clientPorts(origin);
  const signal = AbortSignal.timeout(60_000);
  // prepareClientJit and open() return null when the server is not ready for Client JIT: use the hosted path.
  const jit = await runtime.entrypoints.prepareClientJit({ config: host.config, capture, origin, signal }, ports);
  try {
    const session = jit && await jit.localCheck(SCENARIO) ? await jit.open('client', signal) : null;
    if (session) {
      const { root: pointer, scenario: story } = await jit.root(session, SCENARIO);
      const outcome = await pointer.check(story);
      const receipt = runtime.entrypoints.localCheckReceipt(outcome);
      return { route: 'client', state: outcome.state, capture, kinds: receipt.steps.flatMap(step =>
        step.call_tree.flatMap(call => call.attempts.map(attempt => attempt.execution_kind))) };
    }
    const upload = await ports.request({
      method: 'POST', path: '/v1/sources', headers: { 'x-source-sha256': capture.sha256 },
      body: { sources: capture.sources.map(file => ({ path: file.path, base64: Buffer.from(file.bytes).toString('base64') })) },
    });
    const scope = jit ? await jit.open('server', signal, { admitCheckSource: async () => upload.status === 200 }) : null;
    const answer = await ports.request({
      method: 'POST', path: '/v1/check',
      body: { source_sha256: capture.sha256, client_jit_session_id: scope?.capabilities?.session_id,
        scenario: parseJson(readFileSync(join(root, SCENARIO), 'utf8')) },
    });
    jit?.observe(answer.json, SCENARIO);
    return { route: 'hosted', state: answer.json.state, capture, scope: scope?.capabilities?.session_id ?? null, kinds: ['hosted-interpreter'] };
  } finally {
    await jit?.close();
  }
}

// ---------------------------------------------------------------------------
// Option A: `bridge.mjs test` runs the hosted + local loop through the Runtime Client's own Check path.
// ---------------------------------------------------------------------------
const TOKEN = 'loopback-token-never-print-4f2c';
const PRIVATE = ['PDD_RUNTIME_TOKEN', 'GH_TOKEN', 'GITHUB_TOKEN', 'PDD_AUTH_TOKEN', 'PDD_RUNTIME_URL', 'PDD_JIT_MODE'];

function script(file, lines) {
  writeFileSync(file, ['#!' + process.execPath, ...lines].join('\n'));
  chmodSync(file, 0o755);
}

// A plain PDD repo for the real Check path: Story vectors only, an approved interface, no sim-ast block (the
// local agent compiles it), committed to Git. PATH holds only a fake gh, a fake claude, python3, git and tar.
async function hostedRepo(runtime, work) {
  const root = makeRepo(join(work, 'hosted'));
  rmSync(join(root, 'test', 'client-jit'), { recursive: true, force: true });
  const { format } = await import(pathToFileURL(join(runtime.dir, 'src', 'index.mjs')).href);
  let text = readFileSync(join(root, PROMPT), 'utf8').replace(/```sim-ast[\s\S]*?```\n\n/, '')
    .replace('{"entries"', '{"status":"draft","prose_sha256":"' + '0'.repeat(64) + '","entries"');
  write(root, PROMPT, text.replace('0'.repeat(64), format.proseSha256(text)));
  const git = findExecutable('git');
  for (const args of [['init', '-q'], ['add', '-A'], ['-c', 'user.email=prove@example.com', '-c', 'user.name=prove', 'commit', '-qm', 'init']]) {
    await run(git, args, { cwd: root });
  }
  const bin = join(work, 'bin');
  mkdirSync(bin);
  for (const name of ['python3', 'git', 'tar']) symlinkSync(findExecutable(name), join(bin, name));
  const agentLog = join(work, 'agent.log');
  script(join(bin, 'gh'), ["process.stdout.write(process.argv[2] === 'api' ? 'prove 4242\\n' : '');"]);
  script(join(bin, 'claude'), [
    "const fs = require('node:fs');",
    'const leaked = ' + JSON.stringify(PRIVATE) + '.filter(name => process.env[name] !== undefined);',
    "process.stdin.resume(); process.stdin.on('end', () => {",
    '  fs.appendFileSync(' + JSON.stringify(agentLog) + ', JSON.stringify({ leaked, cwd: process.cwd() }) + "\\n");',
    '  process.stdout.write(' + JSON.stringify(JSON.stringify({ schema_version: 'prompt-runtime.sim-ast.v1', vm_version: '1',
      classification: 'compilable', operations: { increment: { mode: 'ast', entry_fn: 'increment' } }, python_source: SOURCE })) + ');',
    '});',
  ]);
  const agentCalls = () => { try { return readFileSync(agentLog, 'utf8').trim().split('\n').map(line => JSON.parse(line)); } catch { return []; } };
  return { root, bin, agentCalls };
}

export async function proveOptionA(runtime, work) {
  const projectId = 'loopback-project';
  const { root, bin, agentCalls } = await hostedRepo(runtime, work);
  const server = await startHostedServer(runtime, { projectId });
  const stateDir = join(work, 'option-a-state');
  const env = {
    HOME: join(work, 'home'), PATH: bin, PDD_STATE_DIR: stateDir, PDD_JIT_WORKSPACE: root, PDD_JIT_PROJECT_ID: projectId,
    PDD_RUNTIME_CLIENT_PATH: runtime.dir, PDD_RUNTIME_URL: server.origin, PDD_RUNTIME_TOKEN: TOKEN,
  };
  const outputs = [];
  const bridge = async (...args) => {
    const result = await node([BRIDGE, ...args, '--json'], { cwd: root, env, timeout: 120_000 });
    outputs.push(result.stdout, result.stderr);
    let json = null;
    try { json = parseJson(result.stdout); } catch { /* reported below */ }
    return { status: result.status, json, stderr: result.stderr };
  };
  const steps = [];
  const record = (name, ok, details) => { steps.push({ step: name, ok: !!ok, ...details }); return ok; };
  const routes = result => result.json?.rows?.map(row => row.route + ':' + row.state) ?? [result.json?.error?.code ?? result.stderr.slice(-300)];
  const kinds = result => result.json?.rows?.flatMap(row => row.steps.map(step => step.execution_kind)) ?? [];
  try {
    // 1. Two cold runs: the hosted interpreter answers and the server records demand.
    const first = await bridge('test');
    const second = await bridge('test');
    const cold = await bridge('status');
    record('cold-runs-hosted', first.status === 0 && second.status === 0 &&
      [...routes(first), ...routes(second)].every(item => item === 'hosted:passed') && server.state.checks === 2 &&
      server.state.hints === 0 && cold.json?.percent_compiled === 0, {
      routes: [...routes(first), ...routes(second)], hosted_checks: server.state.checks, percent_compiled: cold.json?.percent_compiled,
    });

    // 2. The third run gets a compile hint: the local agent compiles, the VM validates, SQLite stores it.
    const third = await bridge('test');
    const warmStatus = await bridge('status');
    const mode = (statSync(join(stateDir, 'client-jit', 'inventory.sqlite')).mode & 0o777).toString(8);
    record('hint-compiles-locally', third.status === 0 && server.state.hints === 1 && agentCalls().length === 1 &&
      warmStatus.json?.percent_compiled === 100 && warmStatus.json?.ai_generations === 1 && mode === '600', {
      route: routes(third), hints: server.state.hints, agent_calls: agentCalls().length,
      percent_compiled: warmStatus.json?.percent_compiled, ai_generations: warmStatus.json?.ai_generations, inventory_mode: mode,
    });

    // 3. Same input: the step runs on this machine; the hosted interpreter gets nothing.
    let checks = server.state.checks;
    let interpreted = server.state.hostedInterpretations;
    const same = await bridge('test');
    record('warm-same-input-local', same.status === 0 && routes(same).every(item => item === 'client:passed') &&
      kinds(same).every(kind => kind === 'local-jit') && server.state.checks === checks &&
      server.state.hostedInterpretations === interpreted, {
      route: routes(same), execution_kinds: kinds(same), hosted_checks_added: server.state.checks - checks,
      hosted_ai_calls_added: server.state.hostedInterpretations - interpreted,
    });

    // 4. A new Story input still runs locally: the artifact is validated again on this machine, 0 AI calls.
    write(root, SCENARIO, scenario(41, 42));
    checks = server.state.checks;
    interpreted = server.state.hostedInterpretations;
    const fresh = await bridge('test');
    record('new-story-input-local', fresh.status === 0 && routes(fresh).every(item => item === 'client:passed') &&
      kinds(fresh).every(kind => kind === 'local-jit') && server.state.checks === checks &&
      server.state.hostedInterpretations === interpreted && agentCalls().length === 1, {
      route: routes(fresh), execution_kinds: kinds(fresh), hosted_ai_calls_added: server.state.hostedInterpretations - interpreted,
      agent_calls: agentCalls().length,
    });

    // 5. A one-word contract edit: the stale artifact is cleared and the run falls back to the hosted server.
    write(root, RULE, '# Increment rule\n\nAdd one to the input, a whole number.\n');
    checks = server.state.checks;
    const edited = await bridge('test');
    const after = await bridge('status');
    record('edit-falls-back-hosted', edited.status === 0 && routes(edited).every(item => item === 'hosted:passed') &&
      server.state.checks === checks + 1 && after.json?.percent_compiled === 0 && after.json?.invalidated >= 1, {
      route: routes(edited), hosted_checks_added: server.state.checks - checks, percent_compiled: after.json?.percent_compiled,
      invalidated: after.json?.invalidated,
    });

    // 6. --offline makes no network call.
    const requests = server.state.requests;
    const offline = await bridge('test', '--offline');
    record('offline-no-network', offline.json?.mode === 'offline' && server.state.requests === requests, {
      mode: offline.json?.mode, exit: offline.status, requests_added: server.state.requests - requests,
    });

    // 7. The token reaches only the server, never output, the agent or the sandbox.
    const leaks = outputs.filter(text => text.includes(TOKEN)).length;
    record('token-stays-private', leaks === 0 && agentCalls().every(call => !call.leaked.length) &&
      server.state.authorization.has('Bearer ' + TOKEN), {
      outputs_with_token: leaks, agent_env_leaks: agentCalls().flatMap(call => call.leaked), server_saw_token: server.state.authorization.has('Bearer ' + TOKEN),
    });
    return steps;
  } finally {
    await server.close();
  }
}

function inventoryRecords(cache, workspace) {
  return cache.transact(workspace, state => Object.values(state.records ?? {}).filter(entry => entry.record)
    .map(entry => ({ record: entry.record, bytes: state.blobs?.[entry.record.artifact_digest] })));
}

async function prove({ runtimeClientPath }) {
  const runtime = await loadRuntimeClient();
  if (!runtime) return { proved: false, reason: 'runtime-client-unavailable', steps: [] };
  const work = mkdtempSync(join(tmpdir(), 'pdd-prove-jit-'));
  const root = makeRepo(join(work, 'repo'));
  // Vectors come from the Story scenario only, as in a plain PDD repo: each new input changes them.
  rmSync(join(root, VECTORS));
  const stateDir = join(work, 'state');
  const workspace = 'prove-workspace';
  const projectId = 'prove-project';
  const server = await startRuntimeServer(runtime, { projectId });
  const steps = [];
  const record = (name, ok, details) => { steps.push({ step: name, ok: !!ok, ...details }); return ok; };
  let host;
  try {
    host = await createClientJitHost({ root, stateDir, workspace, projectId, runtime });
    const generations = () => host.cache.counters(workspace).generations ?? 0;
    const revalidations = () => host.cache.counters(workspace).revalidations ?? 0;

    // 1. Cold Check: hosted interpreter, empty observation scope, compile hint.
    const cold = await runCheck(runtime, host, server.origin, root);
    record('cold-check-records-demand', cold.route === 'hosted' && cold.state === 'passed' &&
      server.state.coldScopes.length === 1 && server.state.hints.length >= 1 && server.state.hostedInterpretations === 1, {
      route: cold.route, state: cold.state, cold_scopes: server.state.coldScopes.length, hints: server.state.hints.length,
      hosted_ai_calls: server.state.hostedInterpretations,
    });

    // 2. The hint drove generateAndValidate; the artifact is in SQLite.
    const afterCold = host.cache.status(workspace).workspaces[0];
    const mode = (statSync(host.cache.path).mode & 0o777).toString(8);
    record('generate-validate-persists', afterCold.artifacts === 1 && generations() === 1 && mode === '600', {
      artifacts: afterCold.artifacts, generations: generations(), inventory_mode: mode,
    });

    // 3. A fresh Story input runs on this machine: the stored artifact is validated again locally (0 AI calls).
    write(root, SCENARIO, scenario(4, 5));
    const checksBefore = server.state.checks.length;
    const local = await runCheck(runtime, host, server.origin, root);
    record('changed-input-runs-locally', local.route === 'client' && local.state === 'passed' &&
      local.kinds.every(kind => kind === 'local-jit') && server.state.checks.length === checksBefore &&
      server.state.hostedInterpretations === 1 && generations() === 1 && revalidations() === 1, {
      route: local.route, state: local.state, execution_kinds: local.kinds, generations: generations(), revalidations: revalidations(),
      hosted_checks_added: server.state.checks.length - checksBefore, hosted_ai_calls: server.state.hostedInterpretations,
    });

    // 4. A contract edit changes the semantic digest: the old artifact is refused, then dropped and rebuilt.
    write(root, RULE, '# Increment rule\n\nAdd one to the input, a whole number.\n');
    const edited = captureRepository(root);
    const row = discoverOperations({ sources: edited.sources }).find(item => item.path === PROMPT);
    const newTarget = operationTarget(runtime.protocol, row, edited.sources);
    const [old] = inventoryRecords(host.cache, workspace);
    const refusal = await runtime.localHost.executeArtifact(
      { ...old.record, bytes: Buffer.from(old.bytes, 'base64') },
      { target: newTarget, input: { value: 1 }, deadline_at: new Date(Date.now() + 10_000).toISOString() },
      {}, host.moduleHost, { now: Date.now, timeMs: 5000, outputBytes: 65536, memoryBytes: 64 * 1024 * 1024 });
    const stale = await runCheck(runtime, host, server.origin, root);
    const [fresh] = inventoryRecords(host.cache, workspace);
    record('edit-refuses-and-invalidates-stale', refusal.status === 'refused' && refusal.error.code === 'artifact-mismatch' &&
      stale.route === 'hosted' && old.record.target.semantic_digest !== newTarget.semantic_digest &&
      fresh?.record.target.semantic_digest === newTarget.semantic_digest &&
      host.cache.status(workspace).workspaces[0].artifacts === 1 && generations() === 2, {
      stale_refusal: refusal.status + ':' + refusal.error.code, route_after_edit: stale.route,
      artifacts: host.cache.status(workspace).workspaces[0].artifacts, generations: generations(),
    });
    host.close();
    host = null;

    // 5. A new process reopens the same SQLite inventory and runs locally with 0 new generations.
    write(root, SCENARIO, scenario(7, 8));
    const hostedBefore = server.state.hostedInterpretations;
    const child = await node([fileURLToPath(import.meta.url), '--child'], {
      env: { ...process.env, PDD_RUNTIME_CLIENT_PATH: runtimeClientPath ?? process.env.PDD_RUNTIME_CLIENT_PATH ?? '',
        PROVE_ROOT: root, PROVE_STATE: stateDir, PROVE_WORKSPACE: workspace, PROVE_PROJECT: projectId, PROVE_ORIGIN: server.origin },
    });
    let restarted = null;
    try { restarted = JSON.parse(child.stdout.trim().split('\n').at(-1)); } catch { /* reported below */ }
    const status = await node([BRIDGE, 'status', '--json', '--root', root, '--state-dir', stateDir,
      '--workspace', workspace, '--project-id', projectId], { env: process.env });
    let thermometer = null;
    try { thermometer = JSON.parse(status.stdout); } catch { /* reported below */ }
    record('restart-keeps-inventory', child.status === 0 && restarted?.route === 'client' && restarted.state === 'passed' &&
      restarted.kinds.every(kind => kind === 'local-jit') && restarted.generations === 2 &&
      server.state.hostedInterpretations === hostedBefore && thermometer?.percent_compiled === 100, {
      child_exit: child.status, route: restarted?.route, state: restarted?.state, execution_kinds: restarted?.kinds,
      generations: restarted?.generations, percent_compiled: thermometer?.percent_compiled,
      ai_calls_saved: thermometer?.ai_calls_saved, ...(child.status === 0 ? {} : { stderr: child.stderr.slice(-400) }),
    });
    // 6. Option A through `bridge.mjs test`. It needs the Runtime Client's Check entry (a source checkout).
    if (existsSync(join(runtime.dir, 'src', 'runtime-seam.mjs'))) {
      for (const item of await proveOptionA(runtime, work)) steps.push({ ...item, step: 'option-a:' + item.step });
    } else {
      record('option-a', false, { reason: 'This Runtime Client has no hosted Check entry (src/runtime-seam.mjs).' });
    }
    return {
      proved: steps.every(step => step.ok), runtime_client: { source: runtime.source, version: runtime.version },
      hosted_ai_calls: server.state.hostedInterpretations, hosted_checks: server.state.checks.length, steps,
    };
  } finally {
    host?.close();
    await server.close();
    rmSync(work, { recursive: true, force: true });
  }
}

async function child() {
  const runtime = await loadRuntimeClient();
  const env = process.env;
  const host = await createClientJitHost({
    root: env.PROVE_ROOT, stateDir: env.PROVE_STATE, workspace: env.PROVE_WORKSPACE, projectId: env.PROVE_PROJECT, runtime,
  });
  try {
    const result = await runCheck(runtime, host, env.PROVE_ORIGIN, env.PROVE_ROOT);
    process.stdout.write(JSON.stringify({ route: result.route, state: result.state, kinds: result.kinds,
      generations: host.cache.counters(env.PROVE_WORKSPACE).generations ?? 0 }) + '\n');
  } finally {
    host.close();
  }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (process.argv.includes('--child')) {
    await child();
  } else {
    const result = await prove({ runtimeClientPath: process.env.PDD_RUNTIME_CLIENT_PATH });
    if (process.argv.includes('--json')) {
      process.stdout.write(JSON.stringify(result, null, 2) + '\n');
    } else {
      if (!result.runtime_client) process.stdout.write('Not proved: the Runtime Client is not available. Set PDD_RUNTIME_CLIENT_PATH.\n');
      for (const step of result.steps) {
        const { step: name, ok, ...details } = step;
        process.stdout.write((ok ? 'PASS ' : 'FAIL ') + name + ' ' + JSON.stringify(details) + '\n');
      }
      process.stdout.write(result.proved ? 'Proved: Client JIT host end to end.\n' : 'Not proved.\n');
    }
    process.exitCode = result.proved ? 0 : result.runtime_client ? 1 : 5;
  }
}
