// A loopback hosted Runtime server for the real Runtime Client Check path (lint, check, runs, sources and
// the Client JIT v1 routes). Its hosted interpreter runs `increment` (value + 1) and counts each step as one
// hosted AI call. After `hintAfter` hosted Checks of one operation it sends a compile hint.
import { spawnSync } from 'node:child_process';
import { createHash, randomUUID } from 'node:crypto';
import { createServer } from 'node:http';
import { operationTarget } from '../../runtime-jit/bridge.mjs';
import { parseJson, stringifyJson } from '../../runtime-jit/module-host.mjs';
import { discoverOperations } from '../../runtime-jit/operations.mjs';

const ENGINE = 'eae2202a68d00ab762fcbbf1eba0d8607a132a15';
const sha = bytes => createHash('sha256').update(bytes).digest('hex');

function untar(tar) {
  const listing = spawnSync('tar', ['-tf', '-'], { input: tar, encoding: 'utf8' });
  return listing.stdout.split('\n').filter(path => path && !path.endsWith('/')).map(path =>
    ({ path, bytes: spawnSync('tar', ['-xOf', '-', path], { input: tar, maxBuffer: tar.length + 1024 }).stdout }));
}

function capabilities(sources, path) {
  const scenario = sources.find(source => source.path === path);
  const doc = JSON.parse(scenario.bytes.toString('utf8'));
  return {
    schema_version: 'prompt-runtime.program-capabilities.v1', capability_version: 'program-capabilities.v1@' + ENGINE,
    engine_build: ENGINE, complete: true, verdict: 'supported',
    source: { scenario_sha256: sha(scenario.bytes), closure_sha256: 'c'.repeat(64),
      files: sources.map(source => ({ path: source.path, sha256: sha(source.bytes) })).sort((a, b) => a.path < b.path ? -1 : 1) },
    operations: (doc.steps ?? []).map(step => ({
      selection: { step_id: step.step_id, node_id: step.operation, prompt_path: step.entry_path, operation: step.operation },
      feature: 'ordinary', binding_kind: 'none', resource_mode: 'simulated', evaluator_mode: 'default',
      execution_mode: 'ordinary', verdict: 'supported', reason_code: 'supported',
    })),
    edges: [], diagnostics: [], provider_calls: 0, resource_calls: 0,
  };
}

export async function startHostedServer(runtime, { projectId, policyVersion = 'pdd-client-jit-host-1', hintAfter = 2 } = {}) {
  const { protocol } = runtime;
  const state = {
    sources: new Map(), sessions: new Map(), jobs: new Map(), checks: 0, hostedInterpretations: 0, hints: 0,
    clientSessions: 0, demand: new Map(), authorization: new Set(), unknown: [], requests: 0,
  };
  const interpret = (operation, input) => {
    state.hostedInterpretations++;
    return operation === 'increment' ? input.value + 1 : null;
  };
  const job = (id, command, jobState, result = null, calls = 0) => ({
    requestId: id, id, command, state: jobState, engine_sha: ENGINE, result,
    usage: { calls, model: 'unknown', requested_model: 'loopback', seconds: 0.1, input_tokens: calls ? 100 : 'unknown',
      output_tokens: calls ? 10 : 'unknown' },
    report_url: null,
  });
  function hintsFor(sources, sourceDigest) {
    return discoverOperations({ sources }).map(row => ({
      version: 1, project_id: projectId, source_digest: sourceDigest, target: operationTarget(protocol, row, sources),
      policy_version: policyVersion, eligible_runs: hintAfter, window_s: 300, expires_at: new Date(Date.now() + 60_000).toISOString(),
    })).filter(hint => protocol.validateRecord('compile_hint', hint));
  }
  function check(request, sources) {
    state.checks++;
    const scenarioFile = sources.find(source => source.path === request.test_path) ??
      sources.find(source => { try { return JSON.parse(source.bytes).steps; } catch { return false; } });
    const scenario = JSON.parse(scenarioFile.bytes.toString('utf8'));
    const checks = scenario.steps.flatMap(step => {
      const actual = interpret(step.operation, step.input);
      return step.checks.map(item => ({ criterion_id: item.criterion_id, target: item.target, path: item.path, op: item.op,
        expected: item.value, actual, passed: item.op === 'equals' && actual === item.value }));
    });
    const passed = checks.every(item => item.passed);
    const result = {
      exitCode: passed ? 0 : 1, outcome: passed ? 'Pass' : 'Fail', refusals: [], who: null,
      why: passed ? 'All checked criteria passed.' : 'Checks failed.', next_step: null,
      report: { samples: [{ sample: 1, steps: [{ checks }] }], evaluation: { requested_model: 'loopback' },
        criterion_results: [...new Set(checks.map(item => item.criterion_id))].map(id =>
          ({ criterion_id: id, status: checks.every(item => item.criterion_id !== id || item.passed) ? 'passed' : 'failed' })) },
    };
    // Demand per target: after hintAfter hosted Checks the server asks the client to compile.
    const hints = hintsFor(sources, request.source_sha256).filter(hint => {
      const key = hint.target.path + '#' + hint.target.operation + '#' + hint.target.semantic_digest;
      state.demand.set(key, (state.demand.get(key) ?? 0) + 1);
      return state.demand.get(key) > hintAfter;
    });
    state.hints += hints.length;
    if (hints.length) result.report.compile_hints = hints;
    return job(request.requestId, 'check', passed ? 'passed' : 'failed', result, scenario.steps.length);
  }
  async function route(entry) {
    const path = entry.url.split('?')[0];
    if (path === '/v1/version') {
      return [200, entry.headers['x-pdd-features'] === 'client-jit-v1'
        ? { interpreter_only_host: true, client_root_interpret_ready: true } : {}];
    }
    if (path === '/v1/capacity') return [404, { error: { code: 'not-found' } }];
    if (path === '/v1/sources' && entry.method === 'POST') {
      const digest = sha(entry.tar);
      state.sources.set(digest, untar(entry.tar));
      return [200, { source_sha256: digest }];
    }
    if (path === '/v1/lint' && entry.method === 'POST') {
      const sources = untar(entry.tar);
      const tests = sources.filter(source => { try { return JSON.parse(source.bytes).schema_version === 'prompt-runtime.program-scenario.v1'; } catch { return false; } })
        .map(({ path: name }) => ({ path: name, verdict: 'passed', capabilities: capabilities(sources, name) }));
      const prompts = sources.filter(source => source.path.endsWith('.prompt.md'))
        .map(source => ({ path: source.path, state: 'approved', admission_state: 'approved', interface: { calls: [] } }));
      const reply = job(entry.request.requestId, 'lint', 'passed', { exitCode: 0, refusals: [],
        capabilities: tests.map(item => ({ path: item.path, report: item.capabilities })), capabilities_complete: true,
        report: { verdict: 'passed', lint: { complete: true, tests }, program: { prompts, refused_prompts: [] } } });
      state.jobs.set(reply.id, reply);
      return [200, reply];
    }
    if (path === '/v1/check' && entry.method === 'POST') {
      const request = entry.request ?? entry.json;
      const sources = entry.tar ? untar(entry.tar) : state.sources.get(request.source_sha256) ?? [];
      if (!entry.tar) state.sources.set(request.source_sha256, sources);
      const reply = check(request, sources);
      state.jobs.set(reply.id, reply);
      return [200, reply];
    }
    if (path.startsWith('/v1/runs/') && entry.method === 'GET') {
      const reply = state.jobs.get(decodeURIComponent(path.split('/')[3]));
      return reply ? [200, reply] : [404, { error: { code: 'not-found' } }];
    }
    if (path === '/v1/client-jit/sessions' && entry.method === 'POST') {
      if (entry.json.manifest_digest !== protocol.manifestDigest(entry.json.targets)) return [422, { error: { code: 'manifest-digest' } }];
      const session = { ...entry.json, session_id: randomUUID(), epoch: 1, interpreter_only_host: true,
        expires_at: new Date(Date.now() + 120_000).toISOString() };
      if (!protocol.validateRecord('session_capabilities', session)) return [422, { error: { code: 'session-invalid' } }];
      state.sessions.set(session.session_id, session);
      if (session.root_owner === 'client') state.clientSessions++;
      return [201, session];
    }
    if (path.endsWith('/pending')) return [200, { call: null }];
    if (path.endsWith('/revoke') && entry.method === 'POST') return [200, { revoked: true }];
    if (path.endsWith('/interpret') && entry.method === 'POST') {
      const call = entry.json;
      const session = state.sessions.get(path.split('/').at(-2));
      return [200, {
        version: 1, session_id: call.session_id, epoch: call.epoch, run_id: call.run_id, call_id: call.call_id,
        attempt_id: call.attempt_id, request_digest: protocol.requestDigest(call), status: 'returned',
        result: interpret(call.target.operation, call.input),
        receipt: { version: 1, call_id: call.call_id, target: call.target, execution_kind: 'hosted-interpreter',
          executor_version: 'loopback-interpreter', source_digest: session?.source_digest, effect_ids: [] },
      }];
    }
    if (path === '/v1/client-jit/hints') return [200, { compile_hints: [], next: null }];
    state.unknown.push(entry.method + ' ' + path);
    return [404, { error: { code: 'not-found' } }];
  }
  const server = createServer(async (req, res) => {
    const chunks = [];
    for await (const chunk of req) chunks.push(chunk);
    const body = Buffer.concat(chunks);
    const entry = { method: req.method, url: req.url, headers: req.headers };
    state.requests++;
    if (req.headers.authorization) state.authorization.add(req.headers.authorization);
    const type = String(req.headers['content-type'] ?? '');
    try {
      if (req.method === 'POST' && type.startsWith('application/json')) entry.json = parseJson(body.toString('utf8'));
      else if (req.method === 'POST' && type.startsWith('application/x-tar')) entry.tar = body;
      else if (req.method === 'POST' && type.startsWith('multipart/form-data')) {
        const form = await new Request('http://loopback/', { method: 'POST', headers: { 'content-type': type }, body }).formData();
        entry.request = parseJson(await form.get('request').text());
        entry.tar = Buffer.from(await form.get('source').arrayBuffer());
      }
      const [status, payload] = await route(entry);
      res.writeHead(status, { 'content-type': 'application/json' });
      res.end(stringifyJson(payload));
    } catch (error) {
      state.unknown.push('error ' + req.method + ' ' + req.url + ': ' + error.message);
      res.writeHead(400, { 'content-type': 'application/json' });
      res.end(JSON.stringify({ error: { code: 'bad-request' } }));
    }
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  return {
    origin: 'http://127.0.0.1:' + server.address().port, state,
    close: () => new Promise(resolve => { server.closeAllConnections(); server.close(resolve); }),
  };
}
