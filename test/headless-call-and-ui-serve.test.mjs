import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  planHeadlessCall,
  redactHostedOutput,
  redactHostedString,
  runHeadlessCall,
  sanitizePublicUsage,
} from '../runtime-jit/headless-call.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
const RUNNER_PATH = join(HERE, '..', 'runtime-jit', 'runtime-runner.mjs');
import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import {
  UI_BRIDGE_CLIENT_JS,
  analyzePromptForPlainUi,
  classifyPlainUiServe,
  createPlainUiHttpServer,
  maybeServePlainUiTry,
  parsePlainUiServeOptions,
  wrapUiHtmlDocument,
} from '../runtime-jit/plain-ui-serve.mjs';

test('planHeadlessCall validates inputs, exclusivity, prompt paths, and call budget', () => {
  assert.deepEqual(
    planHeadlessCall({ target: 'place-order', operation: 'place_order', json: true }),
    {
      ok: true,
      input_source: 'default',
      fresh: false,
      new_session: false,
      json: true,
      quiet: false,
      exit_code: 0,
    },
  );
  assert.deepEqual(
    planHeadlessCall({
      target: 'place-order',
      operation: 'place_order',
      input_file: 'payload.json',
      prompt: './prompts/orders.prompt.md',
      fresh: true,
      new_session: true,
      quiet: true,
    }),
    {
      ok: true,
      input_source: 'file',
      prompt: 'prompts/orders.prompt.md',
      fresh: true,
      new_session: true,
      json: false,
      quiet: true,
      exit_code: 0,
    },
  );
  assert.deepEqual(
    planHeadlessCall({ target: 'place-order', operation: 'place_order', input_json: '{}', stdin: true }),
    { ok: false, error_code: 'conflicting_input_sources', exit_code: 2 },
  );
  assert.deepEqual(
    planHeadlessCall({ target: 'place-order', operation: 'place_order', prompt: '../secrets.prompt.md' }),
    { ok: false, error_code: 'invalid_prompt_path', exit_code: 2 },
  );
  assert.deepEqual(
    planHeadlessCall({ target: 'place-order', operation: 'place_order', prompt: '/etc/passwd' }),
    { ok: false, error_code: 'invalid_prompt_path', exit_code: 2 },
  );
  assert.deepEqual(
    planHeadlessCall({ target: 'place-order', operation: 'place_order', max_calls: 0 }),
    { ok: false, error_code: 'invalid_max_calls', exit_code: 2 },
  );
  assert.equal(planHeadlessCall({ target: 'place-order', operation: 'place_order', max_calls: 1001 }).ok, true);
  assert.equal(planHeadlessCall({ target: 'place-order', operation: 'place_order', max_calls: 2000 }).ok, true);
  assert.equal(planHeadlessCall({ target: 'place-order', operation: 'place_order', max_calls: 10000 }).ok, true);
  assert.deepEqual(
    planHeadlessCall({ target: 'place-order', operation: 'place_order', max_calls: 10001 }),
    { ok: false, error_code: 'invalid_max_calls', exit_code: 2 },
  );
  assert.deepEqual(
    planHeadlessCall({ target: '', operation: 'place_order' }),
    { ok: false, error_code: 'missing_target_or_operation', exit_code: 2 },
  );
});

test('redactHostedOutput strips hosted session URLs, tokens, and explicit secrets without corrupting business paths', () => {
  const input = {
    msg: 'Open https://runtime.promptdriven.ai/t/secret_tok_1234567890?tab=call',
    customOrigin: 'http://127.0.0.1:8787/t/local_tok_999999',
    businessPath: '/r/releases2024',
    businessUrl: 'https://example.com/t/topic-12345',
    nested: [
      'Bearer tok_abc_9999999',
      'ghp_1234567890abcdef1234567890',
      'https://runtime.promptdriven.ai/r/rep_abcdef123456',
      'https://runtime.promptdriven.ai/s/sess_zyxwvut987654/',
      'custom-secret-value',
    ],
  };
  const redacted = redactHostedOutput(input, ['custom-secret-value'], { origin: 'http://127.0.0.1:8787' });
  const serialized = JSON.stringify(redacted);
  assert.doesNotMatch(serialized, /secret_tok_1234567890/);
  assert.doesNotMatch(serialized, /local_tok_999999/);
  assert.doesNotMatch(serialized, /tok_abc_9999999/);
  assert.doesNotMatch(serialized, /ghp_1234567890/);
  assert.doesNotMatch(serialized, /rep_abcdef123456/);
  assert.doesNotMatch(serialized, /sess_zyxwvut987654/);
  assert.doesNotMatch(serialized, /custom-secret-value/);
  assert.equal(redacted.businessPath, '/r/releases2024');
  assert.equal(redacted.businessUrl, 'https://example.com/t/topic-12345');
  assert.equal(
    redactHostedString('visit https://runtime.promptdriven.ai/t/abcdef1234567890 now'),
    'visit [redacted-session-url] now',
  );
  assert.equal(
    redactHostedString('visit https://runtime.promptdriven.ai/s/abcdef1234567890/ now'),
    'visit [redacted-session-url] now',
  );
});

test('sanitizePublicUsage drops internal model telemetry while keeping public call counters', () => {
  const raw = {
    calls: 1,
    remaining: 399,
    cap: 400,
    used: 1,
    input_tokens: 1000,
    output_tokens: 50,
    actual_model: 'internal-model-x',
    requested_model: 'internal-model-x',
    usage_ledger: {
      actual_model: 'internal-model-x',
      call_records: [{ provider: 'internal-provider', actual_model: 'internal-model-x' }],
    },
  };
  const cleaned = sanitizePublicUsage(raw, {});
  assert.deepEqual(cleaned, {
    calls: 1,
    remaining: 399,
    cap: 400,
    used: 1,
    input_tokens: 1000,
    output_tokens: 50,
  });
  const internal = sanitizePublicUsage(raw, { PDD_INTERNAL_TELEMETRY: '1' });
  assert.equal(internal.actual_model, 'internal-model-x');
});

test('runtime-runner call --json emits valid JSON envelope on early main() rejection', () => {
  const res = spawnSync(process.execPath, [RUNNER_PATH, 'call'], {
    encoding: 'utf8',
    env: {
      PATH: process.env.PATH ?? '',
      PDD_CALL_JSON_MODE: '1',
      PDD_RUNTIME_CLIENT_PATH: '/nonexistent/runtime-client',
      PDD_RUNTIME_PAYLOAD: JSON.stringify({ target: 'orders', operation: 'place_order', json: true }),
    },
  });
  assert.equal(res.status, 5);
  assert.equal(res.stderr, '');
  const parsed = JSON.parse(res.stdout);
  assert.equal(parsed.ok, false);
  assert.equal(parsed.error.code, 'runtime_unavailable');
  assert.match(parsed.error.message, /not installed/i);
});

test('classifyPlainUiServe and analyzePromptForPlainUi route plain-prose UI prompts cleanly', () => {
  assert.deepEqual(
    classifyPlainUiServe({
      has_app_map: false,
      has_http_routes: false,
      has_surfaces: false,
      has_ui_render: true,
      has_ui_controls: false,
    }),
    { mode: 'plain_ui' },
  );
  assert.deepEqual(
    classifyPlainUiServe({
      has_app_map: false,
      has_http_routes: true,
      has_surfaces: false,
      has_ui_render: true,
      has_ui_controls: true,
    }),
    { mode: 'delegate' },
  );
  assert.deepEqual(
    classifyPlainUiServe({
      has_app_map: true,
      has_http_routes: false,
      has_surfaces: false,
      has_ui_render: true,
      has_ui_controls: true,
    }),
    { mode: 'delegate' },
  );
  assert.deepEqual(
    classifyPlainUiServe({
      has_app_map: false,
      has_http_routes: false,
      has_surfaces: true,
      has_ui_render: true,
      has_ui_controls: true,
    }),
    { mode: 'delegate' },
  );
  assert.deepEqual(
    classifyPlainUiServe({
      has_app_map: false,
      has_http_routes: false,
      has_surfaces: false,
      has_ui_render: false,
      has_ui_controls: false,
    }),
    { mode: 'delegate' },
  );

  const uiAnalysis = analyzePromptForPlainUi(
    '# Counter\n\n## Appearance\n![view](views/main.ui.svg)\n\n## Controls\n| Control | Tag#id |\n',
    null,
  );
  assert.equal(uiAnalysis.hasHttpRoutes, false);
  assert.equal(uiAnalysis.hasUiControls, true);

  const httpAnalysis = analyzePromptForPlainUi(
    '# API\n\nHTTP GET /api/orders returns orders.\n',
    null,
  );
  assert.equal(httpAnalysis.hasHttpRoutes, true);
});

test('wrapUiHtmlDocument handles both HTML fragments and full documents', () => {
  const frag = wrapUiHtmlDocument('<main><button id="go">Go</button></main>', { title: 'Demo' });
  assert.match(frag, /<!doctype html>/i);
  assert.match(frag, /<title>Demo<\/title>/);
  assert.match(frag, /<div id="pdd-ui-root"><main><button id="go">Go<\/button><\/main><\/div>/);
  assert.match(frag, /<script src="\/__pdd\/ui\/bridge\.js" defer><\/script>/);

  const full = wrapUiHtmlDocument('<!doctype html><html><body><h1>Hi</h1></body></html>');
  assert.match(full, /<h1>Hi<\/h1><script src="\/__pdd\/ui\/bridge\.js" defer><\/script><\/body>/);
});

test('runHeadlessCall emits pure redacted JSON and proper exit codes without leaking session URLs', async () => {
  let out = '';
  let err = '';
  const stdout = { write(chunk) { out += String(chunk); return true; } };
  const stderr = { write(chunk) { err += String(chunk); return true; } };

  const mod = {
    async readTryOwner(_req, ports) {
      ports.stdout.write('Try ready: https://runtime.promptdriven.ai/t/private_session_token_999999\n');
      return {
        root: '/tmp/repo',
        test: { path: 'tests/orders.json', doc: { steps: [] } },
        record: { id: 'sess-1', origin: 'https://runtime.promptdriven.ai', login: 'dev' },
        model: {
          entries: [
            { entry_path: 'prompts/orders.prompt.md', operation: 'place_order', errors: ['invalid_items'] },
          ],
          calls: { cap: 400, remaining: 399 },
        },
      };
    },
    async runDoorCall(descriptor, input) {
      assert.equal(descriptor.operation, 'place_order');
      assert.equal(descriptor.fresh, true);
      assert.deepEqual(input, { customer: 'Sam' });
      return {
        id: 'run-42',
        replayed: false,
        result: {
          order_id: 'ord-1',
          note: 'never leak https://runtime.promptdriven.ai/t/leaked_secret_123456',
        },
        error: null,
        usage: { calls: 1 },
      };
    },
  };

  const code = await runHeadlessCall({
    mod,
    located: { version: '2.4.1' },
    payload: {
      cwd: '/tmp/repo',
      root: '/tmp/repo',
      target: 'orders',
      operation: 'place_order',
      input: { customer: 'Sam' },
      fresh: true,
      json: true,
    },
    ports: { clientVersion: '0.2.4' },
    stdout,
    stderr,
  });

  assert.equal(code, 0);
  assert.equal(err, '');
  assert.doesNotMatch(out, /private_session_token_999999/);
  assert.doesNotMatch(out, /leaked_secret_123456/);
  const parsed = JSON.parse(out);
  assert.equal(parsed.ok, true);
  assert.equal(parsed.result.order_id, 'ord-1');
  assert.equal(parsed.result.note, 'never leak [redacted-session-url]');
  assert.equal(parsed.run_id, 'run-42');
});

test('createPlainUiHttpServer serves render/handle_event interactively with security guards', async () => {
  const calls = [];
  let out = '';
  let err = '';
  const serveConfig = parsePlainUiServeOptions({
    '--serve': '0',
    '--serve-token': 'top-secret-tok',
    '--allow-origins': 'http://127.0.0.1:4173',
  });

  const handle = await createPlainUiHttpServer({
    promptPath: 'prompts/counter.prompt.md',
    title: 'Counter',
    operations: ['render', 'handle_event'],
    serveConfig,
    secrets: ['top-secret-tok'],
    stdout: { write(chunk) { out += String(chunk); return true; } },
    stderr: { write(chunk) { err += String(chunk); return true; } },
    async callOp(op, input) {
      calls.push({ op, input });
      if (op === 'render') {
        const count = input?.state?.count ?? 0;
        return {
          result: {
            state: { count },
            html: `<main><span id="count">${count}</span><button id="inc" value="inc">+</button></main>`,
          },
          usage: { calls: 1 },
        };
      }
      if (op === 'handle_event') {
        const next = (input?.state?.count ?? 0) + 1;
        // Return state only to verify auto-render fallback!
        return { result: { state: { count: next } }, usage: { calls: 1 } };
      }
      throw new Error(`unexpected op ${op}`);
    },
  });

  try {
    assert.match(out, /Try is serving at http:\/\/127\.0\.0\.1:\d+ \(local\)/);
    assert.doesNotMatch(out, /top-secret-tok/);

    // 1. Missing token -> 401
    const unauth = await fetch(`${handle.url}/`);
    assert.equal(unauth.status, 401);

    const authHeaders = { Authorization: 'Bearer top-secret-tok' };

    // 2. Read-only state -> 0 AI calls
    const stateRes = await fetch(`${handle.url}/__pdd/ui/state`, { headers: authHeaders });
    assert.equal(stateRes.status, 200);
    const stateJson = await stateRes.json();
    assert.equal(stateJson.ok, true);
    assert.equal(stateJson.rendered, false);
    assert.equal(calls.length, 0);

    // 3. GET / renders HTML + bridge script
    const pageRes = await fetch(`${handle.url}/`, { headers: authHeaders });
    assert.equal(pageRes.status, 200);
    const pageHtml = await pageRes.text();
    assert.match(pageHtml, /<span id="count">0<\/span>/);
    assert.match(pageHtml, /\/__pdd\/ui\/bridge\.js/);
    assert.equal(calls.length, 1);

    // 4. GET / again serves cached HTML (0 extra AI calls for viewport sweeps)
    const pageRes2 = await fetch(`${handle.url}/`, { headers: authHeaders });
    assert.equal(pageRes2.status, 200);
    assert.equal(calls.length, 1);

    // 5. Bridge JS served cleanly
    const bridgeRes = await fetch(`${handle.url}/__pdd/ui/bridge.js`, { headers: authHeaders });
    assert.equal(bridgeRes.status, 200);
    assert.equal(await bridgeRes.text(), UI_BRIDGE_CLIENT_JS);

    // 6. POST /__pdd/ui/event triggers handle_event + auto-render
    const evRes = await fetch(`${handle.url}/__pdd/ui/event`, {
      method: 'POST',
      headers: { ...authHeaders, 'Content-Type': 'application/json' },
      body: JSON.stringify({ event: { kind: 'button', target: 'inc', value: 'inc' } }),
    });
    assert.equal(evRes.status, 200);
    const evJson = await evRes.json();
    assert.equal(evJson.ok, true);
    assert.deepEqual(evJson.state, { count: 1 });
    assert.match(evJson.html, /<span id="count">1<\/span>/);

    // 7. Bad content-type -> 415, bad JSON -> 400
    const badCt = await fetch(`${handle.url}/__pdd/ui/event`, {
      method: 'POST',
      headers: { ...authHeaders, 'Content-Type': 'text/plain' },
      body: 'hi',
    });
    assert.equal(badCt.status, 415);

    const badJson = await fetch(`${handle.url}/__pdd/ui/event`, {
      method: 'POST',
      headers: { ...authHeaders, 'Content-Type': 'application/json' },
      body: '{bad',
    });
    assert.equal(badJson.status, 400);

    // 8. Disallowed cross-origin rejected with 403
    const badOrigin = await fetch(`${handle.url}/__pdd/ui/state`, {
      headers: { ...authHeaders, Origin: 'https://evil.example' },
    });
    assert.equal(badOrigin.status, 403);

    // 9. Allowed CORS preflight succeeds
    const preflight = await fetch(`${handle.url}/__pdd/ui/event`, {
      method: 'OPTIONS',
      headers: {
        Origin: 'http://127.0.0.1:4173',
        'Access-Control-Request-Method': 'POST',
      },
    });
    assert.equal(preflight.status, 204);
    assert.equal(preflight.headers.get('access-control-allow-origin'), 'http://127.0.0.1:4173');

    // 10. Reset clears state
    const resetRes = await fetch(`${handle.url}/__pdd/ui/reset`, {
      method: 'POST',
      headers: authHeaders,
    });
    assert.equal(resetRes.status, 200);
    assert.deepEqual(await resetRes.json(), { ok: true, state: {}, rendered: false });
    assert.equal(err, '');
  } finally {
    await handle.close();
  }
});

test('createPlainUiHttpServer handles pre-aborted signal, onReady abort, and throwing onReady without hanging or leaking', async () => {
  const serveConfig = parsePlainUiServeOptions({ '--serve': '0' });
  const noop = { write() { return true; } };
  const callOp = async () => ({ result: { state: {}, html: '<main>ok</main>' } });

  // 1. Pre-aborted signal never binds and resolves `closed` immediately.
  const preAborted = new AbortController();
  preAborted.abort();
  const h1 = await createPlainUiHttpServer({
    promptPath: 'prompts/counter.prompt.md',
    title: 'Counter',
    operations: ['render'],
    callOp,
    serveConfig,
    stdout: noop,
    stderr: noop,
    signal: preAborted.signal,
  });
  assert.equal(h1.server.listening, false);
  assert.equal(h1.port, 0);
  assert.equal(h1.url, null);
  await h1.closed;
  await Promise.all([h1.close(), h1.close()]);

  // 2. Abort fired during onReady closes server and resolves `closed` even before caller awaits it.
  const midAbort = new AbortController();
  const h2 = await createPlainUiHttpServer({
    promptPath: 'prompts/counter.prompt.md',
    title: 'Counter',
    operations: ['render'],
    callOp,
    serveConfig,
    stdout: noop,
    stderr: noop,
    signal: midAbort.signal,
    async onReady({ close }) {
      midAbort.abort();
      await close();
    },
  });
  assert.equal(h2.server.listening, false);
  await h2.closed;

  // 3. Throwing onReady closes the listening server before rethrowing.
  let leakedServer = null;
  await assert.rejects(
    createPlainUiHttpServer({
      promptPath: 'prompts/counter.prompt.md',
      title: 'Counter',
      operations: ['render'],
      callOp,
      serveConfig,
      stdout: noop,
      stderr: noop,
      async onReady({ server }) {
        leakedServer = server;
        assert.equal(server.listening, true);
        throw new Error('ready boom');
      },
    }),
    /ready boom/,
  );
  assert.ok(leakedServer);
  assert.equal(leakedServer.listening, false);
});

test('maybeServePlainUiTry closes listener in finally when ports.serve throws', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-plain-ui-'));
  try {
    mkdirSync(join(dir, 'prompts'), { recursive: true });
    mkdirSync(join(dir, 'tests'), { recursive: true });
    writeFileSync(
      join(dir, 'prompts/counter.prompt.md'),
      '# Counter\n\n## Appearance\n![Ready](views/ready.ui.svg)\n\n## Controls\n| Control | Tag#id |\n|---|---|\n| Go | `button#go` |\n',
    );
    writeFileSync(
      join(dir, 'tests/counter.json'),
      JSON.stringify({ entry_path: 'prompts/counter.prompt.md', steps: [{ id: 's1', op: 'render', input: { state: {} } }] }),
    );
    let capturedServer = null;
    let capturedHandle = null;
    let errText = '';
    const testEntry = {
      path: 'tests/counter.json',
      doc: { entry_path: 'prompts/counter.prompt.md', steps: [{ id: 's1', op: 'render', input: { state: {} } }] },
    };
    const mod = {
      findTests() {
        return { tests: [testEntry] };
      },
      async readTryOwner() {
        return {
          root: dir,
          test: { path: 'tests/counter.json', doc: { entry_path: 'prompts/counter.prompt.md', steps: [] } },
          record: { id: 'sess-1', origin: 'https://runtime.promptdriven.ai', login: 'dev' },
          model: {
            entries: [
              { entry_path: 'prompts/counter.prompt.md', operation: 'render' },
              { entry_path: 'prompts/counter.prompt.md', operation: 'handle_event' },
            ],
            calls: { cap: 400, remaining: 399 },
          },
        };
      },
      async runDoorCall() {
        return { result: { state: {}, html: '<main>ok</main>' } };
      },
    };
    const code = await maybeServePlainUiTry({
      mod,
      located: { version: '2.5.0' },
      payload: {
        cwd: dir,
        root: dir,
        words: ['counter'],
        options: { '--serve': '0' },
      },
      ports: {
        clientVersion: '0.2.12',
        selectTests(found) {
          return { selected: found.tests };
        },
        stdout: { write() { return true; } },
        stderr: { write(chunk) { errText += String(chunk); return true; } },
        async serve(server, handle) {
          capturedServer = server;
          capturedHandle = handle;
          assert.equal(server.listening, true);
          throw new Error('serve callback failed');
        },
      },
    });
    assert.equal(code, 5);
    assert.match(errText, /serve callback failed/);
    assert.ok(capturedServer);
    assert.equal(capturedServer.listening, false);
    await capturedHandle.closed;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('createPlainUiHttpServer handles immediate abort, process.nextTick abort, throwing stdout.write, and post-bind server error', async () => {
  const serveConfig = parsePlainUiServeOptions({ '--serve': '0' });
  const noop = { write() { return true; } };
  const callOp = async () => ({ result: { state: {}, html: '<main>ok</main>' } });

  // 1. Immediate abort right after calling createPlainUiHttpServer (before bind finishes).
  const immediate = new AbortController();
  const p1 = createPlainUiHttpServer({
    promptPath: 'prompts/counter.prompt.md',
    title: 'Counter',
    operations: ['render'],
    callOp,
    serveConfig,
    stdout: noop,
    stderr: noop,
    signal: immediate.signal,
  });
  immediate.abort();
  const h1 = await p1;
  assert.equal(h1.aborted, true);
  assert.equal(h1.server.listening, false);
  await h1.closed;

  // 2. Abort scheduled in process.nextTick during pending bind never hangs or leaks.
  const tickCtrl = new AbortController();
  const p2 = createPlainUiHttpServer({
    promptPath: 'prompts/counter.prompt.md',
    title: 'Counter',
    operations: ['render'],
    callOp,
    serveConfig,
    stdout: noop,
    stderr: noop,
    signal: tickCtrl.signal,
  });
  process.nextTick(() => tickCtrl.abort());
  const h2 = await p2;
  assert.equal(h2.aborted, true);
  assert.equal(h2.server.listening, false);
  await h2.closed;

  // 3. Throwing stdout.write() closes the bound listener cleanly before rejecting.
  let boundPortSeen = null;
  let capturedWriteErr = false;
  await assert.rejects(
    createPlainUiHttpServer({
      promptPath: 'prompts/counter.prompt.md',
      title: 'Counter',
      operations: ['render'],
      callOp,
      serveConfig,
      stdout: {
        write(chunk) {
          const m = /http:\/\/127\.0\.0\.1:(\d+)/.exec(String(chunk));
          if (m) boundPortSeen = Number(m[1]);
          capturedWriteErr = true;
          throw new Error('stdout broken pipe');
        },
      },
      stderr: noop,
    }),
    /stdout broken pipe/,
  );
  assert.equal(capturedWriteErr, true);
  assert.ok(boundPortSeen > 0);
  // Confirm the previously bound port is closed (connection refused).
  await assert.rejects(fetch(`http://127.0.0.1:${boundPortSeen}/`));

  // 4. Post-bind server `error` event (e.g. EMFILE) stays handled, closes server, and rejects `closed`.
  const h4 = await createPlainUiHttpServer({
    promptPath: 'prompts/counter.prompt.md',
    title: 'Counter',
    operations: ['render'],
    callOp,
    serveConfig,
    stdout: noop,
    stderr: noop,
  });
  assert.equal(h4.server.listening, true);
  const acceptErr = Object.assign(new Error('too many open files'), { code: 'EMFILE' });
  h4.server.emit('error', acceptErr);
  await assert.rejects(h4.closed, /too many open files/);
  await h4.close();
  assert.equal(h4.server.listening, false);
});

test('maybeServePlainUiTry propagates post-bind runtime server error to exit 5 without crashing', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-plain-ui-err-'));
  try {
    mkdirSync(join(dir, 'prompts'), { recursive: true });
    mkdirSync(join(dir, 'tests'), { recursive: true });
    writeFileSync(
      join(dir, 'prompts/counter.prompt.md'),
      '# Counter\n\n## Appearance\n![Ready](views/ready.ui.svg)\n\n## Controls\n| Control | Tag#id |\n|---|---|\n| Go | `button#go` |\n',
    );
    const testEntry = {
      path: 'tests/counter.json',
      doc: { entry_path: 'prompts/counter.prompt.md', steps: [{ id: 's1', op: 'render', input: { state: {} } }] },
    };
    const mod = {
      findTests() { return { tests: [testEntry] }; },
      async readTryOwner() {
        return {
          root: dir,
          test: testEntry,
          record: { id: 'sess-1', origin: 'https://runtime.promptdriven.ai', login: 'dev' },
          model: {
            entries: [{ entry_path: 'prompts/counter.prompt.md', operation: 'render' }],
            calls: { cap: 400, remaining: 399 },
          },
        };
      },
      async runDoorCall() { return { result: { state: {}, html: '<main>ok</main>' } }; },
    };
    let errText = '';
    let leakedServer = null;
    const code = await maybeServePlainUiTry({
      mod,
      located: { version: '2.5.0' },
      payload: { cwd: dir, root: dir, words: ['counter'], options: { '--serve': '0' } },
      ports: {
        clientVersion: '0.2.12',
        selectTests(found) { return { selected: found.tests }; },
        stdout: { write() { return true; } },
        stderr: { write(chunk) { errText += String(chunk); return true; } },
        async serve(server, handle) {
          leakedServer = server;
          server.emit('error', Object.assign(new Error('accept EMFILE'), { code: 'EMFILE' }));
          await handle.closed;
        },
      },
    });
    assert.equal(code, 5);
    assert.match(errText, /accept EMFILE/);
    assert.ok(leakedServer);
    assert.equal(leakedServer.listening, false);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
