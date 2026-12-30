import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { readFile } from 'node:fs/promises';
import http from 'node:http';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import {
  planHeadlessCall,
  redactHostedOutput,
  redactHostedString,
  runHeadlessCall,
  sanitizePublicUsage,
} from '../runtime-jit/headless-call.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
const RUNNER_PATH = join(HERE, '..', 'runtime-jit', 'runtime-runner.mjs');
import {
  UI_BRIDGE_CLIENT_JS,
  analyzePromptForPlainUi,
  classifyPlainUiServe,
  createPlainUiHttpServer,
  detectPlainUiTarget,
  maybeServePlainUiTry,
  parsePlainUiServeOptions,
  wrapUiHtmlDocument,
} from '../runtime-jit/plain-ui-serve.mjs';
import {
  isSupportedManagedServeClientVersion,
  loadTrustedHostConfig,
  parseSurfacesCsv,
  planManagedServe,
  prepareManagedServeRun,
  runtimeSupportsEmbedHostMode,
  runtimeSupportsMcpAppPreview,
  withAdmittedSurfaceFilter,
} from '../runtime-jit/managed-serve.mjs';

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
  assert.equal(parsed.base_world_revision, undefined);
  assert.equal(parsed.world_revision, undefined);
});

test('runHeadlessCall forwards optional revision fields and realCode/executeReal when supplied', async () => {
  let out = '';
  let err = '';
  const stdout = { write(chunk) { out += String(chunk); return true; } };
  const stderr = { write(chunk) { err += String(chunk); return true; } };
  const fakeRealCode = { schema_version: 'pdd.real-code-handoff.v1', commit: '0'.repeat(40), worktree: '/tmp/repo', units: {} };
  const fakeExecuteReal = async () => ({ status: 'returned', result: {} });
  let seenExecuteReal = null;

  const mod = {
    async readTryOwner(_req, ports) {
      seenExecuteReal = ports.executeReal;
      return {
        root: '/tmp/repo',
        test: { path: 'tests/orders.json', doc: { steps: [] } },
        record: { id: 'try-2', origin: 'https://runtime.promptdriven.ai', login: 'alice' },
        model: { entries: [{ entry_path: 'prompts/orders.prompt.md', operation: 'place_order', errors: [] }] },
      };
    },
    async runDoorCall() {
      return {
        id: 'run-43',
        replayed: false,
        result: { cents: 1100 },
        error: null,
        base_world_revision: 1,
        world_revision: 2,
        usage: { calls: 1 },
      };
    },
  };

  const code = await runHeadlessCall({
    mod,
    located: { version: '2.6.5' },
    payload: {
      cwd: '/tmp/repo',
      root: '/tmp/repo',
      target: 'orders',
      operation: 'place_order',
      input: { cents: 1000 },
      real_code: fakeRealCode,
      json: true,
    },
    ports: { clientVersion: '0.2.14', executeReal: fakeExecuteReal },
    stdout,
    stderr,
  });

  assert.equal(code, 0);
  assert.equal(err, '');
  assert.equal(seenExecuteReal, fakeExecuteReal);
  const parsed = JSON.parse(out);
  assert.equal(parsed.ok, true);
  assert.equal(parsed.result.cents, 1100);
  assert.equal(parsed.base_world_revision, 1);
  assert.equal(parsed.world_revision, 2);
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

test('plain-UI serve guard immediately delegates whenever --host-mode or --surfaces is present', async () => {
  assert.deepEqual(
    classifyPlainUiServe({
      has_app_map: false,
      has_http_routes: false,
      has_surfaces: false,
      has_ui_render: true,
      has_ui_controls: true,
      has_host_mode: true,
      has_explicit_surfaces: false,
    }),
    { mode: 'delegate' },
  );
  assert.deepEqual(
    classifyPlainUiServe({
      has_app_map: false,
      has_http_routes: false,
      has_surfaces: false,
      has_ui_render: true,
      has_ui_controls: false,
      has_host_mode: false,
      has_explicit_surfaces: true,
    }),
    { mode: 'delegate' },
  );

  const root = mkdtempSync(join(tmpdir(), 'pdd-managed-bypass-'));
  try {
    mkdirSync(join(root, 'prompts'), { recursive: true });
    writeFileSync(
      join(root, 'prompts', 'screen.prompt.md'),
      '# Screen\n\n## Controls\n- Play\n\n### `render`\nReturns HTML.\n',
    );
    // Without managed flags, plain-UI detects the screen prompt.
    assert.ok(
      detectPlainUiTarget({ cwd: root, root, words: ['prompts/screen.prompt.md'], options: {} }),
    );
    // With --host-mode or --surfaces, plain-UI never activates.
    assert.equal(
      detectPlainUiTarget({
        cwd: root,
        root,
        words: ['prompts/screen.prompt.md'],
        options: { '--serve': true, '--host-mode': 'mcp-app' },
      }),
      null,
    );
    assert.equal(
      detectPlainUiTarget({
        cwd: root,
        root,
        words: ['prompts/screen.prompt.md'],
        options: { '--serve': true, '--surfaces': 'player' },
      }),
      null,
    );
    assert.equal(
      await maybeServePlainUiTry({
        mod: {},
        located: { version: '2.6.2' },
        payload: {
          cwd: root,
          root,
          words: ['prompts/screen.prompt.md'],
          options: { '--serve': '4317', '--host-mode': 'web' },
        },
        ports: {},
      }),
      null,
    );
    assert.equal(
      await maybeServePlainUiTry({
        mod: {},
        located: { version: '2.6.2' },
        payload: {
          cwd: root,
          root,
          words: ['prompts/screen.prompt.md'],
          options: { '--serve': '4317', '--surfaces': 'player' },
        },
        ports: {},
      }),
      null,
    );
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('planManagedServe and prepareManagedServeRun enforce capability, version, pin, audience, and selection guards', () => {
  assert.deepEqual(parseSurfacesCsv(' player , viewer , player '), { ok: true, surfaces: ['player', 'viewer'] });
  assert.equal(parseSurfacesCsv('').ok, false);
  assert.equal(parseSurfacesCsv('player,').ok, false);
  assert.equal(parseSurfacesCsv(',player').ok, false);
  assert.equal(parseSurfacesCsv('player, ,viewer').ok, false);
  assert.equal(parseSurfacesCsv('--flag').ok, false);
  assert.equal(parseSurfacesCsv('player,--admin').ok, false);

  assert.equal(isSupportedManagedServeClientVersion('2.6.0'), true);
  assert.equal(isSupportedManagedServeClientVersion('2.6.2'), true);
  assert.equal(isSupportedManagedServeClientVersion('2.5.9'), false);
  assert.equal(isSupportedManagedServeClientVersion('2.6.0-rc.1'), false);
  assert.equal(isSupportedManagedServeClientVersion('3.0.0'), false);

  const capableRunTry = async () => 0;
  Object.defineProperty(capableRunTry, 'supportsMcpAppPreview', { value: true });
  Object.defineProperty(capableRunTry, 'supportsInteractiveMcpApp', { value: true });
  assert.equal(runtimeSupportsMcpAppPreview({ runTry: capableRunTry }), true);
  assert.equal(runtimeSupportsEmbedHostMode({ runTry: capableRunTry }), false);

  const embedCapableRunTry = async () => 0;
  Object.defineProperty(embedCapableRunTry, 'supportsMcpAppPreview', { value: true });
  Object.defineProperty(embedCapableRunTry, 'supportsInteractiveMcpApp', { value: true });
  Object.defineProperty(embedCapableRunTry, 'supportsEmbedHostMode', { value: true });
  assert.equal(runtimeSupportsEmbedHostMode({ runTry: embedCapableRunTry }), true);

  const missingInteractive = async () => 0;
  Object.defineProperty(missingInteractive, 'supportsMcpAppPreview', { value: true });
  assert.equal(runtimeSupportsMcpAppPreview({ runTry: missingInteractive }), false);

  const trustedHostConfig = {
    hostOrigin: 'https://host.example.com',
    audience: 'player',
    principal_session_id: 'sess_player_1',
    frameAncestors: ['https://embed.example.com'],
    views: [
      {
        surfaceId: 'player',
        endpoint: 'player-mcp',
        audience: 'player',
        hostModes: ['mcp-app', 'web', 'embed'],
        frameAncestors: ['https://host.example.com', 'https://embed.example.com'],
        actions: ['play_move'],
        admitted: true,
      },
      {
        surfaceId: 'viewer',
        endpoint: 'viewer-web',
        audience: 'player',
        hostModes: ['web', 'embed'],
        frameAncestors: ['https://embed.example.com'],
        admitted: true,
      },
      {
        surfaceId: 'admin',
        endpoint: 'admin-mcp',
        audience: 'admin',
        hostModes: ['web', 'mcp-app'],
        admitted: false,
      },
    ],
  };

  // Valid mcp-app
  const mcpOk = prepareManagedServeRun({
    mod: { runTry: capableRunTry },
    located: { version: '2.6.2' },
    payload: {
      options: { '--serve': '4317', '--host-mode': 'mcp-app', '--surfaces': 'player' },
    },
    ports: { trustedHostConfig },
    env: {},
  });
  assert.equal(mcpOk.ok, true);
  assert.equal(mcpOk.managed, true);
  assert.equal(mcpOk.options['--host-mode'], 'mcp-app');
  assert.equal(mcpOk.options['--surfaces'], undefined);
  assert.equal(mcpOk.options.surfaceProfile, undefined);
  assert.deepEqual(mcpOk.ports.mcpApp, {
    hostOrigin: 'https://host.example.com',
    endpoint: 'player-mcp',
    surfaceId: 'player',
    audience: 'player',
    principal_session_id: 'sess_player_1',
    actions: ['play_move'],
  });
  assert.equal(mcpOk.ports.managedHost, undefined);

  // Embed without supportsEmbedHostMode fails closed with exit 5
  const embedUnsupported = prepareManagedServeRun({
    mod: { runTry: capableRunTry },
    located: { version: '2.6.0' },
    payload: {
      options: { '--serve': '4318', '--host-mode': 'embed', '--surfaces': 'player, viewer' },
    },
    ports: { trustedHostConfig },
    env: {},
  });
  assert.equal(embedUnsupported.ok, false);
  assert.equal(embedUnsupported.exitCode, 5);
  assert.equal(embedUnsupported.errorCode, 'missing_embed_capability');

  // Embed with supportsEmbedHostMode === true keeps --host-mode='embed' and omits mcpApp
  const embedOk = prepareManagedServeRun({
    mod: { runTry: embedCapableRunTry },
    located: { version: '2.6.2' },
    payload: {
      options: { '--serve': '4318', '--host-mode': 'embed', '--surfaces': 'player, viewer' },
    },
    ports: { trustedHostConfig, mcpApp: { stale: true }, fetch: async () => new Response('{}') },
    env: {},
  });
  assert.equal(embedOk.ok, true);
  assert.equal(embedOk.options['--host-mode'], 'embed');
  assert.equal(embedOk.options['--surfaces'], undefined);
  assert.deepEqual(embedOk.options.surfaceProfile, {
    mode: 'embed',
    frameAncestors: ['https://embed.example.com'],
  });
  assert.equal(embedOk.ports.mcpApp, undefined);

  // EADDRINUSE retry hint preserves --host-mode and --surfaces on stderr
  let stderrBuf = '';
  const hintRun = prepareManagedServeRun({
    mod: { runTry: capableRunTry },
    located: { version: '2.6.2' },
    payload: {
      options: { '--serve': '4317', '--host-mode': 'web', '--surfaces': 'player' },
    },
    ports: {
      trustedHostConfig,
      fetch: async () => new Response('{}'),
      stderr: { write(chunk) { stderrBuf += String(chunk); return true; } },
    },
    env: {},
  });
  assert.equal(hintRun.ok, true);
  hintRun.ports.stderr.write('port 4317 is in use by another program.\n');
  assert.match(stderrBuf, /--host-mode web --surfaces player/);

  // Fail-closed: missing pin, unpinned CLI surface, pin-vs-view conflict, serve-token, version,
  // capability, audience, ambiguous selection, surfaces without trusted views, invalid config types.
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'mcp-app',
      surfaces_csv: 'player',
      client_version: '2.6.2',
      supports_mcp_app_preview: true,
      supports_interactive_mcp_app: true,
    }).error_code,
    'missing_pin',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'mcp-app',
      surfaces_csv: 'player',
      client_version: '2.6.2',
      supports_mcp_app_preview: true,
      supports_interactive_mcp_app: true,
      trusted_host_config: {
        hostOrigin: 'https://host.example.com',
        endpoint: 'player-mcp',
        audience: 'player',
        principal_session_id: 'sess_player_1',
      },
    }).error_code,
    'missing_pin',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'mcp-app',
      surfaces_csv: 'player',
      client_version: '2.6.2',
      supports_mcp_app_preview: true,
      supports_interactive_mcp_app: true,
      trusted_host_config: {
        mcpApp: {
          hostOrigin: 'https://host.example.com',
          endpoint: 'other-mcp',
          surfaceId: 'player',
          audience: 'player',
          principal_session_id: 'sess_player_1',
        },
        views: [
          {
            surfaceId: 'player',
            endpoint: 'player-mcp',
            audience: 'player',
            hostModes: ['mcp-app'],
            frameAncestors: ['https://host.example.com'],
            admitted: true,
          },
        ],
      },
    }).error_code,
    'ambiguous_selection',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'mcp-app',
      surfaces_csv: 'player',
      client_version: '2.6.2',
      supports_mcp_app_preview: true,
      supports_interactive_mcp_app: true,
      serve_token: true,
      trusted_host_config: trustedHostConfig,
    }).error_code,
    'isolated_listener_required',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'mcp-app',
      surfaces_csv: 'player',
      client_version: '2.5.9',
      supports_mcp_app_preview: true,
      supports_interactive_mcp_app: true,
      trusted_host_config: trustedHostConfig,
    }).error_code,
    'unsupported_runtime_client_version',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'mcp-app',
      surfaces_csv: 'player',
      client_version: '2.6.2',
      supports_mcp_app_preview: false,
      supports_interactive_mcp_app: true,
      trusted_host_config: trustedHostConfig,
    }).error_code,
    'missing_mcp_app_capability',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'mcp-app',
      surfaces_csv: 'player',
      client_version: '2.6.2',
      supports_mcp_app_preview: true,
      supports_interactive_mcp_app: true,
      trusted_host_config: { ...trustedHostConfig, audience: 'other' },
    }).error_code,
    'mismatched_audience',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'mcp-app',
      surfaces_csv: 'player',
      client_version: '2.6.2',
      supports_mcp_app_preview: true,
      supports_interactive_mcp_app: true,
      trusted_host_config: { ...trustedHostConfig, audience: 123 },
    }).error_code,
    'missing_pin',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'mcp-app',
      surfaces_csv: 'player,viewer',
      client_version: '2.6.2',
      supports_mcp_app_preview: true,
      supports_interactive_mcp_app: true,
      trusted_host_config: trustedHostConfig,
    }).error_code,
    'ambiguous_selection',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'web',
      surfaces_csv: 'admin',
      client_version: '2.6.2',
      trusted_host_config: trustedHostConfig,
    }).error_code,
    'surface_not_admitted',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'web',
      surfaces_csv: 'admin',
      client_version: '2.6.2',
    }).error_code,
    'missing_pin',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      surfaces_csv: 'admin',
      client_version: '2.6.2',
    }).error_code,
    'missing_pin',
  );
  // Surfaces-only enforces web host-mode admission explicitly
  assert.equal(
    planManagedServe({
      serve: true,
      surfaces_csv: 'player',
      client_version: '2.6.2',
      trusted_host_config: {
        views: [{ surfaceId: 'player', endpoint: 'p1', hostModes: ['mcp-app'], admitted: true }],
      },
    }).error_code,
    'unsupported_host_mode',
  );
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'embed',
      surfaces_csv: 'player',
      client_version: '2.6.2',
      supports_embed_host_mode: true,
      trusted_host_config: { frameAncestors: [] },
    }).error_code,
    'missing_pin',
  );

  // Hardened config loader: rejects blank env vars, both-set, relative paths, symlinks, symlinked parents.
  assert.equal(loadTrustedHostConfig({ env: { PDD_TRUSTED_HOST_CONFIG: '   ' } }).ok, false);
  assert.equal(loadTrustedHostConfig({ env: { PDD_TRUSTED_HOST_CONFIG_FILE: '  ' } }).ok, false);
  assert.equal(loadTrustedHostConfig({ env: { PDD_TRUSTED_HOST_CONFIG_FILE: 'relative/host.json' } }).ok, false);
  const bothEnv = loadTrustedHostConfig({
    env: {
      PDD_TRUSTED_HOST_CONFIG: '{}',
      PDD_TRUSTED_HOST_CONFIG_FILE: '/tmp/host.json',
    },
  });
  assert.equal(bothEnv.ok, false);
  assert.equal(bothEnv.exitCode, 2);

  const dir = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-host-cfg-')));
  try {
    const subDir = join(dir, 'real');
    const linkDir = join(dir, 'link-dir');
    mkdirSync(subDir, { recursive: true });
    const realFile = join(subDir, 'host.json');
    const linkFile = join(subDir, 'host-link.json');
    writeFileSync(realFile, JSON.stringify(trustedHostConfig));
    symlinkSync(realFile, linkFile);
    symlinkSync(subDir, linkDir);

    const loadedReal = loadTrustedHostConfig({
      env: { PDD_TRUSTED_HOST_CONFIG_FILE: realFile },
    });
    assert.equal(loadedReal.ok, true);
    assert.equal(loadedReal.config.hostOrigin, 'https://host.example.com');

    assert.equal(loadTrustedHostConfig({ env: { PDD_TRUSTED_HOST_CONFIG_FILE: linkFile } }).ok, false);
    assert.equal(
      loadTrustedHostConfig({ env: { PDD_TRUSTED_HOST_CONFIG_FILE: join(linkDir, 'host.json') } }).ok,
      false,
    );
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('withAdmittedSurfaceFilter enforces full admission tuples, strips model/screens, and scopes worlds/mutate + revoke', async () => {
  const admittedRecords = [
    { endpoint: 'player-web', surface_id: 'player', audience: 'player', host_mode: 'web', enabled: true },
  ];
  const upstreamCalls = [];
  const fakeFetch = async url => {
    const s = String(url);
    upstreamCalls.push(s);
    if (s.includes('/v1/try/sess1/model')) {
      return new Response(
        JSON.stringify({
          app_map: true,
          entries: [
            { entry_path: 'prompts/api.prompt.md', operation: 'books', http: { method: 'GET', path: '/api/books' } },
          ],
        }),
        { status: 200, headers: { 'content-type': 'application/json' } },
      );
    }
    if (s.includes('/api/surfaces/discovery')) {
      return new Response(
        JSON.stringify({
          endpoints: [
            { id: 'player-web', kind: 'web', audience: 'player', enabled: true },
            { id: 'admin-web', kind: 'web', audience: 'admin', enabled: true },
          ],
          views: [
            { endpoint: 'player-web', surface_id: 'player', audience: 'player', host_modes: ['web'], enabled: true },
            { endpoint: 'admin-web', surface_id: 'player', audience: 'admin', host_modes: ['web'], enabled: true },
            { endpoint: 'player-web', surface_id: 'admin', audience: 'admin', host_modes: ['web'], enabled: true },
          ],
          primary_view: 'admin',
        }),
        { status: 200, headers: { 'content-type': 'application/json' } },
      );
    }
    if (s.includes('/api/surfaces/views/player')) {
      return new Response(
        JSON.stringify({
          endpoint: 'player-web',
          surface_id: 'player',
          audience: 'player',
          view_ir: {
            schema_version: 'pdd.view-ir.v1',
            slots: [
              { kind: 'widget', id: 'screens', descriptor: { widget_type: 'counter', props: { screens: ['player', 'admin'] } } },
            ],
          },
        }),
        { status: 200, headers: { 'content-type': 'application/json' } },
      );
    }
    return new Response(JSON.stringify({ ok: true }), {
      status: 200,
      headers: { 'content-type': 'application/json' },
    });
  };
  const filtered = withAdmittedSurfaceFilter(fakeFetch, admittedRecords);

  // 1. Model rewrite strips http routes & app_map
  const modelRes = await filtered('http://127.0.0.1:9999/v1/try/sess1/model');
  const modelDoc = await modelRes.json();
  assert.equal(modelDoc.app_map, false);
  assert.equal(modelDoc.entries[0].http, undefined);

  // 2. Discovery keeps ONLY exact (player-web, player, player, web, enabled) tuple
  const discRes = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/discovery');
  assert.equal(discRes.status, 200);
  const disc = await discRes.json();
  assert.equal(disc.views.length, 1);
  assert.equal(disc.views[0].endpoint, 'player-web');
  assert.equal(disc.views[0].surface_id, 'player');
  assert.deepEqual(disc.endpoints.map(e => e.id), ['player-web']);
  assert.equal(disc.primary_view, undefined);

  // 3. View strips excluded surface names from descriptor.props.screens
  const playerView = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/views/player?endpoint=player-web');
  assert.equal(playerView.status, 200);
  const viewDoc = await playerView.json();
  assert.deepEqual(viewDoc.view_ir.slots[0].descriptor.props.screens, ['player']);

  // 4. Untrusted endpoint for same surface name blocked (404)
  const badEpView = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/views/player?endpoint=admin-web');
  assert.equal(badEpView.status, 404);

  // 5. worlds/mutate scopes partition_key & widget keys; revoke blocked (403)
  const adminMut = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/worlds/mutate?endpoint=player-web', {
    method: 'POST',
    body: JSON.stringify({ partition_key: 'widgets:admin', updates: { 'widget:admin/c1': 1 } }),
  });
  assert.equal(adminMut.status, 403);
  const crossKeyMut = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/worlds/mutate?endpoint=player-web', {
    method: 'POST',
    body: JSON.stringify({ partition_key: 'widgets:player', updates: { 'widget:admin/c1': 1 } }),
  });
  assert.equal(crossKeyMut.status, 403);
  const okMut = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/worlds/mutate?endpoint=player-web', {
    method: 'POST',
    body: JSON.stringify({ partition_key: 'widgets:player', updates: { 'widget:player/c1': 1 } }),
  });
  assert.equal(okMut.status, 200);
  const revokeRes = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/revoke?endpoint=player-web', {
    method: 'POST',
    body: JSON.stringify({}),
  });
  assert.equal(revokeRes.status, 403);
  assert.equal(upstreamCalls.some(u => u.includes('/revoke')), false);

  // 6. Oversized (> 16 MiB) discovery response fails closed with 502
  const bigFiltered = withAdmittedSurfaceFilter(
    async () => new Response('x', { status: 200, headers: { 'content-length': String(17 * 1024 * 1024) } }),
    admittedRecords,
  );
  const bigRes = await bigFiltered('http://127.0.0.1:9999/s/abc/api/surfaces/discovery');
  assert.equal(bigRes.status, 502);

  // 7. Streamed oversized (> 16 MiB) response WITHOUT content-length fails closed with 502 without hanging
  const streamedFiltered = withAdmittedSurfaceFilter(
    async () => {
      const chunk = new Uint8Array(1024 * 1024);
      let sent = 0;
      const stream = new ReadableStream({
        pull(controller) {
          if (sent >= 18) { controller.close(); return; }
          sent += 1;
          controller.enqueue(chunk);
        },
      });
      return new Response(stream, { status: 200 });
    },
    admittedRecords,
  );
  const streamedRes = await streamedFiltered('http://127.0.0.1:9999/s/abc/api/surfaces/discovery');
  assert.equal(streamedRes.status, 502);

  // 8. Discovery missing required audience or enabled=true fails closed with 502
  const missingAudFiltered = withAdmittedSurfaceFilter(
    async () => new Response(JSON.stringify({
      endpoints: [{ id: 'player-web', kind: 'web', enabled: true }],
      views: [{ endpoint: 'player-web', surface_id: 'player', host_modes: ['web'], enabled: true }],
    }), { status: 200 }),
    admittedRecords,
  );
  assert.equal((await missingAudFiltered('http://127.0.0.1:9999/s/abc/api/surfaces/discovery')).status, 502);

  const missingEpEnabledFiltered = withAdmittedSurfaceFilter(
    async () => new Response(JSON.stringify({
      endpoints: [{ id: 'player-web', kind: 'web', audience: 'player' }],
      views: [{ endpoint: 'player-web', surface_id: 'player', audience: 'player', host_modes: ['web'], enabled: true }],
    }), { status: 200 }),
    admittedRecords,
  );
  assert.equal((await missingEpEnabledFiltered('http://127.0.0.1:9999/s/abc/api/surfaces/discovery')).status, 502);

  const missingViewEnabledFiltered = withAdmittedSurfaceFilter(
    async () => new Response(JSON.stringify({
      endpoints: [{ id: 'player-web', kind: 'web', audience: 'player', enabled: true }],
      views: [{ endpoint: 'player-web', surface_id: 'player', audience: 'player', host_modes: ['web'] }],
    }), { status: 200 }),
    admittedRecords,
  );
  assert.equal((await missingViewEnabledFiltered('http://127.0.0.1:9999/s/abc/api/surfaces/discovery')).status, 502);

  // 9. prepareManagedServeRun fails closed when fetch transport is missing for surface filtering
  const noFetch = prepareManagedServeRun({
    mod: { runTry: Object.assign(() => 0, { supportsMcpAppPreview: true, supportsInteractiveMcpApp: true }) },
    located: { version: '2.6.2' },
    payload: { options: { '--serve': '4317', '--host-mode': 'web', '--surfaces': 'player' } },
    ports: {
      trustedHostConfig: {
        audience: 'player',
        views: [{ surfaceId: 'player', endpoint: 'player-web', audience: 'player', hostModes: ['web'], admitted: true }],
      },
    },
    env: {},
  });
  assert.equal(noFetch.ok, false);
  assert.equal(noFetch.exitCode, 5);
  assert.equal(noFetch.errorCode, 'missing_fetch_transport');

  // 10. Nested mcpApp + top-level surfaceId pin resolves cleanly and rejects conflicts; leading-zero SemVer rejected
  const topLevelPinPlan = planManagedServe({
    serve: true,
    host_mode: 'mcp-app',
    client_version: '2.6.2',
    supports_mcp_app_preview: true,
    supports_interactive_mcp_app: true,
    trusted_host_config: {
      surfaceId: 'player',
      mcpApp: {
        hostOrigin: 'https://host.example.com',
        endpoint: 'player-ep',
        audience: 'player',
        principal_session_id: 'sess_1',
      },
    },
  });
  assert.equal(topLevelPinPlan.ok, true);
  assert.equal(topLevelPinPlan.mcp_app_pins.surfaceId, 'player');

  const conflictingPinPlan = planManagedServe({
    serve: true,
    host_mode: 'mcp-app',
    client_version: '2.6.2',
    supports_mcp_app_preview: true,
    supports_interactive_mcp_app: true,
    trusted_host_config: {
      surfaceId: 'other',
      mcpApp: {
        surfaceId: 'player',
        hostOrigin: 'https://host.example.com',
        endpoint: 'player-ep',
        audience: 'player',
        principal_session_id: 'sess_1',
      },
    },
  });
  assert.equal(conflictingPinPlan.ok, false);
  assert.equal(conflictingPinPlan.error_code, 'ambiguous_selection');

  const leadingZeroVer = planManagedServe({
    serve: true,
    host_mode: 'web',
    client_version: '02.6.0',
    trusted_host_config: {},
  });
  assert.equal(leadingZeroVer.ok, false);
  assert.equal(leadingZeroVer.exit_code, 5);
  assert.equal(leadingZeroVer.error_code, 'unsupported_runtime_client_version');
});

function httpRequest(url, { method = 'GET', headers = {}, body } = {}) {
  return new Promise((resolve, reject) => {
    const req = http.request(url, { method, headers }, res => {
      const chunks = [];
      res.on('data', chunk => chunks.push(chunk));
      res.on('end', () => resolve({
        status: res.statusCode,
        headers: res.headers,
        body: Buffer.concat(chunks).toString('utf8'),
      }));
    });
    req.on('error', reject);
    if (body !== undefined) req.write(body);
    req.end();
  });
}

function resolveBundledRuntimeClientDir() {
  const candidates = [
    process.env.PDD_RUNTIME_CLIENT_PATH,
    join(HERE, '..', 'node_modules', '@promptdriven', 'runtime-client'),
    process.env.HOME
      ? join(process.env.HOME, '.pdd', 'runtime-client', 'current', 'node_modules', '@promptdriven', 'runtime-client')
      : null,
    '/usr/lib/node_modules/@promptdriven/pdd/node_modules/@promptdriven/runtime-client',
  ].filter(Boolean);
  for (const dir of candidates) {
    if (existsSync(join(dir, 'src', 'runtime', 'try-http.mjs'))) return dir;
  }
  return null;
}

async function runWithRealOpenServe({ rcDir, openServe, createTrySurfaces, mode, surfacesCsv, trustedHostConfig, upstreamHandlers, modelReply }) {
  const rcMod = await import(pathToFileURL(join(rcDir, 'src', 'runtime', 'index.mjs')).href);

  const upstream = http.createServer(async (req, res) => {
    const chunks = [];
    for await (const c of req) chunks.push(c);
    const bodyText = Buffer.concat(chunks).toString('utf8');
    const url = new URL(req.url, 'http://127.0.0.1');
    const reply = await upstreamHandlers(req.method, url, bodyText);
    res.writeHead(reply.status, { 'content-type': 'application/json; charset=utf-8', ...(reply.headers ?? {}) });
    res.end(typeof reply.body === 'string' ? reply.body : JSON.stringify(reply.body ?? {}));
  });
  await new Promise(resolve => upstream.listen(0, '127.0.0.1', resolve));
  const upstreamOrigin = `http://127.0.0.1:${upstream.address().port}`;

  const prepared = prepareManagedServeRun({
    mod: rcMod,
    located: { version: rcMod.runtimeClientVersion() },
    payload: {
      options: {
        '--serve': '0',
        ...(mode ? { '--host-mode': mode } : {}),
        ...(surfacesCsv ? { '--surfaces': surfacesCsv } : {}),
      },
    },
    ports: {
      trustedHostConfig,
      fetch: (url, init) => fetch(url, init),
      stdout: { write() { return true; } },
      stderr: { write() { return true; } },
    },
    env: {},
  });

  if (!prepared.ok) {
    upstream.closeAllConnections?.();
    await new Promise(resolve => upstream.close(resolve));
    return { prepared, served: false };
  }

  const filteredFetch = prepared.ports.fetch;
  const sessionLink = `${upstreamOrigin}/s/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/`;
  const sendUpstream = async (path, opts = {}) => {
    const res = await filteredFetch(`${upstreamOrigin}${path}`, {
      method: opts.method ?? 'GET',
      headers: opts.headers ?? {},
      body: opts.body,
      signal: opts.signal,
    });
    const text = await res.text();
    let json = null;
    try { json = JSON.parse(text); } catch { /* non-json */ }
    return { status: res.status, headers: res.headers, text, json };
  };
  const trySurfaces = createTrySurfaces({
    link: sessionLink,
    send: sendUpstream,
    secrets: () => [],
    randomUUID: () => '11111111-2222-3333-4444-555555555555',
    verification: { TextEncoder, btoa, crypto: globalThis.crypto },
  });

  const controller = new AbortController();
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-real-rc-')));
  let stdoutText = '';
  let servePromise = null;
  let boundOrigin = null;
  let serveError = null;
  const ctx = {
    signal: controller.signal,
    ports: {
      ...prepared.ports,
      readFile,
      signal: controller.signal,
      stdout: {
        write(chunk) {
          stdoutText += String(chunk);
          return true;
        },
      },
      stderr: { write() { return true; } },
    },
    root,
    cwd: root,
    origin: upstreamOrigin,
    identity: { login: 'octo', token: 'ghp_test' },
    mcpApp: prepared.ports.mcpApp,
    trySurfaces,
    runtime: {
      send: async (path, opts = {}) => {
        if (modelReply && path.endsWith('/model')) {
          return sendUpstream(path, opts);
        }
        return sendUpstream(path, opts);
      },
    },
  };

  const cleanup = async () => {
    controller.abort();
    if (servePromise) {
      await Promise.race([servePromise.catch(() => {}), new Promise(r => setTimeout(r, 1500))]);
    }
    upstream.closeAllConnections?.();
    await new Promise(resolve => upstream.close(resolve));
    rmSync(root, { recursive: true, force: true });
  };

  servePromise = openServe(
    ctx,
    { path: 'tests/app.json', story: 'app' },
    'sess-1',
    prepared.options,
    '0',
  ).catch(err => {
    serveError = err;
  });

  const deadline = Date.now() + 4000;
  while (Date.now() < deadline && !serveError) {
    const m = stdoutText.match(/Try is serving at (http:\/\/127\.0\.0\.1:\d+)/);
    if (m) {
      boundOrigin = m[1];
      break;
    }
    await new Promise(r => setTimeout(r, 25));
  }

  return {
    prepared,
    served: Boolean(boundOrigin),
    boundOrigin,
    serveError,
    cleanup,
  };
}

test('real bundled @promptdriven/runtime-client managed preview end-to-end suite (7 live scenarios)', async t => {
  const rcDir = resolveBundledRuntimeClientDir();
  if (!rcDir) {
    if (process.env.PDD_REQUIRE_REAL_RUNTIME_CLIENT === '1') {
      assert.fail('Expected installed @promptdriven/runtime-client when PDD_REQUIRE_REAL_RUNTIME_CLIENT=1');
    }
    t.skip('No installed @promptdriven/runtime-client available in this environment');
    return;
  }
  const { openServe } = await import(pathToFileURL(join(rcDir, 'src', 'runtime', 'try-http.mjs')).href);
  const { createTrySurfaces } = await import(pathToFileURL(join(rcDir, 'src', 'runtime', 'try-surfaces.mjs')).href);

  const trustedHostConfig = {
    hostOrigin: 'https://host.example.com',
    audience: 'player',
    principal_session_id: 'sess_player_live',
    frameAncestors: ['https://embed.example.com'],
    views: [
      {
        surfaceId: 'player',
        endpoint: 'player-ep',
        audience: 'player',
        hostModes: ['mcp-app', 'web', 'embed'],
        frameAncestors: ['https://host.example.com', 'https://embed.example.com'],
        actions: ['play_move'],
        admitted: true,
      },
      {
        surfaceId: 'admin',
        endpoint: 'admin-ep',
        audience: 'admin',
        hostModes: ['web', 'mcp-app'],
        admitted: false,
      },
    ],
  };

  // Scenario 1: mcp-app real frame HTML, content-type, exact CSP, 403 wrong origin, 404 excluded/root
  {
    const run = await runWithRealOpenServe({
      rcDir,
      openServe,
      createTrySurfaces,
      mode: 'mcp-app',
      surfacesCsv: 'player',
      trustedHostConfig,
      upstreamHandlers: (method, url) => {
        if (url.pathname.endsWith('/model')) return { status: 200, body: { entries: [] } };
        if (url.pathname.includes('api/surfaces/discovery')) {
          return {
            status: 200,
            body: {
              endpoints: [
                { id: 'player-ep', kind: 'mcp_http', audience: 'player', enabled: true },
                { id: 'admin-ep', kind: 'mcp_http', audience: 'admin', enabled: false },
              ],
              views: [
                { endpoint: 'player-ep', surface_id: 'player', audience: 'player', enabled: true, host_modes: ['mcp-app'], frame_ancestors: ['https://host.example.com'] },
                { endpoint: 'admin-ep', surface_id: 'admin', audience: 'admin', enabled: false, host_modes: ['web'], frame_ancestors: [] },
              ],
            },
          };
        }
        if (url.pathname.includes('api/surfaces/views/player')) {
          return {
            status: 200,
            body: {
              view_instance_id: url.searchParams.get('view_instance_id'),
              principal_session_id: 'sess_player_live',
              endpoint: 'player-ep',
              surface_id: 'player',
              audience: 'player',
              world_id: '0123456789abcdef0123456789abcdef',
              capability_slots: [],
              view_ir: {
                schema_version: 'pdd.view-ir.v1',
                layout: { direction: 'column', children: [{ kind: 'text', text: 'Live Player Frame' }] },
                slots: [],
              },
            },
          };
        }
        return { status: 404, body: {} };
      },
    });
    try {
      assert.equal(run.served, true, String(run.serveError));
      const okFrame = await httpRequest(`${run.boundOrigin}/__pdd/surfaces/`, {
        headers: {
          'Sec-Fetch-Dest': 'iframe',
          'Sec-Fetch-Mode': 'navigate',
          'Sec-Fetch-Site': 'cross-site',
          Origin: 'https://host.example.com',
        },
      });
      assert.equal(okFrame.status, 200);
      assert.equal(okFrame.headers['content-type'], 'text/html;profile=mcp-app; charset=utf-8');
      assert.match(okFrame.headers['content-security-policy'], /frame-ancestors https:\/\/host\.example\.com/);
      assert.match(okFrame.headers['content-security-policy'], /connect-src 'none'/);
      assert.match(okFrame.body, /Live Player Frame/);
      assert.equal(okFrame.body.includes('admin'), false);

      const badOrigin = await httpRequest(`${run.boundOrigin}/__pdd/surfaces/`, {
        headers: {
          'Sec-Fetch-Dest': 'iframe',
          'Sec-Fetch-Mode': 'navigate',
          'Sec-Fetch-Site': 'cross-site',
          Origin: 'https://evil.example.com',
        },
      });
      assert.equal(badOrigin.status, 403);
      assert.equal((await httpRequest(`${run.boundOrigin}/__pdd/surfaces/api/views/admin`)).status, 404);
      assert.equal((await httpRequest(`${run.boundOrigin}/`)).status, 404);
    } finally {
      await run.cleanup();
    }
  }

  // Scenario 2: embed on real bundled 2.6.0 (no supportsEmbedHostMode) fails closed exit 5, 0 listeners
  {
    const run = await runWithRealOpenServe({
      rcDir,
      openServe,
      createTrySurfaces,
      mode: 'embed',
      surfacesCsv: 'player',
      trustedHostConfig,
      upstreamHandlers: () => ({ status: 200, body: {} }),
    });
    assert.equal(run.prepared.ok, false);
    assert.equal(run.prepared.exitCode, 5);
    assert.equal(run.prepared.errorCode, 'missing_embed_capability');
    assert.equal(run.served, false);
  }

  // Scenario 3: web --surfaces discovery 404, empty, and partial ALL fail closed with 0 HTTP/Screen fallback
  for (const [label, discReply, cfg, csv] of [
    ['discovery 404', { status: 404, body: {} }, trustedHostConfig, 'player'],
    ['empty discovery', { status: 200, body: { endpoints: [], views: [] } }, trustedHostConfig, 'player'],
    [
      'partial discovery',
      {
        status: 200,
        body: {
          endpoints: [{ id: 'player-ep', kind: 'web', audience: 'player', enabled: true }],
          views: [{ endpoint: 'player-ep', surface_id: 'player', audience: 'player', host_modes: ['web'], enabled: true }],
        },
      },
      {
        ...trustedHostConfig,
        views: [
          ...trustedHostConfig.views,
          { surfaceId: 'guide', endpoint: 'player-ep', audience: 'player', hostModes: ['web'], admitted: true },
        ],
      },
      'player,guide',
    ],
  ]) {
    const run = await runWithRealOpenServe({
      rcDir,
      openServe,
      createTrySurfaces,
      mode: 'web',
      surfacesCsv: csv,
      trustedHostConfig: cfg,
      upstreamHandlers: (_method, url) => {
        if (url.pathname.endsWith('/model')) {
          return {
            status: 200,
            body: {
              app_map: true,
              entries: [{ entry_path: 'prompts/api.prompt.md', operation: 'books', http: { method: 'GET', path: '/api/books' } }],
            },
          };
        }
        if (url.pathname.includes('api/surfaces/discovery')) return discReply;
        return { status: 404, body: {} };
      },
    });
    try {
      assert.equal(run.served, false, `${label}: must NOT fall back to ordinary HTTP/Screen server`);
      assert.ok(run.serveError, `${label}: openServe must fail closed`);
    } finally {
      await run.cleanup();
    }
  }

  // Scenarios 4, 5, 6, 7 combined on one real web --surfaces player live openServe instance:
  // - Model had ordinary HTTP /api/books + Screen (app_map: true) -> BOTH stripped (404)!
  // - Live discovery has TWO `player` entries (trusted player-ep/player vs untrusted admin-ep/admin) -> ONLY trusted admitted!
  // - worlds/mutate for widgets:admin on shared endpoint -> blocked (403); widgets:player -> 200!
  // - view_ir has descriptor.props.screens: ['player', 'admin'] -> 'admin' stripped!
  {
    let adminMutationReachedUpstream = false;
    const run = await runWithRealOpenServe({
      rcDir,
      openServe,
      createTrySurfaces,
      mode: 'web',
      surfacesCsv: 'player',
      trustedHostConfig,
      upstreamHandlers: (method, url, bodyText) => {
        if (url.pathname.endsWith('/model')) {
          return {
            status: 200,
            body: {
              app_map: true,
              entries: [
                { entry_path: 'prompts/api.prompt.md', operation: 'books', http: { method: 'GET', path: '/api/books' } },
              ],
            },
          };
        }
        if (url.pathname.includes('api/surfaces/discovery')) {
          return {
            status: 200,
            body: {
              endpoints: [
                { id: 'player-ep', kind: 'web', audience: 'player', enabled: true },
                { id: 'admin-ep', kind: 'web', audience: 'admin', enabled: true },
              ],
              views: [
                { endpoint: 'player-ep', surface_id: 'player', audience: 'player', enabled: true, host_modes: ['web'] },
                { endpoint: 'admin-ep', surface_id: 'player', audience: 'admin', enabled: true, host_modes: ['web'] },
                { endpoint: 'player-ep', surface_id: 'admin', audience: 'admin', enabled: true, host_modes: ['web'] },
              ],
              primary_view: 'player',
            },
          };
        }
        if (url.pathname.includes('api/surfaces/views/player')) {
          return {
            status: 200,
            body: {
              view_instance_id: url.searchParams.get('view_instance_id'),
              endpoint: 'player-ep',
              surface_id: 'player',
              audience: 'player',
              world_id: '0123456789abcdef0123456789abcdef',
              capability_slots: [],
              view_ir: {
                schema_version: 'pdd.view-ir.v1',
                layout: { direction: 'column', children: [{ kind: 'text', text: 'Web Player' }] },
                slots: [
                  {
                    kind: 'widget',
                    id: 'screens',
                    descriptor: { widget_type: 'counter', props: { screens: ['player', 'admin'] } },
                  },
                ],
              },
            },
          };
        }
        if (method === 'POST' && url.pathname.includes('api/surfaces/worlds/mutate')) {
          const doc = JSON.parse(bodyText || '{}');
          if (doc.partition_key === 'widgets:admin') adminMutationReachedUpstream = true;
          return {
            status: 200,
            body: {
              world_id: '0123456789abcdef0123456789abcdef',
              view_instance_id: url.searchParams.get('view_instance_id'),
              principal_session_id: '0'.repeat(64),
              world_seq: 2,
            },
          };
        }
        return { status: 404, body: {} };
      },
    });
    try {
      assert.equal(run.served, true, String(run.serveError));

      // Scenario 4: ordinary HTTP route & Screen root stripped (404)
      assert.equal((await httpRequest(`${run.boundOrigin}/api/books`)).status, 404);
      assert.equal((await httpRequest(`${run.boundOrigin}/`)).status, 404);

      // Scenario 5: discovery returns ONLY trusted (player-ep, player), never admin-ep or admin
      const discRes = await httpRequest(`${run.boundOrigin}/__pdd/surfaces/api/discovery`, {
        headers: { 'x-pdd-surface-request': '1' },
      });
      assert.equal(discRes.status, 200);
      const disc = JSON.parse(discRes.body);
      assert.deepEqual(disc.endpoints, [{ id: 'player-ep', kind: 'web' }]);
      assert.deepEqual(disc.views, [{ endpoint: 'player-ep', surface_id: 'player' }]);

      // Scenario 7: view_ir strips 'admin' from descriptor.props.screens
      const vid = '0123456789abcdef0123456789abcdef';
      const viewRes = await httpRequest(
        `${run.boundOrigin}/__pdd/surfaces/api/views/player?endpoint=player-ep&view_instance_id=${vid}`,
        { headers: { 'x-pdd-surface-request': '1' } },
      );
      assert.equal(viewRes.status, 200);
      const viewJson = JSON.parse(viewRes.body);
      assert.deepEqual(viewJson.view_ir.slots[0].descriptor.props.screens, ['player']);

      // Scenario 6: worlds/mutate for widgets:admin on shared player-ep blocked (403); widgets:player succeeds (200)
      const adminMut = await httpRequest(
        `${run.boundOrigin}/__pdd/surfaces/api/worlds/mutate?endpoint=player-ep&view_instance_id=${vid}`,
        {
          method: 'POST',
          headers: { 'x-pdd-surface-request': '1', 'content-type': 'application/json' },
          body: JSON.stringify({
            partition_key: 'widgets:admin',
            world_id: '0123456789abcdef0123456789abcdef',
            expected_world_seq: 1,
            updates: { 'widget:admin/c1': 1 },
          }),
        },
      );
      assert.equal(adminMut.status, 403);
      assert.equal(adminMutationReachedUpstream, false);

      const playerMut = await httpRequest(
        `${run.boundOrigin}/__pdd/surfaces/api/worlds/mutate?endpoint=player-ep&view_instance_id=${vid}`,
        {
          method: 'POST',
          headers: { 'x-pdd-surface-request': '1', 'content-type': 'application/json' },
          body: JSON.stringify({
            partition_key: 'widgets:player',
            world_id: '0123456789abcdef0123456789abcdef',
            expected_world_seq: 1,
            updates: { 'widget:player/c1': 1 },
          }),
        },
      );
      assert.equal(playerMut.status, 200);

      // Principal-wide revoke also blocked (403)
      const revokeRes = await httpRequest(
        `${run.boundOrigin}/__pdd/surfaces/api/revoke?endpoint=player-ep&view_instance_id=${vid}`,
        {
          method: 'POST',
          headers: { 'x-pdd-surface-request': '1', 'content-type': 'application/json' },
          body: JSON.stringify({}),
        },
      );
      assert.equal(revokeRes.status, 403);
    } finally {
      await run.cleanup();
    }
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
