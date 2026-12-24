import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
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

  assert.equal(isSupportedManagedServeClientVersion('2.6.0'), true);
  assert.equal(isSupportedManagedServeClientVersion('2.6.2'), true);
  assert.equal(isSupportedManagedServeClientVersion('2.5.9'), false);
  assert.equal(isSupportedManagedServeClientVersion('2.6.0-rc.1'), false);
  assert.equal(isSupportedManagedServeClientVersion('3.0.0'), false);

  const capableRunTry = async () => 0;
  Object.defineProperty(capableRunTry, 'supportsMcpAppPreview', { value: true });
  Object.defineProperty(capableRunTry, 'supportsInteractiveMcpApp', { value: true });
  assert.equal(runtimeSupportsMcpAppPreview({ runTry: capableRunTry }), true);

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
  assert.equal(mcpOk.options['--surfaces'], 'player');
  assert.equal(mcpOk.options.surfaceProfile, undefined);
  assert.deepEqual(mcpOk.ports.mcpApp, {
    hostOrigin: 'https://host.example.com',
    endpoint: 'player-mcp',
    surfaceId: 'player',
    audience: 'player',
    principal_session_id: 'sess_player_1',
    actions: ['play_move'],
  });
  assert.deepEqual(mcpOk.ports.managedHost.surfaces, ['player']);

  // Valid embed (maps to surfaceProfile.mode='embed' for 2.6.x compatibility and omits mcpApp)
  const embedOk = prepareManagedServeRun({
    mod: { runTry: capableRunTry },
    located: { version: '2.6.2' },
    payload: {
      options: { '--serve': '4318', '--host-mode': 'embed', '--surfaces': 'player, viewer' },
    },
    ports: { trustedHostConfig, mcpApp: { stale: true } },
    env: {},
  });
  assert.equal(embedOk.ok, true);
  assert.equal(embedOk.options['--host-mode'], undefined);
  assert.deepEqual(embedOk.options.surfaceProfile, {
    mode: 'embed',
    frameAncestors: ['https://embed.example.com'],
  });
  assert.equal(embedOk.ports.mcpApp, undefined);
  assert.deepEqual(embedOk.ports.managedHost.surfaces, ['player', 'viewer']);

  // Fail-closed: missing pin, unsupported version, omitted capability, mismatched audience, ambiguous selection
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
  // P1-1 fail-closed: --surfaces without trusted_host_config.views must refuse (zero silent web fallback).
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
  assert.equal(
    planManagedServe({
      serve: true,
      host_mode: 'embed',
      surfaces_csv: 'player',
      client_version: '2.6.2',
      trusted_host_config: { frameAncestors: ['https://embed.example.com'] },
    }).error_code,
    'missing_pin',
  );

  // Trusted host config file loader: rejects both-set and symlinks.
  const bothEnv = loadTrustedHostConfig({
    env: {
      PDD_TRUSTED_HOST_CONFIG: '{}',
      PDD_TRUSTED_HOST_CONFIG_FILE: '/tmp/host.json',
    },
  });
  assert.equal(bothEnv.ok, false);
  assert.equal(bothEnv.exitCode, 2);

  const dir = mkdtempSync(join(tmpdir(), 'pdd-host-cfg-'));
  try {
    const realFile = join(dir, 'host.json');
    const linkFile = join(dir, 'host-link.json');
    writeFileSync(realFile, JSON.stringify(trustedHostConfig));
    symlinkSync(realFile, linkFile);
    const loadedReal = loadTrustedHostConfig({
      cwd: dir,
      env: { PDD_TRUSTED_HOST_CONFIG_FILE: 'host.json' },
    });
    assert.equal(loadedReal.ok, true);
    assert.equal(loadedReal.config.hostOrigin, 'https://host.example.com');
    const loadedLink = loadTrustedHostConfig({
      cwd: dir,
      env: { PDD_TRUSTED_HOST_CONFIG_FILE: 'host-link.json' },
    });
    assert.equal(loadedLink.ok, false);
    assert.equal(loadedLink.exitCode, 2);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('withAdmittedSurfaceFilter strips excluded surfaces from discovery and blocks excluded view/slot requests', async () => {
  const upstreamCalls = [];
  const fakeFetch = async url => {
    upstreamCalls.push(String(url));
    if (String(url).endsWith('/api/surfaces/discovery')) {
      return new Response(
        JSON.stringify({
          endpoints: [
            { id: 'player-web', kind: 'web' },
            { id: 'admin-web', kind: 'web' },
          ],
          views: [
            { endpoint: 'player-web', surface_id: 'player', host_modes: ['web'] },
            { endpoint: 'admin-web', surface_id: 'admin', host_modes: ['web'] },
          ],
          primary_view: 'admin',
        }),
        { status: 200, headers: { 'content-type': 'application/json' } },
      );
    }
    return new Response(JSON.stringify({ ok: true }), {
      status: 200,
      headers: { 'content-type': 'application/json' },
    });
  };
  const filtered = withAdmittedSurfaceFilter(fakeFetch, ['player']);

  const discRes = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/discovery');
  assert.equal(discRes.status, 200);
  const disc = await discRes.json();
  assert.deepEqual(disc.views.map(v => v.surface_id), ['player']);
  assert.deepEqual(disc.endpoints.map(e => e.id), ['player-web']);
  assert.equal(disc.primary_view, undefined);

  const adminView = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/views/admin');
  assert.equal(adminView.status, 404);
  const adminSlot = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/slots/admin/s1');
  assert.equal(adminSlot.status, 404);
  assert.equal(upstreamCalls.some(u => u.includes('/admin')), false);

  const playerView = await filtered('http://127.0.0.1:9999/s/abc/api/surfaces/views/player');
  assert.equal(playerView.status, 200);
});
