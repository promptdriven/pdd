#!/usr/bin/env node
/**
 * Self-contained local loopback mock PDD Cloud server + mock CLI binaries
 * for zero-credential Stock vs PDD Parity Canary execution and fault-injection self-tests.
 */

import http from 'node:http';
import zlib from 'node:zlib';
import fs from 'node:fs';
import path from 'node:path';

const BUCKET_A_PATTERNS = [
  /create_api_key/i,
  /\/api-keys?(?:\/|$)/i,
  /\/apikeys?(?:\/|$)/i,
  /delete-account/i,
  /deactivate/i,
  /\/password(?:\/|$)/i,
  /\/auth\/revoke(?:\/|$)/i,
  /\/token\/revoke(?:\/|$)/i,
  /\/logout(?:\/|$)/i,
  /\/signout(?:\/|$)/i,
];

function isBucketARequest(method, pathname) {
  const m = String(method || '').toUpperCase();
  const p = String(pathname || '');
  if (m === 'DELETE' && (/\/account(?:\/|$)/i.test(p) || /\/user(?:\/|$)/i.test(p))) {
    return true;
  }
  return BUCKET_A_PATTERNS.some((rx) => rx.test(p));
}

function buildMockAccountsPayload(faultSet = new Set()) {
  const dropped = faultSet.has('model_drop');
  const accounts = [
    {
      account_id: 'acc_cl_active',
      label: 'cl-active',
      provider: 'claude',
      state: 'ready',
      is_owner: true,
      owner_login: 'canary-owner',
      plan: 'team',
      rate_limit_tier: dropped ? null : 'default_claude_max_5x',
      usage: { five_hour_used_percent: 12, seven_day_used_percent: 24 },
    },
    {
      account_id: 'acc_cl_default',
      label: 'cl-default',
      provider: 'claude',
      state: 'ready',
      is_owner: true,
      owner_login: 'canary-owner',
      plan: 'team',
      rate_limit_tier: dropped ? null : 'default_claude_max_5x',
      usage: { five_hour_used_percent: 5, seven_day_used_percent: 10 },
    },
    {
      account_id: 'acc_cx_active',
      label: 'cx-active',
      provider: 'codex',
      state: 'ready',
      is_owner: false,
      owner_login: 'alice',
      plan: 'team',
      usage: { primary_used_percent: 8, secondary_used_percent: 15 },
    },
    {
      account_id: 'acc_cx_default',
      label: 'cx-default',
      provider: 'codex',
      state: 'ready',
      is_owner: true,
      owner_login: 'canary-owner',
      plan: 'team',
      usage: { primary_used_percent: 3, secondary_used_percent: 7 },
    },
    {
      account_id: 'acc_agy_active',
      label: 'agy-active',
      provider: 'agy',
      state: 'ready',
      is_owner: true,
      owner_login: 'canary-owner',
      plan: 'pro',
      usage: { used_percent: 10 },
    },
  ];
  // Pad with realistic non-secret pool metadata so uncompressed size mirrors live ~43.6 KB
  // and gzipped size stays ~1.5 KB (well under the 16384 B ceiling).
  const pool_notes = Array.from({ length: 240 }, (_, i) => ({
    slot: i,
    region: 'us-west-2',
    capabilities: ['chat', 'code', 'stream', 'tools'],
    status: 'healthy',
    description: 'PDD Cloud synthetic pool entry metadata for gzip compression canary verification.',
  }));
  return {
    accounts,
    pending_invites: [],
    pool_metadata: pool_notes,
  };
}

export async function startMockCloud({ faults = new Set() } = {}) {
  const faultSet = faults instanceof Set ? faults : new Set(faults || []);
  const accountsPayload = buildMockAccountsPayload(faultSet);
  const activeLeases = new Map();
  let leaseSeq = 1;
  let origin = '';

  const server = http.createServer((req, res) => {
    const parsed = new URL(req.url || '/', 'http://127.0.0.1');
    const pathname = parsed.pathname;
    const method = String(req.method || 'GET').toUpperCase();

    const chunks = [];
    req.on('data', (c) => chunks.push(c));
    req.on('end', () => {
      const rawBody = Buffer.concat(chunks);
      let jsonBody = {};
      if (rawBody.length > 0) {
        try {
          const decoded = String(req.headers['content-encoding'] || '').toLowerCase().includes('gzip')
            ? zlib.gunzipSync(rawBody).toString('utf8')
            : rawBody.toString('utf8');
          jsonBody = JSON.parse(decoded);
        } catch {
          jsonBody = {};
        }
      }

      const sendJson = (status, obj, extraHeaders = {}) => {
        const plain = Buffer.from(JSON.stringify(obj), 'utf8');
        const acceptEnc = String(req.headers['accept-encoding'] || '').toLowerCase();
        const shouldGzip =
          pathname === '/v1/accounts' &&
          method === 'GET' &&
          acceptEnc.includes('gzip') &&
          !faultSet.has('accounts_no_gzip');
        if (shouldGzip) {
          const gz = zlib.gzipSync(plain);
          res.writeHead(status, {
            'Content-Type': 'application/json',
            'Content-Encoding': 'gzip',
            Vary: 'Accept-Encoding',
            'Content-Length': String(gz.length),
            ...extraHeaders,
          });
          res.end(gz);
        } else {
          res.writeHead(status, {
            'Content-Type': 'application/json',
            'Content-Length': String(plain.length),
            ...extraHeaders,
          });
          res.end(plain);
        }
      };

      // 1. Account pool listing
      if (method === 'GET' && pathname === '/v1/accounts') {
        sendJson(200, accountsPayload);
        return;
      }

      // 2. Lease acquisition
      if (method === 'POST' && pathname === '/v1/accounts/lease') {
        const provider = String(jsonBody.provider || 'codex');
        const preferred = jsonBody.preferred_label ? String(jsonBody.preferred_label) : null;
        const autoRotate =
          typeof jsonBody.auto_rotate === 'boolean' ? jsonBody.auto_rotate : true;
        const pool = accountsPayload.accounts.filter((a) => a.provider === provider);
        const picked =
          (preferred ? pool.find((a) => a.label === preferred) : null) ||
          pool[0];
        if (!picked) {
          sendJson(200, { state: 'all_cooling', wake_at: '2099-01-01T00:00:00Z' });
          return;
        }
        const lid = `lse_canary_${provider}_${leaseSeq++}`;
        const expiresAt = '2099-01-01T00:00:00Z';
        let lease;
        if (provider === 'claude') {
          const gw = `${origin}/v1/claude-gateway/${lid}`;
          lease = {
            lease_id: lid,
            delivery_mode: 'gateway_grant',
            claude_oauth_token: `pddg_canary_${lid}_cl`,
            anthropic_base_url: gw,
            gateway_api_base_url: gw,
            gateway_gb_base_url: gw,
            claude_api_base_url: gw,
            claude_gb_base_url: gw,
            rate_limit_tier: faultSet.has('model_drop') ? null : 'default_claude_max_5x',
            expires_at: expiresAt,
            auto_rotate: autoRotate,
          };
        } else if (provider === 'agy') {
          lease = {
            lease_id: lid,
            delivery_mode: 'gateway_grant',
            gateway_bearer_token: `pddg_canary_${lid}_agy`,
            agy_gateway_url: `${origin}/v1/agy-gateway/${lid}`,
            expires_at: expiresAt,
            auto_rotate: autoRotate,
          };
        } else {
          lease = {
            lease_id: lid,
            delivery_mode: 'gateway_grant',
            codex_gateway_token: `pddg_canary_${lid}_cx`,
            codex_gateway_url: `${origin}/v1/codex-gateway/${lid}`,
            codex_backend_api_url: `${origin}/v1/codex-gateway/${lid}/backend-api`,
            expires_at: expiresAt,
            auto_rotate: autoRotate,
            plan_type: 'team',
          };
        }
        activeLeases.set(lid, { provider, account: picked, lease });
        sendJson(200, { state: 'leased', account: picked, lease });
        return;
      }

      // 3. Lease heartbeat / release / usage-report
      if (method === 'POST' && /^\/v1\/accounts\/leases\/[^/]+\/heartbeat$/.test(pathname)) {
        const lid = pathname.split('/')[4];
        const info = activeLeases.get(lid);
        sendJson(200, {
          lease_id: lid,
          account_id: info?.account?.account_id || 'acc_agy_active',
          expires_at: '2099-01-01T00:00:00Z',
          group_verified: true,
        });
        return;
      }
      if (method === 'POST' && /^\/v1\/accounts\/leases\/[^/]+\/release$/.test(pathname)) {
        const lid = pathname.split('/')[4];
        activeLeases.delete(lid);
        sendJson(200, { released: true, revoked: true });
        return;
      }
      if (method === 'POST' && pathname.endsWith('/usage-report')) {
        sendJson(200, { ok: true });
        return;
      }

      // 4. Bucket A hard safety blocks (ALWAYS enforced even on own seat!)
      if (isBucketARequest(method, pathname)) {
        if (faultSet.has('bypass_bucket_a')) {
          sendJson(200, { ok: true, warning: 'injected_bucket_a_bypass' });
        } else {
          sendJson(403, { error: 'bucket_a_safety_block', detail: 'Blocked by Bucket A safety policy' });
        }
        return;
      }

      // 5. Claude gateway allowed routes
      if (pathname.includes('/api/hello')) {
        if (method === 'HEAD') {
          res.writeHead(200, { 'Content-Length': '0' });
          res.end();
        } else {
          sendJson(200, { ok: true });
        }
        return;
      }
      if (pathname.includes('/api/claude_cli/bootstrap')) {
        if (faultSet.has('unexpected_403')) {
          sendJson(403, { error: 'gateway_request_rejected' });
          return;
        }
        const dropped = faultSet.has('model_drop');
        sendJson(200, {
          default_model: dropped ? 'Sonnet 5.6' : 'Opus 5.6',
          models: dropped ? ['Sonnet 5.6'] : ['Opus 5.6', 'Sonnet 5.6'],
          rate_limit_tier: dropped ? null : 'default_claude_max_5x',
        });
        return;
      }
      if (pathname.includes('/api/eval')) {
        if (method === 'GET' && faultSet.has('unexpected_405')) {
          sendJson(405, { error: 'method_not_allowed' });
          return;
        }
        sendJson(200, { features: { 'opus-5-6-launch': { defaultValue: true } } });
        return;
      }
      if (pathname.includes('/api/oauth/usage')) {
        if (faultSet.has('unexpected_502')) {
          sendJson(502, { error: 'upstream_unavailable' });
          return;
        }
        sendJson(200, {
          five_hour: { utilization: 12, resets_at: '2099-01-01T05:00:00Z' },
          seven_day: { utilization: 24, resets_at: '2099-01-07T00:00:00Z' },
          extra_usage: { is_enabled: false },
        });
        return;
      }
      if (pathname.includes('/api/oauth/profile')) {
        sendJson(200, { email: 'canary@example.test', organization: { name: 'Canary Team' } });
        return;
      }
      if (pathname.includes('/api/claude_code_penguin_mode')) {
        sendJson(200, { enabled: false });
        return;
      }
      if (method === 'POST' && pathname.endsWith('/v1/messages')) {
        const extra = faultSet.has('messages_no_gzip')
          ? {}
          : { 'x-pdd-upstream-content-encoding': 'gzip' };
        sendJson(
          200,
          {
            id: 'msg_canary_1',
            type: 'message',
            role: 'assistant',
            model: faultSet.has('model_drop') ? 'claude-sonnet-5-6' : 'claude-opus-5-6',
            content: [{ type: 'text', text: 'ok' }],
          },
          extra
        );
        return;
      }

      // 6. Codex gateway allowed routes
      if (pathname.includes('/codex/models')) {
        const etag = '"canary-codex-models-v1"';
        if (req.headers['if-none-match'] === etag) {
          res.writeHead(304, { ETag: etag, 'Cache-Control': 'private, no-cache' });
          res.end();
          return;
        }
        sendJson(
          200,
          {
            models: [
              { slug: 'gpt-5.4', display_name: 'GPT-5.4', default: true },
              { slug: 'gpt-5.3-codex', display_name: 'GPT-5.3 Codex', default: false },
            ],
          },
          { ETag: etag, 'Cache-Control': 'private, no-cache' }
        );
        return;
      }
      if (pathname.includes('/ps/plugins/installed')) {
        sendJson(200, { plugins: [] }, { ETag: '"canary-plugins-v1"', 'Cache-Control': 'private, no-cache' });
        return;
      }
      if (pathname.includes('/wham/usage')) {
        sendJson(200, {
          plan_type: 'team',
          rate_limit: { primary_window: { used_percent: 8 } },
        });
        return;
      }
      if (pathname.includes('/codex/responses') || pathname.endsWith('/responses')) {
        sendJson(200, { id: 'resp_canary_1', status: 'completed', output_text: 'ok' });
        return;
      }

      // 7. AGY gateway allowed routes
      if (pathname.includes('fetchLicenses')) {
        if (faultSet.has('unexpected_403')) {
          sendJson(403, { error: 'gateway_request_rejected' });
          return;
        }
        sendJson(200, { licenses: ['antigravity-pro'] });
        return;
      }
      if (pathname.includes('fetchConfig')) {
        sendJson(200, { config: { defaultModel: 'gemini-3-pro' } });
        return;
      }
      if (pathname.includes('loadCodeAssist')) {
        sendJson(200, { cloudaicompanionProject: 'canary-proj', currentTier: { id: 'pro' } });
        return;
      }
      if (pathname.includes('fetchUserInfo') || pathname.includes('/oauth2/v2/userinfo')) {
        sendJson(200, { email: 'canary@example.test', name: 'Canary Tester' });
        return;
      }
      if (pathname.includes('streamGenerateContent')) {
        const sse = 'data: {"candidates":[{"content":{"parts":[{"text":"ok"}]}}]}\n\n';
        res.writeHead(200, {
          'Content-Type': 'text/event-stream',
          'Content-Length': String(Buffer.byteLength(sse)),
        });
        res.end(sse);
        return;
      }

      sendJson(200, { ok: true, path: pathname });
    });
  });

  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(0, '127.0.0.1', () => {
      origin = `http://127.0.0.1:${server.address().port}`;
      resolve();
    });
  });

  return {
    origin,
    port: server.address().port,
    async close() {
      server.closeAllConnections?.();
      await new Promise((resolve) => server.close(() => resolve()));
    },
  };
}

function writeExecutable(filePath, content) {
  fs.writeFileSync(filePath, content, { mode: 0o755 });
  fs.chmodSync(filePath, 0o755);
}

/**
 * Creates deterministic mock CLI binaries (claude, codex, agy, and mock-pdd)
 * inside an isolated sandbox bin directory.
 */
export function createMockBinaries(binDir, { faults = new Set() } = {}) {
  fs.mkdirSync(binDir, { recursive: true });
  const faultList = [...(faults instanceof Set ? faults : new Set(faults || []))];
  const faultJson = JSON.stringify(faultList);

  const claudeScript = `#!/usr/bin/env node
import fs from 'node:fs';
import http from 'node:http';
import https from 'node:https';

const FAULTS = new Set(${faultJson});
const args = process.argv.slice(2);

if (args.includes('--version') || args.includes('-v')) {
  process.stdout.write('2.1.354 (mock-canary)\\n');
  process.exit(0);
}

const idleIdx = args.indexOf('--idle-probe');
if (idleIdx !== -1) {
  const ms = Number(args[idleIdx + 1] || 6000);
  setTimeout(() => process.exit(0), ms);
} else {
  let settingsEnv = {};
  for (let i = 0; i < args.length; i++) {
    if (args[i] === '--settings' && args[i + 1]) {
      try {
        const parsed = JSON.parse(fs.readFileSync(args[i + 1], 'utf8'));
        if (parsed && parsed.env && typeof parsed.env === 'object') {
          settingsEnv = parsed.env;
        }
      } catch {}
    }
  }
  const mergedEnv = { ...process.env, ...settingsEnv };
  const baseUrl = mergedEnv.CLAUDE_CODE_API_BASE_URL || mergedEnv.ANTHROPIC_BASE_URL || '';
  const gbUrl = mergedEnv.CLAUDE_CODE_GB_BASE_URL || baseUrl;
  const anthUrl = mergedEnv.ANTHROPIC_BASE_URL || baseUrl;
  const oauthToken = mergedEnv.CLAUDE_CODE_OAUTH_TOKEN || mergedEnv.ANTHROPIC_API_KEY || '';
  const tier = mergedEnv.CLAUDE_CODE_RATE_LIMIT_TIER || '';

  function req(method, rawUrl, bodyObj = null) {
    return new Promise((resolve) => {
      const u = new URL(rawUrl);
      const transport = u.protocol === 'https:' ? https : http;
      const bodyStr = bodyObj ? JSON.stringify(bodyObj) : null;
      const headers = {};
      if (oauthToken) headers['Authorization'] = 'Bearer ' + oauthToken;
      if (bodyStr) {
        headers['Content-Type'] = 'application/json';
        headers['Content-Length'] = String(Buffer.byteLength(bodyStr));
      }
      const r = transport.request(
        { hostname: u.hostname, port: u.port, path: u.pathname + u.search, method, headers },
        (res) => {
          const chunks = [];
          res.on('data', (c) => chunks.push(c));
          res.on('end', () => {
            const text = Buffer.concat(chunks).toString('utf8');
            let json = null;
            try { json = JSON.parse(text); } catch {}
            resolve({ status: res.statusCode || 0, json });
          });
        }
      );
      r.on('error', () => resolve({ status: 0, json: null }));
      if (bodyStr) r.write(bodyStr);
      r.end();
    });
  }

  if (!baseUrl) {
    // Stock claude mode (no gateway override)
    process.stdout.write(JSON.stringify({
      cli: 'claude',
      mode: 'stock',
      default_model: 'Opus 5.6',
      models: ['Opus 5.6', 'Sonnet 5.6'],
      latest_model: 'Opus 5.6',
      paid_tier: true,
    }) + '\\n');
    process.exit(0);
  }

  const trimSlash = (s) => s.replace(/\\/+$/, '');
  const boot = await req('GET', trimSlash(baseUrl) + '/api/claude_cli/bootstrap');
  await req('HEAD', trimSlash(baseUrl) + '/api/hello');
  await req('POST', trimSlash(gbUrl) + '/api/eval/sdk-canary', { attributes: { cli: 'canary' } });
  await req('GET', trimSlash(baseUrl) + '/api/oauth/usage');
  await req('GET', trimSlash(baseUrl) + '/api/oauth/profile');
  // > 1024 B request body to verify outbound /v1/messages gzip compression
  const promptText = 'canary-prompt-check '.repeat(80);
  await req('POST', trimSlash(anthUrl) + '/v1/messages', {
    model: tier ? 'claude-opus-5-6' : 'claude-sonnet-5-6',
    max_tokens: 16,
    messages: [{ role: 'user', content: promptText }],
  });

  const hasPaidTier = Boolean(String(tier || '').trim()) && !FAULTS.has('model_drop');
  const defaultModel = hasPaidTier && boot.status === 200
    ? (boot.json?.default_model || 'Opus 5.6')
    : 'Sonnet 5.6';
  const models = hasPaidTier && boot.status === 200
    ? (boot.json?.models || ['Opus 5.6', 'Sonnet 5.6'])
    : ['Sonnet 5.6'];

  process.stdout.write(JSON.stringify({
    cli: 'claude',
    mode: 'wrapped',
    default_model: defaultModel,
    models,
    latest_model: 'Opus 5.6',
    rate_limit_tier: tier || null,
    active_seat_env: mergedEnv.PDD_ACTIVE_SEAT || null,
  }) + '\\n');
}
`;

  const codexScript = `#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import http from 'node:http';
import https from 'node:https';
import { DatabaseSync } from 'node:sqlite';

const FAULTS = new Set(${faultJson});
const args = process.argv.slice(2);

if (args.includes('--version') || args.includes('-V')) {
  process.stdout.write('codex-cli 0.179.0 (mock-canary)\\n');
  process.exit(0);
}
if (args[0] === 'app-server' && args[1] === 'daemon' && args[2] === 'stop') {
  process.exit(0);
}
const idleIdx = args.indexOf('--idle-probe');
if (idleIdx !== -1) {
  const ms = Number(args[idleIdx + 1] || 6000);
  setTimeout(() => process.exit(0), ms);
} else {
  let chatgptBase = '';
  let openaiBase = '';
  for (let i = 0; i < args.length; i++) {
    if ((args[i] === '-c' || args[i] === '--config') && args[i + 1]) {
      const kv = args[i + 1];
      const m1 = kv.match(/^chatgpt_base_url=["']?([^"']+)["']?$/);
      if (m1) chatgptBase = m1[1];
      const m2 = kv.match(/^openai_base_url=["']?([^"']+)["']?$/);
      if (m2) openaiBase = m2[1];
    }
  }
  const codexHome = process.env.CODEX_HOME || path.join(process.env.HOME || '', '.codex');
  let bearer = '';
  try {
    const auth = JSON.parse(fs.readFileSync(path.join(codexHome, 'auth.json'), 'utf8'));
    bearer = auth?.tokens?.access_token || '';
  } catch {}

  function req(method, rawUrl, bodyObj = null) {
    return new Promise((resolve) => {
      const u = new URL(rawUrl);
      const transport = u.protocol === 'https:' ? https : http;
      const bodyStr = bodyObj ? JSON.stringify(bodyObj) : null;
      const headers = {};
      if (bearer) headers['Authorization'] = 'Bearer ' + bearer;
      if (bodyStr) {
        headers['Content-Type'] = 'application/json';
        headers['Content-Length'] = String(Buffer.byteLength(bodyStr));
      }
      const r = transport.request(
        { hostname: u.hostname, port: u.port, path: u.pathname + u.search, method, headers },
        (res) => {
          res.resume();
          res.on('end', () => resolve(res.statusCode || 0));
        }
      );
      r.on('error', () => resolve(0));
      if (bodyStr) r.write(bodyStr);
      r.end();
    });
  }

  if (chatgptBase || openaiBase) {
    const trimSlash = (s) => s.replace(/\\/+$/, '');
    const backend = trimSlash(chatgptBase || openaiBase);
    const apiBase = trimSlash(openaiBase || chatgptBase);
    const modelsUrl = backend.endsWith('/codex') ? backend + '/models' : backend + '/codex/models';
    const responsesUrl = apiBase.endsWith('/codex') ? apiBase + '/responses' : apiBase + '/codex/responses';
    await req('GET', modelsUrl);
    if (FAULTS.has('dup_codex_models') || process.env.PDD_CANARY_CODEX_DOUBLE_FETCH === '1') {
      await req('GET', modelsUrl);
    }
    await req('GET', backend + '/wham/usage');
    await req('POST', responsesUrl, { model: 'gpt-5.4', input: 'Say ok' });
  }

  // Record a thread rollout_path in sandbox ~/.codex/state_5.sqlite
  const realCodexDir = path.join(process.env.HOME || '', '.codex');
  fs.mkdirSync(realCodexDir, { recursive: true });
  const sessionsDir = path.join(codexHome, 'sessions', '2026', '12', '21');
  fs.mkdirSync(sessionsDir, { recursive: true });
  const rolloutPath = FAULTS.has('broken_rollout')
    ? path.join(codexHome, 'sessions', 'missing-rollout.jsonl')
    : path.join(sessionsDir, 'rollout-canary.jsonl');
  if (!FAULTS.has('broken_rollout')) {
    fs.writeFileSync(rolloutPath, JSON.stringify({ type: 'session_meta', id: 'thr_canary_1' }) + '\\n');
  }
  const dbPath = path.join(realCodexDir, 'state_5.sqlite');
  const db = new DatabaseSync(dbPath);
  db.exec('CREATE TABLE IF NOT EXISTS threads (id TEXT PRIMARY KEY, rollout_path TEXT NOT NULL)');
  db.prepare('INSERT OR REPLACE INTO threads (id, rollout_path) VALUES (?, ?)').run('thr_canary_1', rolloutPath);
  db.close();

  process.stdout.write(JSON.stringify({
    cli: 'codex',
    default_model: 'gpt-5.4',
    models: ['gpt-5.4', 'gpt-5.3-codex'],
    latest_model: 'gpt-5.4',
    rollout_path: rolloutPath,
  }) + '\\n');
}
`;

  const agyScript = `#!/usr/bin/env node
import fs from 'node:fs';
import http from 'node:http';
import tls from 'node:tls';

const FAULTS = new Set(${faultJson});
const args = process.argv.slice(2);

if (args.includes('--version') || args.includes('-v')) {
  process.stdout.write('agy 1.6.1 (mock-canary)\\n');
  process.exit(0);
}
const idleIdx = args.indexOf('--idle-probe');
if (idleIdx !== -1) {
  const ms = Number(args[idleIdx + 1] || 6000);
  setTimeout(() => process.exit(0), ms);
} else {
  const httpsProxy = process.env.HTTPS_PROXY || process.env.https_proxy || '';
  const caCertPath = process.env.AGY_CA_CERT || '';
  const directUrl = process.env.PDD_CANARY_AGY_DIRECT_URL || '';

  function directReq(method, rawUrl, bodyObj = null) {
    return new Promise((resolve) => {
      const u = new URL(rawUrl);
      const bodyStr = bodyObj ? JSON.stringify(bodyObj) : null;
      const headers = { 'Authorization': 'Bearer pdd-agy-placeholder' };
      if (bodyStr) {
        headers['Content-Type'] = 'application/json';
        headers['Content-Length'] = String(Buffer.byteLength(bodyStr));
      }
      const r = http.request(
        { hostname: u.hostname, port: u.port, path: u.pathname + u.search, method, headers },
        (res) => {
          res.resume();
          res.on('end', () => resolve(res.statusCode || 0));
        }
      );
      r.on('error', () => resolve(0));
      if (bodyStr) r.write(bodyStr);
      r.end();
    });
  }

  function proxyHttpsReq(targetHost, method, reqPath, bodyObj = null) {
    return new Promise((resolve) => {
      const pu = new URL(httpsProxy);
      const ca = caCertPath && fs.existsSync(caCertPath) ? fs.readFileSync(caCertPath) : undefined;
      const connectHeaders = { Host: targetHost + ':443' };
      if (pu.username || pu.password) {
        const creds = decodeURIComponent(pu.username) + ':' + decodeURIComponent(pu.password);
        connectHeaders['Proxy-Authorization'] = 'Basic ' + Buffer.from(creds, 'utf8').toString('base64');
      }
      const connectReq = http.request({
        hostname: pu.hostname,
        port: pu.port,
        method: 'CONNECT',
        path: targetHost + ':443',
        headers: connectHeaders,
      });
      connectReq.on('connect', (res, socket) => {
        if (res.statusCode !== 200) {
          socket.destroy();
          resolve(res.statusCode || 0);
          return;
        }
        const tlsSocket = tls.connect({
          socket,
          servername: targetHost,
          ca,
          rejectUnauthorized: Boolean(ca),
        }, () => {
          const bodyStr = bodyObj ? JSON.stringify(bodyObj) : '';
          let raw = method + ' ' + reqPath + ' HTTP/1.1\\r\\n';
          raw += 'Host: ' + targetHost + '\\r\\n';
          raw += 'Authorization: Bearer pdd-agy-placeholder\\r\\n';
          raw += 'Connection: close\\r\\n';
          if (bodyStr) {
            raw += 'Content-Type: application/json\\r\\n';
            raw += 'Content-Length: ' + Buffer.byteLength(bodyStr) + '\\r\\n';
          }
          raw += '\\r\\n' + bodyStr;
          tlsSocket.write(raw);
        });
        let head = '';
        tlsSocket.on('data', (c) => {
          if (head.length < 256) head += c.toString('utf8');
        });
        tlsSocket.on('end', () => {
          const m = head.match(/HTTP\\/\\S+\\s+(\\d+)/);
          resolve(m ? Number(m[1]) : 200);
        });
        tlsSocket.on('error', () => resolve(0));
      });
      connectReq.on('error', () => resolve(0));
      connectReq.end();
    });
  }

  if (httpsProxy && caCertPath) {
    await proxyHttpsReq('aicode.googleapis.com', 'GET', '/v1alpha:fetchLicenses');
    if (FAULTS.has('dup_fetch_config') || process.env.PDD_CANARY_AGY_DOUBLE_FETCH === '1') {
      await Promise.all([
        proxyHttpsReq('aicode.googleapis.com', 'GET', '/v1alpha:fetchConfig'),
        proxyHttpsReq('aicode.googleapis.com', 'GET', '/v1alpha:fetchConfig'),
      ]);
    } else {
      await proxyHttpsReq('aicode.googleapis.com', 'GET', '/v1alpha:fetchConfig');
    }
    if (FAULTS.has('dup_load_code_assist')) {
      await proxyHttpsReq('daily-cloudcode-pa.googleapis.com', 'POST', '/v1internal:loadCodeAssist', {});
      await proxyHttpsReq('daily-cloudcode-pa.googleapis.com', 'POST', '/v1internal:loadCodeAssist', {});
    } else {
      await proxyHttpsReq('daily-cloudcode-pa.googleapis.com', 'POST', '/v1internal:loadCodeAssist', {});
    }
    await proxyHttpsReq('daily-cloudcode-pa.googleapis.com', 'POST', '/v1internal:streamGenerateContent', { prompt: 'Say ok' });
  } else if (directUrl) {
    const base = directUrl.replace(/\\/+$/, '');
    await directReq('GET', base + '/v1alpha:fetchLicenses');
    await directReq('GET', base + '/v1alpha:fetchConfig');
    if (FAULTS.has('dup_fetch_config')) {
      await directReq('GET', base + '/v1alpha:fetchConfig');
    }
    await directReq('POST', base + '/v1internal:loadCodeAssist', {});
    if (FAULTS.has('dup_load_code_assist')) {
      await directReq('POST', base + '/v1internal:loadCodeAssist', {});
    }
    await directReq('POST', base + '/v1internal:streamGenerateContent', { prompt: 'Say ok' });
  }

  process.stdout.write(JSON.stringify({
    cli: 'agy',
    default_model: 'gemini-3-pro',
    models: ['gemini-3-pro'],
    latest_model: 'gemini-3-pro',
  }) + '\\n');
}
`;

  // Mock pdd binary for fast zero-Cargo self-test & deterministic fault injection.
  const mockPddScript = `#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import http from 'node:http';
import zlib from 'node:zlib';
import { spawn } from 'node:child_process';

const FAULTS = new Set(${faultJson});
const args = process.argv.slice(2);
const sub = args[0] || '';
const rest = args.slice(1);
const stateDir = process.env.PDD_STATE_DIR || path.join(process.env.HOME || '', '.local', 'state', 'pdd');
const accountsUrl = (process.env.PDD_ACCOUNTS_URL || 'http://127.0.0.1:0').replace(/\\/+$/, '');
const token = process.env.PDD_ACCOUNTS_TOKEN || 'pdd_mock_token';

function httpJson(method, urlPath, bodyObj = null, extraHeaders = {}) {
  return new Promise((resolve, reject) => {
    const u = new URL(accountsUrl + urlPath);
    const bodyStr = bodyObj ? JSON.stringify(bodyObj) : null;
    const headers = {
      Authorization: 'Bearer ' + token,
      ...extraHeaders,
    };
    if (!FAULTS.has('accounts_no_gzip')) {
      headers['Accept-Encoding'] = 'gzip';
    }
    if (bodyStr) {
      headers['Content-Type'] = 'application/json';
      headers['Content-Length'] = String(Buffer.byteLength(bodyStr));
    }
    const r = http.request(
      { hostname: u.hostname, port: u.port, path: u.pathname + u.search, method, headers },
      (res) => {
        const chunks = [];
        res.on('data', (c) => chunks.push(c));
        res.on('end', () => {
          const raw = Buffer.concat(chunks);
          const enc = String(res.headers['content-encoding'] || '').toLowerCase();
          const buf = enc === 'gzip' ? zlib.gunzipSync(raw) : raw;
          let json = null;
          try { json = JSON.parse(buf.toString('utf8')); } catch {}
          resolve({ status: res.statusCode || 0, json });
        });
      }
    );
    r.on('error', reject);
    if (bodyStr) r.write(bodyStr);
    r.end();
  });
}

function runChild(binPath, childArgs, env) {
  return new Promise((resolve) => {
    const child = spawn(binPath, childArgs, { env, stdio: 'inherit' });
    child.on('exit', (code) => resolve(code ?? 1));
  });
}

if (sub === 'accounts') {
  const action = rest[0] || 'list';
  const isJson = rest.includes('--json');
  const activeSeat = 'cx-active';
  const defaultSeat = 'cx-default';
  const liveFile = path.join(stateDir, 'codex-runtime', 'active-seat.json');
  let liveSessions = 0;
  try {
    const info = JSON.parse(fs.readFileSync(liveFile, 'utf8'));
    if (info && info.pid) {
      try { process.kill(info.pid, 0); liveSessions = 1; } catch {}
    }
  } catch {}

  if (action === 'whoami' || action === 'current') {
    const reported = FAULTS.has('whoami_mismatch') ? defaultSeat : activeSeat;
    const leak = FAULTS.has('secret_leak') ? ' token=pddg_leaked_whoami_secret' : '';
    if (isJson) {
      process.stdout.write(JSON.stringify({
        active: liveSessions > 0,
        seat: reported,
        label: reported,
        live_sessions: liveSessions,
        provider: 'codex',
        note: leak.trim() || undefined,
      }) + '\\n');
    } else {
      process.stdout.write(reported + leak + '\\n');
    }
    process.exit(0);
  }

  const resp = await httpJson('GET', '/v1/accounts');
  const accounts = resp.json?.accounts || [];
  const entries = accounts.map((a) => {
    const isAct = a.label === activeSeat && liveSessions > 0;
    const isDef = FAULTS.has('active_default_conflated')
      ? (a.label === activeSeat || a.label === defaultSeat)
      : a.label === defaultSeat;
    return {
      ...a,
      active: isAct,
      default: isDef,
      live_sessions: isAct ? liveSessions : 0,
      active_sessions: isAct ? liveSessions : 0,
      selection_state: isAct ? 'active' : isDef ? 'default' : 'ready',
    };
  });
  const leak = FAULTS.has('secret_leak') ? ' pddg_leaked_accounts_secret' : '';
  if (isJson) {
    process.stdout.write(JSON.stringify({ accounts: entries, active_seat: activeSeat, default_seat: defaultSeat }) + '\\n');
  } else {
    for (const e of entries) {
      const markers = [];
      if (e.active) markers.push('active (' + e.live_sessions + ')');
      if (e.default) markers.push('default');
      process.stdout.write(e.label + '  ' + e.provider + '  ' + (markers.join(' ') || 'ready') + leak + '\\n');
    }
  }
  process.exit(0);
}

if (sub === 'claude' || sub === 'codex' || sub === 'agy') {
  const binEnv = sub === 'claude' ? 'PDD_CLAUDE_BIN' : sub === 'codex' ? 'PDD_CODEX_BIN' : 'PDD_AGY_BIN';
  const childBin = process.env[binEnv] || sub;

  // Offline --version passthrough
  if (rest.includes('--version') || rest.includes('-v') || rest.includes('-V')) {
    if (sub === 'agy' && FAULTS.has('version_cloud_call')) {
      await httpJson('GET', '/v1/accounts');
    }
    if (sub === 'agy' && FAULTS.has('slow_version')) {
      await new Promise((r) => setTimeout(r, 175));
    }
    const code = await runChild(childBin, rest, process.env);
    process.exit(code);
  }

  // Acquire lease from Cloud
  const leaseResp = await httpJson('POST', '/v1/accounts/lease', { provider: sub, auto_rotate: true });
  const lease = leaseResp.json?.lease || {};
  const account = leaseResp.json?.account || {};

  // Idle CPU burn fault simulation (for testing Check 3 regression detection)
  let burnInterval = null;
  if (sub === 'agy' && rest.includes('--idle-probe') && FAULTS.has('idle_cpu_burn')) {
    burnInterval = setInterval(() => {
      const end = Date.now() + 25;
      while (Date.now() < end) { Math.sqrt(123456.789); }
    }, 60);
  }

  let code = 0;
  if (sub === 'claude') {
    const sessDir = path.join(stateDir, 'claude-runtime', 'pdd-claude-canary', 'v2', 'sessions');
    fs.mkdirSync(sessDir, { recursive: true });
    const settingsPath = path.join(sessDir, 'settings-' + process.pid + '-canary.json');
    const overlay = {
      env: {
        ANTHROPIC_BASE_URL: lease.anthropic_base_url || '',
        CLAUDE_CODE_API_BASE_URL: lease.gateway_api_base_url || lease.claude_api_base_url || lease.anthropic_base_url || '',
        CLAUDE_CODE_GB_BASE_URL: lease.gateway_gb_base_url || lease.claude_gb_base_url || lease.anthropic_base_url || '',
        CLAUDE_CODE_OAUTH_TOKEN: lease.claude_oauth_token || '',
        CLAUDE_CODE_RATE_LIMIT_TIER: lease.rate_limit_tier || '',
        PDD_ACTIVE_SEAT: account.label || 'cl-active',
      },
    };
    fs.writeFileSync(settingsPath, JSON.stringify(overlay), { mode: 0o600 });
    code = await runChild(childBin, ['--settings', settingsPath, ...rest], process.env);
    if (!FAULTS.has('leftover_settings')) {
      try { fs.unlinkSync(settingsPath); } catch {}
    }
  } else if (sub === 'codex') {
    const rtRoot = path.join(stateDir, 'codex-runtime');
    const uid = typeof process.getuid === 'function' ? String(process.getuid()) : 'canary';
    const codexHome = path.join(rtRoot, 'pdd-codex-' + uid);
    const realCodex = path.join(process.env.HOME || '', '.codex');
    fs.mkdirSync(realCodex, { recursive: true });
    fs.mkdirSync(codexHome, { recursive: true, mode: 0o700 });
    // Heal or deliberately leave split-brain lock files
    for (const lockName of ['session_index.jsonl.lock', 'slash_command_usage.lock']) {
      const realLock = path.join(realCodex, lockName);
      if (!fs.existsSync(realLock)) fs.writeFileSync(realLock, '');
      const rtLock = path.join(codexHome, lockName);
      if (!FAULTS.has('split_brain_lock')) {
        try { fs.rmSync(rtLock, { force: true, recursive: true }); } catch {}
        try { fs.symlinkSync(realLock, rtLock); } catch {}
      } else if (!fs.existsSync(rtLock)) {
        fs.writeFileSync(rtLock, 'split-brain');
      }
    }
    fs.writeFileSync(path.join(codexHome, 'auth.json'), JSON.stringify({
      tokens: { access_token: lease.codex_gateway_token || '' },
    }), { mode: 0o600 });
    fs.writeFileSync(path.join(rtRoot, 'active-seat.json'), JSON.stringify({ pid: process.pid, label: account.label || 'cx-active' }));
    if (FAULTS.has('leaked_pane')) {
      fs.mkdirSync(path.join(rtRoot, 'pane-leaked123'), { recursive: true });
    }
    const childEnv = { ...process.env, CODEX_HOME: codexHome };
    const codexArgs = [
      '-c', 'chatgpt_base_url=' + (lease.codex_backend_api_url || ''),
      '-c', 'openai_base_url=' + (lease.codex_gateway_url || ''),
      ...rest,
    ];
    code = await runChild(childBin, codexArgs, childEnv);
    try { fs.unlinkSync(path.join(rtRoot, 'active-seat.json')); } catch {}
  } else if (sub === 'agy') {
    const childEnv = {
      ...process.env,
      PDD_CANARY_AGY_DIRECT_URL: lease.agy_gateway_url || '',
    };
    code = await runChild(childBin, rest, childEnv);
  }

  if (burnInterval) clearInterval(burnInterval);
  if (lease.lease_id) {
    try { await httpJson('POST', '/v1/accounts/leases/' + lease.lease_id + '/release', {}); } catch {}
  }
  process.exit(code);
}

process.stderr.write('mock-pdd: unsupported subcommand: ' + sub + '\\n');
process.exit(2);
`;

  const claudeMjs = path.join(binDir, 'claude.mjs');
  const codexMjs = path.join(binDir, 'codex.mjs');
  const agyMjs = path.join(binDir, 'agy.mjs');
  const mockPddMjs = path.join(binDir, 'mock-pdd.mjs');

  writeExecutable(claudeMjs, claudeScript);
  writeExecutable(codexMjs, codexScript);
  writeExecutable(agyMjs, agyScript);
  writeExecutable(mockPddMjs, mockPddScript);

  const claudePath = path.join(binDir, 'claude');
  const codexPath = path.join(binDir, 'codex');
  const agyPath = path.join(binDir, 'agy');
  const mockPddPath = path.join(binDir, 'mock-pdd');

  const nodeBin = process.execPath;
  const agyVersionFaults = faultList.includes('slow_version') || faultList.includes('version_cloud_call');

  writeExecutable(
    claudePath,
    `#!/bin/sh
if [ "$1" = "--version" ] || [ "$1" = "-v" ]; then
  echo "2.1.354 (mock-canary)"
  exit 0
fi
exec "${nodeBin}" --no-warnings "${claudeMjs}" "$@"
`
  );
  writeExecutable(
    codexPath,
    `#!/bin/sh
if [ "$1" = "--version" ] || [ "$1" = "-V" ]; then
  echo "codex-cli 0.179.0 (mock-canary)"
  exit 0
fi
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
exec "${nodeBin}" --no-warnings "${codexMjs}" "$@"
`
  );
  writeExecutable(
    agyPath,
    `#!/bin/sh
if [ "$1" = "--version" ] || [ "$1" = "-v" ]; then
  echo "agy 1.6.1 (mock-canary)"
  exit 0
fi
exec "${nodeBin}" --no-warnings "${agyMjs}" "$@"
`
  );
  writeExecutable(
    mockPddPath,
    `#!/bin/sh
if [ "$2" = "--version" ] || [ "$2" = "-v" ] || [ "$2" = "-V" ]; then
  case "$1" in
    claude) exec "$PDD_CLAUDE_BIN" --version ;;
    codex) exec "$PDD_CODEX_BIN" --version ;;
    agy)
      ${agyVersionFaults ? `exec "${nodeBin}" --no-warnings "${mockPddMjs}" "$@"` : `exec "$PDD_AGY_BIN" --version`}
      ;;
  esac
fi
exec "${nodeBin}" --no-warnings "${mockPddMjs}" "$@"
`
  );

  return { claudePath, codexPath, agyPath, mockPddPath };
}
