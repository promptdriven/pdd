// Prompt: prompts/cli/runtime-seam.prompt.md

import { timingSafeEqual } from 'node:crypto';
import { existsSync, readFileSync, realpathSync } from 'node:fs';
import { createServer, validateHeaderName } from 'node:http';
import { basename, join, resolve } from 'node:path';
import {
  openOrReuseTargetSession,
  redactHostedOutput,
  redactHostedString,
  resolveCanonicalPromptEntry,
  sanitizePublicUsage,
} from './headless-call.mjs';

const MAX_REQUEST_BODY_BYTES = 1_048_576;
const DEFAULT_REQUEST_TIMEOUT_MS = 30_000;
const FORBIDDEN_GATE_HEADERS = new Set([
  'host', 'connection', 'content-length', 'transfer-encoding', 'upgrade',
  'origin', 'referer', 'cookie', 'sec-fetch-site', 'sec-fetch-mode', 'sec-fetch-dest',
]);
const UI_CSP = [
  "default-src 'none'",
  "script-src 'self'",
  "style-src 'self' 'unsafe-inline'",
  "img-src 'self' data:",
  "connect-src 'self'",
  "font-src 'self' data:",
  "base-uri 'self'",
  "form-action 'self'",
  "frame-ancestors 'none'",
  "object-src 'none'",
].join('; ');

export const UI_BRIDGE_CLIENT_JS = `(() => {
  let inFlight = Promise.resolve();
  function setBusy(flag) {
    document.documentElement.dataset.pddBusy = flag ? 'true' : 'false';
  }
  setBusy(false);

  function applyHtml(html) {
    if (typeof html !== 'string') return;
    if (/^\\s*(?:<!doctype\\b|<html\\b)/i.test(html)) {
      const doc = new DOMParser().parseFromString(html, 'text/html');
      const existingStyles = Array.from(document.head.querySelectorAll('style[data-pdd-ui-style="1"]'));
      for (const node of existingStyles) node.remove();
      for (const styleEl of doc.head.querySelectorAll('style')) {
        const clone = document.createElement('style');
        clone.dataset.pddUiStyle = '1';
        clone.textContent = styleEl.textContent;
        document.head.appendChild(clone);
      }
      if (doc.title) document.title = doc.title;
      const root = document.getElementById('pdd-ui-root');
      if (root) {
        root.innerHTML = doc.body.innerHTML;
      } else {
        document.body.innerHTML = doc.body.innerHTML;
      }
      return;
    }
    const root = document.getElementById('pdd-ui-root');
    if (root) root.innerHTML = html;
    else document.body.innerHTML = html;
  }

  function dispatchEventPayload(event) {
    inFlight = inFlight.then(async () => {
      setBusy(true);
      try {
        const response = await fetch('/__pdd/ui/event', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json', Accept: 'application/json' },
          body: JSON.stringify({ event }),
        });
        const data = await response.json().catch(() => null);
        if (response.ok && data && data.ok) {
          if (typeof data.html === 'string') applyHtml(data.html);
          window.dispatchEvent(new CustomEvent('pdd:rendered', { detail: { state: data.state ?? null, event } }));
          return data;
        }
        const message = data?.error?.message || ('HTTP ' + response.status);
        window.dispatchEvent(new CustomEvent('pdd:error', { detail: { message, event } }));
        return data;
      } finally {
        setBusy(false);
      }
    });
    return inFlight;
  }

  window.__pddDispatchEvent = dispatchEventPayload;

  document.addEventListener('click', ev => {
    const btn = ev.target?.closest?.('button, [role="button"], input[type="button"], input[type="submit"]');
    if (btn) {
      if (btn.matches('button[type="submit"], button:not([type]), input[type="submit"]') && btn.closest('form')) {
        return;
      }
      ev.preventDefault();
      const target = btn.id || btn.getAttribute('name') || btn.getAttribute('data-action') || '';
      const rawVal = btn.getAttribute('value') ?? btn.dataset?.value;
      const value = rawVal !== null && rawVal !== undefined ? rawVal : target;
      void dispatchEventPayload({ kind: 'button', target, value });
      return;
    }
    const link = ev.target?.closest?.('a[href]');
    if (link) {
      const href = link.getAttribute('href') || '';
      if (/^https?:\\/\\//i.test(href) && link.getAttribute('target') === '_blank') return;
      ev.preventDefault();
      const target = link.id || href;
      const value = link.dataset?.value ?? href;
      void dispatchEventPayload({ kind: 'link', target, value });
    }
  });

  document.addEventListener('submit', ev => {
    const form = ev.target;
    if (!(form instanceof HTMLFormElement)) return;
    ev.preventDefault();
    const fields = {};
    const fd = new FormData(form);
    for (const [k, v] of fd.entries()) {
      if (typeof v === 'string') fields[k] = v;
    }
    for (const el of form.querySelectorAll('input[id], select[id], textarea[id]')) {
      if (!el.name && el.id && !(el.id in fields)) {
        if (el.type === 'checkbox') fields[el.id] = Boolean(el.checked);
        else if (el.type !== 'radio' || el.checked) fields[el.id] = el.value;
      }
    }
    const target = form.id || form.getAttribute('name') || 'form';
    void dispatchEventPayload({ kind: 'submit', target, value: fields });
  });

  document.addEventListener('keydown', ev => {
    if (ev.metaKey || ev.ctrlKey || ev.altKey) return;
    if (['Shift', 'Control', 'Alt', 'Meta', 'Tab'].includes(ev.key)) return;
    const active = document.activeElement;
    const isEditable = active && (
      active.tagName === 'INPUT' ||
      active.tagName === 'TEXTAREA' ||
      active.tagName === 'SELECT' ||
      active.isContentEditable
    );
    if (isEditable && ev.key !== 'Escape') return;
    const target = (active && active.id) ? active.id : 'document';
    void dispatchEventPayload({ kind: 'key', target, value: ev.key });
  });
})();
`;

export function classifyPlainUiServe(input = {}) {
  if (
    input.has_host_mode
    || input.has_explicit_surfaces
    || input.has_app_map
    || input.has_http_routes
    || input.has_surfaces
  ) {
    return { mode: 'delegate' };
  }
  if (input.has_ui_render || input.has_ui_controls) {
    return { mode: 'plain_ui' };
  }
  return { mode: 'delegate' };
}

export function analyzePromptForPlainUi(promptText = '', scenarioDoc = null) {
  const text = String(promptText ?? '');
  const hasHttpRoutes = /\bHTTP\s+(?:GET|POST|PUT|PATCH|DELETE|HEAD|OPTIONS)\s+\//i.test(text)
    || /^##\s+Routes\b/m.test(text);
  const hasUiControls = /^##\s+Controls\b/m.test(text)
    || (/^##\s+Appearance\b/m.test(text) && /\.ui\.svg\b/i.test(text))
    || /\bdata-pdd-op\b/i.test(text);
  const steps = Array.isArray(scenarioDoc?.steps) ? scenarioDoc.steps : [];
  const hasScenarioUiStep = steps.some(step => {
    const op = step?.op ?? step?.operation;
    return op === 'render' || op === 'handle_event';
  });
  const hasPromptRenderOp = /^###\s+`render`\s*$/m.test(text)
    || /^\|\s*`render`\s*\|/m.test(text)
    || /^###\s+`handle_event`\s*$/m.test(text)
    || /^\|\s*`handle_event`\s*\|/m.test(text);
  return {
    hasHttpRoutes,
    hasUiControls,
    hasUiRender: hasScenarioUiStep || hasPromptRenderOp,
  };
}

function escapeHtml(text) {
  return String(text ?? '').replace(/[&<>"']/g, ch => ({
    '&': '&amp;',
    '<': '&lt;',
    '>': '&gt;',
    '"': '&quot;',
    "'": '&#39;',
  }[ch]));
}

function safeJsonBytes(value) {
  const text = JSON.stringify(value)
    .replace(/</g, '\\u003c')
    .replace(/>/g, '\\u003e')
    .replace(/&/g, '\\u0026');
  return Buffer.from(text, 'utf8');
}

function safePlainTextBytes(text) {
  return Buffer.from(escapeHtml(text), 'utf8');
}

export function wrapUiHtmlDocument(html, { title = 'PDD UI Preview' } = {}) {
  const body = typeof html === 'string' ? html : '';
  const bridgeTag = '<script src="/__pdd/ui/bridge.js" defer></script>';
  if (/^\s*(?:<!doctype\b|<html\b)/i.test(body)) {
    if (/<\/body>/i.test(body)) {
      return body.replace(/<\/body>/i, `${bridgeTag}</body>`);
    }
    if (/<\/html>/i.test(body)) {
      return body.replace(/<\/html>/i, `${bridgeTag}</html>`);
    }
    return `${body}\n${bridgeTag}`;
  }
  return [
    '<!doctype html>',
    '<html lang="en">',
    '<head>',
    '  <meta charset="utf-8">',
    '  <meta name="viewport" content="width=device-width, initial-scale=1">',
    `  <title>${escapeHtml(title)}</title>`,
    '</head>',
    '<body>',
    `  <div id="pdd-ui-root">${body}</div>`,
    `  ${bridgeTag}`,
    '</body>',
    '</html>',
  ].join('\n');
}

function parseAllowedOrigin(raw) {
  if (typeof raw !== 'string') return null;
  const trimmed = raw.trim();
  if (!trimmed || trimmed.includes('*') || /\s/.test(trimmed)) return null;
  let parsed;
  try { parsed = new URL(trimmed); } catch { return null; }
  if (!['http:', 'https:'].includes(parsed.protocol)) return null;
  if (parsed.username || parsed.password || parsed.search || parsed.hash || parsed.pathname !== '/') return null;
  if (!parsed.hostname || parsed.origin === 'null') return null;
  return parsed.origin;
}

function parseHostHeader(raw) {
  if (typeof raw !== 'string') return null;
  const trimmed = raw.trim();
  if (!trimmed || /[\s/@\\?#\r\n\0]/.test(trimmed)) return null;
  try {
    const parsed = new URL(`http://${trimmed}`);
    if (parsed.username || parsed.password || parsed.pathname !== '/' || parsed.search || parsed.hash || !parsed.hostname) return null;
  } catch {
    return null;
  }
  return trimmed.toLowerCase();
}

function safeEqual(a, b) {
  if (typeof a !== 'string' || typeof b !== 'string') return false;
  const left = Buffer.from(a, 'utf8');
  const right = Buffer.from(b, 'utf8');
  return left.length === right.length && timingSafeEqual(left, right);
}

export function parsePlainUiServeOptions(options = {}) {
  const rawPort = options['--serve'];
  const port = rawPort === true || rawPort === undefined ? 8080 : Number(rawPort);
  if (!Number.isInteger(port) || port < 0 || port > 65535) {
    throw Object.assign(new Error('--serve needs a port from 0 to 65535.'), { exitCode: 2 });
  }
  const trustProxy = options['--trust-proxy'] === true;
  const allowOrigins = new Set();
  if (options['--allow-origins'] !== undefined) {
    const raw = options['--allow-origins'];
    const items = typeof raw === 'string' ? raw.split(',') : Array.isArray(raw) ? raw : null;
    if (!items || !items.length) {
      throw Object.assign(new Error('--allow-origins requires a comma-separated list of http:// or https:// origins.'), { exitCode: 2 });
    }
    for (const item of items) {
      const origin = parseAllowedOrigin(item);
      if (!origin) {
        throw Object.assign(new Error('Invalid origin in --allow-origins. Use exact http:// or https:// origins without paths or wildcards.'), { exitCode: 2 });
      }
      allowOrigins.add(origin);
    }
  }
  let serveToken = null;
  if (options['--serve-token'] !== undefined) {
    const raw = options['--serve-token'];
    if (typeof raw !== 'string' || !raw || raw.trim() !== raw || /[\r\n\0]/.test(raw)) {
      throw Object.assign(new Error('--serve-token must be a non-empty token with no leading/trailing spaces or line breaks.'), { exitCode: 2 });
    }
    serveToken = raw;
  }
  let serveHeader = null;
  let serveHeaderDisplay = null;
  if (options['--serve-header'] !== undefined) {
    if (!serveToken) {
      throw Object.assign(new Error('--serve-header requires --serve-token.'), { exitCode: 2 });
    }
    const trimmed = String(options['--serve-header']).trim();
    if (!trimmed) {
      throw Object.assign(new Error('--serve-header requires an HTTP header name.'), { exitCode: 2 });
    }
    try { validateHeaderName(trimmed); } catch {
      throw Object.assign(new Error('Invalid HTTP header name for --serve-header.'), { exitCode: 2 });
    }
    const lower = trimmed.toLowerCase();
    if (FORBIDDEN_GATE_HEADERS.has(lower)) {
      throw Object.assign(new Error('--serve-header cannot use a reserved header.'), { exitCode: 2 });
    }
    serveHeader = lower;
    serveHeaderDisplay = trimmed;
  }
  return { port, trustProxy, allowOrigins, serveToken, serveHeader, serveHeaderDisplay };
}

function matchesServeToken(req, config) {
  if (!config.serveToken) return true;
  if (config.serveHeader) {
    const val = req.headers[config.serveHeader];
    return typeof val === 'string' && safeEqual(val.trim(), config.serveToken);
  }
  const auth = req.headers.authorization;
  if (typeof auth === 'string') {
    const trimmed = auth.trim();
    if (trimmed.length > 7 && trimmed.slice(0, 6).toLowerCase() === 'bearer') {
      const sepChar = trimmed.charCodeAt(6);
      if (sepChar === 32 || sepChar === 9) {
        const token = trimmed.slice(7).trim();
        if (token && safeEqual(token, config.serveToken)) return true;
      }
    }
  }
  const hdr = req.headers['x-pdd-serve-token'];
  return typeof hdr === 'string' && safeEqual(hdr.trim(), config.serveToken);
}

async function readRequestBodyText(req) {
  const chunks = [];
  let bytes = 0;
  for await (const chunk of req) {
    bytes += chunk.length;
    if (bytes > MAX_REQUEST_BODY_BYTES) {
      throw Object.assign(new Error('The request body exceeds 1 MiB.'), { httpStatus: 413 });
    }
    chunks.push(chunk);
  }
  return Buffer.concat(chunks).toString('utf8');
}

export function detectPlainUiTarget({ cwd, root, words = [], options = {}, mod, ports }) {
  const hasHostMode = options?.['--host-mode'] !== undefined;
  const hasExplicitSurfaces = options?.['--surfaces'] !== undefined;
  if (hasHostMode || hasExplicitSurfaces) return null;
  if (!Array.isArray(words) || words.length > 1) return null;
  let realRoot = resolve(root ?? cwd);
  try { realRoot = realpathSync(realRoot); } catch { /* keep resolved */ }

  const hasAppMap = ['app-map.json', 'app/app-map.json'].some(rel => existsSync(join(realRoot, rel)));
  const hasSurfaces = ['surfaces.json', 'pdd-surfaces.json', 'contracts/surfaces.json'].some(rel =>
    existsSync(join(realRoot, rel)),
  );

  if (words.length === 1 && String(words[0]).trim().endsWith('.prompt.md')) {
    const entry = resolveCanonicalPromptEntry(cwd, realRoot, words[0]);
    if (!entry) return null;
    const text = readFileSync(join(realRoot, entry), 'utf8');
    const analysis = analyzePromptForPlainUi(text, null);
    const decision = classifyPlainUiServe({
      has_app_map: hasAppMap,
      has_http_routes: analysis.hasHttpRoutes,
      has_surfaces: hasSurfaces,
      has_ui_render: analysis.hasUiRender,
      has_ui_controls: analysis.hasUiControls,
      has_host_mode: hasHostMode,
      has_explicit_surfaces: hasExplicitSurfaces,
    });
    if (decision.mode !== 'plain_ui') return null;
    return {
      kind: 'program',
      target: entry,
      promptPath: entry,
      title: basename(entry, '.prompt.md'),
    };
  }

  if (typeof mod?.findTests !== 'function' || typeof ports?.selectTests !== 'function') return null;
  let found;
  try {
    found = mod.findTests({ root: realRoot });
  } catch {
    return null;
  }
  const selected = words.length === 1
    ? ports.selectTests(found, words).selected
    : (found.tests.length === 1 ? found.tests : []);
  if (selected.length !== 1) return null;
  const test = selected[0];
  const scenarioDoc = test.doc ?? null;
  const entryPaths = new Set();
  if (typeof scenarioDoc?.entry_path === 'string') entryPaths.add(scenarioDoc.entry_path);
  for (const step of Array.isArray(scenarioDoc?.steps) ? scenarioDoc.steps : []) {
    if (typeof step?.entry_path === 'string') entryPaths.add(step.entry_path);
  }
  let combinedText = '';
  let primaryPrompt = null;
  for (const rel of entryPaths) {
    if (!primaryPrompt) primaryPrompt = rel;
    try {
      combinedText += '\n' + readFileSync(join(realRoot, rel), 'utf8');
    } catch { /* ignore */ }
  }
  const analysis = analyzePromptForPlainUi(combinedText, scenarioDoc);
  const decision = classifyPlainUiServe({
    has_app_map: hasAppMap,
    has_http_routes: analysis.hasHttpRoutes,
    has_surfaces: hasSurfaces,
    has_ui_render: analysis.hasUiRender,
    has_ui_controls: analysis.hasUiControls,
    has_host_mode: hasHostMode,
    has_explicit_surfaces: hasExplicitSurfaces,
  });
  if (decision.mode !== 'plain_ui') return null;
  return {
    kind: 'story',
    target: words[0] ?? test.story,
    promptPath: primaryPrompt ?? test.path,
    title: test.title || test.story || 'PDD UI Preview',
  };
}

export async function createPlainUiHttpServer({
  promptPath,
  title = 'PDD UI Preview',
  operations = ['render', 'handle_event'],
  callOp,
  serveConfig,
  secrets = [],
  stdout = process.stdout,
  stderr = process.stderr,
  signal,
  onReady,
}) {
  let currentState = {};
  let lastHtml = null;
  let tail = Promise.resolve();
  let stopped = false;

  const hasHandleEvent = operations.includes('handle_event');
  const enqueue = fn => {
    const next = tail.then(fn);
    tail = next.catch(() => {});
    return next;
  };

  async function renderCurrent(forceFresh = false) {
    const answer = await callOp('render', { state: currentState }, { fresh: forceFresh });
    if (answer?.error) {
      const msg = typeof answer.error === 'string'
        ? answer.error
        : answer.error?.message || answer.error?.code || 'render failed';
      throw Object.assign(new Error(msg), { httpStatus: 502 });
    }
    const result = answer?.result;
    if (result && typeof result === 'object') {
      if (Object.hasOwn(result, 'state') && result.state !== undefined) {
        currentState = result.state;
      }
      if (typeof result.html === 'string') {
        lastHtml = result.html;
      } else {
        lastHtml = JSON.stringify(result, null, 2);
      }
    } else if (typeof result === 'string') {
      lastHtml = result;
    } else {
      throw Object.assign(new Error('The prompt render operation did not return HTML.'), { httpStatus: 502 });
    }
    const cleanUsage = sanitizePublicUsage(answer?.usage) ?? null;
    return { html: lastHtml, state: currentState, usage: cleanUsage };
  }

  async function dispatchUiEvent(event) {
    const opName = hasHandleEvent ? 'handle_event' : 'render';
    const input = hasHandleEvent ? { state: currentState, event } : { state: currentState };
    const answer = await callOp(opName, input, {});
    if (answer?.error) {
      const msg = typeof answer.error === 'string'
        ? answer.error
        : answer.error?.message || answer.error?.code || `${opName} failed`;
      throw Object.assign(new Error(msg), { httpStatus: 502 });
    }
    const result = answer?.result;
    if (result && typeof result === 'object') {
      if (Object.hasOwn(result, 'state') && result.state !== undefined) {
        currentState = result.state;
      }
      if (typeof result.html === 'string') {
        lastHtml = result.html;
      } else if (opName === 'handle_event') {
        await renderCurrent(false);
      }
    } else if (typeof result === 'string') {
      lastHtml = result;
    }
    const cleanUsage = sanitizePublicUsage(answer?.usage) ?? null;
    return { html: lastHtml, state: currentState, usage: cleanUsage };
  }

  const server = createServer(async (req, res) => {
    let corsOrigin = null;
    const baseHeaders = extra => ({
      'cache-control': 'no-store',
      'referrer-policy': 'no-referrer',
      'x-content-type-options': 'nosniff',
      ...(corsOrigin ? { 'access-control-allow-origin': corsOrigin, vary: 'Origin' } : {}),
      ...extra,
    });
    const sendText = (status, message) => {
      if (res.destroyed || res.headersSent) return;
      const safe = redactHostedString(String(message), secrets);
      const body = safePlainTextBytes(`pdd: ${safe}\n`);
      res.writeHead(status, baseHeaders({
        'content-type': 'text/plain; charset=utf-8',
        'content-length': body.length,
      }));
      res.end(body);
    };
    const sendJson = (status, payload) => {
      if (res.destroyed || res.headersSent) return;
      const safe = redactHostedOutput(payload, secrets);
      const body = safeJsonBytes(safe);
      res.writeHead(status, baseHeaders({
        'content-type': 'application/json; charset=utf-8',
        'content-length': body.length,
      }));
      res.end(body);
    };

    try {
      if (stopped) {
        sendText(503, 'The local Try server is stopped.');
        return;
      }
      const boundPort = server.address()?.port;
      const acceptedHosts = new Set([`127.0.0.1:${boundPort}`, `localhost:${boundPort}`]);
      if (boundPort === 80) {
        acceptedHosts.add('127.0.0.1');
        acceptedHosts.add('localhost');
      }
      const sameOrigins = new Set([...acceptedHosts].map(h => `http://${h}`));
      if (serveConfig.trustProxy) {
        const host = parseHostHeader(req.headers.host);
        if (!host) { sendText(403, 'Invalid or missing Host header.'); return; }
        sameOrigins.add(`http://${host}`);
        sameOrigins.add(`https://${host}`);
      } else if (!acceptedHosts.has(req.headers.host)) {
        sendText(403, 'This local Try accepts requests only from its own origin.');
        return;
      }

      if (!req.url || !req.url.startsWith('/') || req.url.startsWith('//') || req.url.includes('\\')) {
        sendText(400, 'Use a local absolute request path.');
        return;
      }
      const url = new URL(req.url, `http://127.0.0.1:${boundPort}`);
      const reqOrigin = typeof req.headers.origin === 'string' ? req.headers.origin : '';
      const isAllowedCrossOrigin = reqOrigin !== '' && serveConfig.allowOrigins.has(reqOrigin);
      if (reqOrigin && !sameOrigins.has(reqOrigin) && !isAllowedCrossOrigin) {
        sendText(403, 'This local Try accepts requests only from its own origin.');
        return;
      }
      if (isAllowedCrossOrigin) corsOrigin = reqOrigin;

      if (req.method === 'OPTIONS' && reqOrigin && isAllowedCrossOrigin) {
        req.resume();
        res.writeHead(204, {
          'access-control-allow-origin': corsOrigin,
          'access-control-allow-methods': 'GET, HEAD, POST, OPTIONS',
          'access-control-allow-headers': serveConfig.serveHeaderDisplay
            ? `Authorization, Content-Type, X-PDD-Serve-Token, ${serveConfig.serveHeaderDisplay}`
            : 'Authorization, Content-Type, X-PDD-Serve-Token',
          'access-control-max-age': '600',
          vary: 'Origin, Access-Control-Request-Method, Access-Control-Request-Headers',
          'cache-control': 'no-store',
        });
        res.end();
        return;
      }

      if (!matchesServeToken(req, serveConfig)) {
        sendText(
          401,
          serveConfig.serveHeaderDisplay
            ? `Missing or invalid ${serveConfig.serveHeaderDisplay} token.`
            : 'Missing or invalid serve token. Send Authorization: Bearer <token> or X-PDD-Serve-Token.',
        );
        return;
      }

      if ((req.method === 'GET' || req.method === 'HEAD') && url.pathname === '/__pdd/ui/bridge.js') {
        const body = UI_BRIDGE_CLIENT_JS;
        res.writeHead(200, baseHeaders({
          'content-type': 'text/javascript; charset=utf-8',
          'content-length': Buffer.byteLength(body),
        }));
        res.end(req.method === 'HEAD' ? '' : body);
        return;
      }

      if ((req.method === 'GET' || req.method === 'HEAD') && url.pathname === '/__pdd/ui/state') {
        const payload = {
          ok: true,
          prompt: promptPath,
          operations,
          state: currentState,
          rendered: lastHtml !== null,
        };
        if (req.method === 'HEAD') {
          const body = safeJsonBytes(redactHostedOutput(payload, secrets));
          res.writeHead(200, baseHeaders({
            'content-type': 'application/json; charset=utf-8',
            'content-length': body.length,
          }));
          res.end();
          return;
        }
        sendJson(200, payload);
        return;
      }

      if (req.method === 'POST' && url.pathname === '/__pdd/ui/reset') {
        await readRequestBodyText(req);
        const shouldRender = url.searchParams.get('render') === '1';
        const outcome = await enqueue(async () => {
          currentState = {};
          lastHtml = null;
          if (shouldRender) {
            const rendered = await renderCurrent(false);
            return { ok: true, state: rendered.state, rendered: true, html: rendered.html };
          }
          return { ok: true, state: currentState, rendered: false };
        });
        sendJson(200, outcome);
        return;
      }

      if (req.method === 'POST' && url.pathname === '/__pdd/ui/event') {
        const ct = req.headers['content-type']?.split(';')[0]?.trim().toLowerCase();
        if (ct !== 'application/json') {
          sendJson(415, { ok: false, error: { code: 'unsupported_media_type', message: 'UI events require application/json.' } });
          return;
        }
        const raw = await readRequestBodyText(req);
        let body;
        try {
          body = JSON.parse(raw);
        } catch {
          sendJson(400, { ok: false, error: { code: 'invalid_json', message: 'The event request body is not valid JSON.' } });
          return;
        }
        if (!body || typeof body !== 'object' || !body.event || typeof body.event !== 'object') {
          sendJson(400, { ok: false, error: { code: 'invalid_event', message: 'Expected a JSON object with an "event" object.' } });
          return;
        }
        const outcome = await enqueue(() => dispatchUiEvent(body.event));
        sendJson(200, { ok: true, html: outcome.html, state: outcome.state, usage: outcome.usage });
        return;
      }

      if ((req.method === 'GET' || req.method === 'HEAD') && url.pathname === '/') {
        const fetchSite = String(req.headers['sec-fetch-site'] ?? '').trim().toLowerCase();
        const allowQueryMutations = fetchSite !== 'cross-site';
        const doReset = allowQueryMutations && url.searchParams.get('reset') === '1';
        const doRefresh = allowQueryMutations && url.searchParams.get('refresh') === '1';
        const html = await enqueue(async () => {
          if (doReset) {
            currentState = {};
            lastHtml = null;
          }
          if (lastHtml === null || doRefresh) {
            await renderCurrent(doRefresh);
          }
          return lastHtml;
        });
        const doc = wrapUiHtmlDocument(html, { title });
        const docBytes = Buffer.from(doc, 'utf8');
        res.writeHead(200, baseHeaders({
          'content-type': 'text/html; charset=utf-8',
          'content-length': docBytes.length,
          'content-security-policy': UI_CSP,
        }));
        res.end(req.method === 'HEAD' ? '' : docBytes);
        return;
      }

      sendText(404, 'Not found.');
    } catch (error) {
      const status = [400, 401, 403, 404, 413, 415, 502, 503].includes(error?.httpStatus)
        ? error.httpStatus
        : 502;
      const publicMessage = status === 413
        ? 'The request body exceeds 1 MiB.'
        : status === 400
          ? 'Invalid request.'
          : 'The local UI server failed to handle the request.';
      const logMsg = redactHostedString(String(error?.message || publicMessage), secrets);
      if (req.url?.startsWith('/__pdd/ui/')) {
        sendJson(status, { ok: false, error: { code: 'ui_serve_error', message: publicMessage } });
      } else {
        sendText(status, publicMessage);
      }
      stderr.write(`${req.method} ${req.url?.split('?')[0] ?? '/'}: ${status} ${logMsg}\n`);
    }
  });

  server.requestTimeout = DEFAULT_REQUEST_TIMEOUT_MS;
  server.headersTimeout = 15_000;

  let resolveClosed;
  let rejectClosed;
  let closedSettled = false;
  const closed = new Promise((resolve, reject) => {
    resolveClosed = () => {
      if (!closedSettled) {
        closedSettled = true;
        resolve();
      }
    };
    rejectClosed = err => {
      if (!closedSettled) {
        closedSettled = true;
        reject(err);
      }
    };
  });
  // Avoid unhandledRejection before a caller awaits `handle.closed`; awaiting `closed` still rejects.
  closed.catch(() => {});

  let binding = false;
  let bindDone = Promise.resolve();
  let abortRequested = false;
  let rejectBind = null;

  let stopping;
  const close = () => {
    stopping ??= (async () => {
      stopped = true;
      if (binding) {
        abortRequested = true;
        await bindDone.catch(() => {});
      }
      if (!server.listening) {
        resolveClosed();
        return;
      }
      await new Promise(done => {
        server.close(() => done());
        server.closeIdleConnections?.();
        server.closeAllConnections?.();
      });
      resolveClosed();
    })();
    return stopping;
  };

  const onServerError = err => {
    if (binding && rejectBind) {
      const reject = rejectBind;
      rejectBind = null;
      reject(err);
      return;
    }
    rejectClosed(err);
    void close();
  };
  server.on('error', onServerError);
  server.once('close', resolveClosed);

  let abortListener = null;
  const cleanupListeners = () => {
    server.off('error', onServerError);
    if (signal && abortListener) {
      signal.removeEventListener('abort', abortListener);
      abortListener = null;
    }
  };
  closed.then(cleanupListeners, cleanupListeners);

  if (signal?.aborted) {
    stopped = true;
    resolveClosed();
    return { server, port: 0, url: null, aborted: true, close, closed };
  }

  if (signal) {
    abortListener = () => {
      abortRequested = true;
      stopped = true;
      if (binding) return;
      void close();
    };
    signal.addEventListener('abort', abortListener, { once: true });
  }

  binding = true;
  bindDone = new Promise((done, reject) => {
    rejectBind = reject;
    server.once('listening', () => {
      rejectBind = null;
      done();
    });
    server.listen(serveConfig.port, '127.0.0.1');
  });

  try {
    await bindDone;
  } catch (err) {
    binding = false;
    await close();
    throw err;
  } finally {
    binding = false;
    rejectBind = null;
  }

  if (signal?.aborted || abortRequested) {
    await close();
    return { server, port: 0, url: null, aborted: true, close, closed };
  }

  let boundPort;
  let localUrl;
  try {
    boundPort = server.address().port;
    localUrl = `http://127.0.0.1:${boundPort}`;
    const opsLabel = operations.join(', ');
    stdout.write(`Try is serving at ${localUrl} (local)\n`);
    stdout.write(`  UI screen: ${promptPath} (${opsLabel})\n`);
    stdout.write('Ctrl-C closes this server. The Try session keeps its saved data.\n');
    if (serveConfig.trustProxy) stdout.write('Proxy: trusting forwarded Host headers (still bound to 127.0.0.1).\n');
    if (serveConfig.allowOrigins.size) stdout.write(`Allowed origins: ${[...serveConfig.allowOrigins].join(', ')}\n`);
    if (serveConfig.serveToken) {
      stdout.write(`Auth gate: enabled (${serveConfig.serveHeaderDisplay ? `header ${serveConfig.serveHeaderDisplay}` : 'Authorization: Bearer <token> or X-PDD-Serve-Token'}).\n`);
    }
    if (typeof onReady === 'function') {
      await onReady({ server, port: boundPort, url: localUrl, aborted: false, close, closed });
    }
  } catch (err) {
    await close();
    throw err;
  }
  return { server, port: boundPort, url: localUrl, aborted: false, close, closed };
}

export async function maybeServePlainUiTry({ mod, located, payload = {}, ports, env = process.env }) {
  const options = payload.options ?? {};
  if (
    options['--serve'] === undefined
    || options['--host-mode'] !== undefined
    || options['--surfaces'] !== undefined
    || options['--stop']
    || options['--cli']
    || options['--shell']
    || options['--save-last']
    || options['--page']
    || options['--product']
  ) {
    return null;
  }

  const cwd = payload.cwd ?? process.cwd();
  const rootGuess = payload.root ?? cwd;
  let realRoot = resolve(rootGuess);
  try { realRoot = realpathSync(realRoot); } catch { /* keep resolved */ }

  const candidate = detectPlainUiTarget({
    cwd,
    root: realRoot,
    words: payload.words ?? [],
    options,
    mod,
    ports,
  });
  if (!candidate) return null;

  let serveConfig;
  try {
    serveConfig = parsePlainUiServeOptions(options);
  } catch (error) {
    (ports.stderr ?? process.stderr).write(`${error.message}\n`);
    return error.exitCode || 2;
  }

  const secrets = [];
  if (serveConfig.serveToken) secrets.push(serveConfig.serveToken);
  const newSession = options['--new'] === true;
  const freshDefault = options['--fresh'] === true;
  const maxCalls = options['--max-calls'] !== undefined ? Number(options['--max-calls']) : undefined;

  let session;
  try {
    session = await openOrReuseTargetSession({
      mod,
      located,
      cwd,
      realRoot,
      target: candidate.target,
      newSession,
      maxCalls,
      ports,
      env,
      secrets,
    });
  } catch (error) {
    const msg = redactHostedString(String(error?.message || error), secrets, {
      origin: env.PDD_RUNTIME_URL?.trim() || null,
    });
    (ports.stderr ?? process.stderr).write(`${msg}\n`);
    return [1, 2, 3, 4, 5].includes(error?.exitCode) ? error.exitCode : 5;
  }

  let promptPath = candidate.promptPath;
  let operations = ['render', 'handle_event'];
  if (session.kind === 'story') {
    const model = session.owner.model ?? {};
    const entries = Array.isArray(model.entries) ? model.entries : [];
    const hasHttpRoutes = entries.some(e => Boolean(e?.http));
    const hasAppMap = model.app_map === true;
    const renderEntry = entries.find(e => e.operation === 'render');
    const eventEntry = entries.find(e => e.operation === 'handle_event');
    const liveDecision = classifyPlainUiServe({
      has_app_map: hasAppMap,
      has_http_routes: hasHttpRoutes,
      has_surfaces: false,
      has_ui_render: Boolean(renderEntry),
      has_ui_controls: Boolean(eventEntry),
    });
    if (liveDecision.mode !== 'plain_ui') {
      // Delegate to runtime-client without duplicating --new since we already opened/reused the session.
      const { '--new': _dropNew, ...delegatedOptions } = options;
      return mod.runTry(
        {
          cwd,
          words: payload.words ?? [],
          options: delegatedOptions,
          client: {
            version: ports.clientVersion,
            pddVersion: ports.clientVersion,
            runtimeClientVersion: located?.version ?? null,
          },
        },
        ports,
      );
    }
    promptPath = renderEntry?.entry_path ?? eventEntry?.entry_path ?? promptPath;
    operations = [renderEntry ? 'render' : null, eventEntry ? 'handle_event' : null].filter(Boolean);
  }

  if (serveConfig.autoRollover && typeof mod.rolloverTrySession !== 'function') {
    (ports.stderr ?? process.stderr).write('Note: --auto-rollover requires an updated @promptdriven/runtime-client with same-session rollover support.\n');
  }
  const callOp = async (opName, input, { fresh = false } = {}) => {
    const effectiveFresh = fresh || freshDefault;
    if (session.kind === 'program') {
      return mod.runDoorCall(
        {
          root: session.root,
          origin: session.record.origin,
          sessionId: session.record.id,
          login: session.record.login,
          prompt: promptPath,
          operation: opName,
          allowServerProgramError: true,
          ...(session.record.prompt_hashes ? { promptHashes: session.record.prompt_hashes } : {}),
          ...(session.record.effective_prompt_hashes
            ? { effectivePromptHashes: session.record.effective_prompt_hashes }
            : {}),
          ...(effectiveFresh ? { fresh: true } : {}),
        },
        input,
        session.silentPorts,
        secrets,
      );
    }
    const { owner } = session;
    return mod.runDoorCall(
      {
        root: owner.root,
        originalPath: owner.test.path,
        origin: owner.record.origin,
        sessionId: owner.record.id,
        login: owner.record.login,
        prompt: promptPath,
        operation: opName,
        callCap: owner.model?.calls?.cap ?? null,
        allowServerProgramError: true,
        ...(effectiveFresh ? { fresh: true } : {}),
      },
      input,
      session.silentPorts,
      secrets,
    );
  };

  const controller = new AbortController();
  const onSignal = () => controller.abort();
  process.once('SIGINT', onSignal);
  process.once('SIGTERM', onSignal);
  let handle = null;
  try {
    handle = await createPlainUiHttpServer({
      promptPath,
      title: candidate.title,
      operations,
      callOp,
      serveConfig,
      secrets,
      stdout: ports.stdout ?? process.stdout,
      stderr: ports.stderr ?? process.stderr,
      signal: controller.signal,
    });
    if (handle.aborted || controller.signal.aborted) {
      return 0;
    }
    if (typeof ports.serve === 'function') {
      await ports.serve(handle.server, handle);
      return 0;
    }
    await handle.closed;
    return 0;
  } catch (error) {
    const msg = error?.code === 'EADDRINUSE'
      ? `port ${serveConfig.port} is in use by another program.`
      : redactHostedString(String(error?.message || error), secrets, {
        origin: session?.record?.origin ?? env.PDD_RUNTIME_URL?.trim() ?? null,
      });
    (ports.stderr ?? process.stderr).write(`pdd: ${msg}\n`);
    return 5;
  } finally {
    if (handle) {
      await handle.close();
    }
    process.off('SIGINT', onSignal);
    process.off('SIGTERM', onSignal);
  }
}
