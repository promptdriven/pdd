// Prompt: prompts/cli/code-transports.prompt.md

import { spawn as nodeSpawn, spawnSync } from 'node:child_process';
import http from 'node:http';
import https from 'node:https';
import net from 'node:net';
import { createInterface } from 'node:readline';
import { parseScenarioJson, stringifyScenarioJson } from '../runtime-seam.mjs';

const DEFAULT_TIMEOUT_MS = 600_000;
const DEFAULT_HTTP_TIMEOUT_MS = 30_000;
const DEFAULT_READY_TIMEOUT_MS = 15_000;
const DEFAULT_MCP_TIMEOUT_MS = 30_000;
const MAX_OUTPUT_BYTES = 10_485_760;
const HTTP_METHODS = new Set(['GET', 'HEAD', 'POST', 'PUT', 'PATCH', 'DELETE', 'OPTIONS']);
const HTTP_ROUTE_RE = /^HTTP\s+(GET|HEAD|POST|PUT|PATCH|DELETE|OPTIONS)\s+(\/\S*)$/;
const HARNESS_ERROR_CODES = new Set([
  'unbound-port',
  'unknown-sim-port',
  'fixture-lookup-miss',
  'missing-fixture-case',
  'spawn-error',
]);

const isPlainObject = value => value !== null && typeof value === 'object' && !Array.isArray(value);

function hasControlChars(text) {
  for (let i = 0; i < text.length; i++) {
    const code = text.charCodeAt(i);
    if (code < 0x20 || code === 0x7f) return true;
  }
  return false;
}

export function isTransportOrHarnessError(result) {
  if (!isPlainObject(result)) return false;
  if (typeof result.not_run === 'string' && result.not_run.length > 0) return true;
  if (typeof result.transport_error === 'string' && result.transport_error.length > 0) return true;
  const code = typeof result.error?.code === 'string' ? result.error.code
    : typeof result.code === 'string' ? result.code : null;
  if (!code) return false;
  const lower = code.toLowerCase();
  if (lower.startsWith('door-') || lower.startsWith('transport-')) return true;
  return HARNESS_ERROR_CODES.has(lower);
}

export function runCliStep({ words, input, cwd, env = undefined, timeoutMs = DEFAULT_TIMEOUT_MS }, { spawn = spawnSync } = {}) {
  let result;
  try {
    result = spawn(words[0], [...words.slice(1), ...input.argv], {
      cwd,
      ...(env ? { env } : {}),
      input: input.stdin ?? '',
      encoding: 'utf8',
      timeout: timeoutMs,
      maxBuffer: MAX_OUTPUT_BYTES,
      shell: false,
    });
  } catch (error) {
    return { not_run: `Command did not complete: ${error.message}` };
  }
  if (result.error || result.status === null) {
    return { not_run: `Command did not complete: ${result.error?.message ?? result.signal ?? 'unknown reason'}` };
  }
  return { exit_code: result.status, stdout: result.stdout, stderr: result.stderr };
}

export function parseHttpRouteTitle(title) {
  if (typeof title !== 'string') return null;
  const match = HTTP_ROUTE_RE.exec(title.trim());
  if (!match) return null;
  return { method: match[1], path: match[2] };
}

export function buildHttpRequest(input, { entry = null, baseUrl, defaultHeaders = {} } = {}) {
  if (!isPlainObject(input)) {
    return { ok: false, reason: 'HTTP step input must be an object.' };
  }
  const route = parseHttpRouteTitle(entry?.input_schema?.title);
  const rawMethod = input.method !== undefined ? input.method : route?.method ?? (typeof input.path === 'string' ? 'GET' : null);
  if (typeof rawMethod !== 'string' || !HTTP_METHODS.has(rawMethod.toUpperCase())) {
    return { ok: false, reason: `Unsupported HTTP method "${String(rawMethod)}".` };
  }
  const method = rawMethod.toUpperCase();

  let path = typeof input.path === 'string' ? input.path : route?.path ?? null;
  if (typeof path !== 'string' || !path.startsWith('/') || /\s/.test(path) || hasControlChars(path)) {
    return { ok: false, reason: 'HTTP input requires a request path starting with "/".' };
  }

  const paramSource = isPlainObject(input.params) ? input.params : input;
  let missingParam = null;
  path = path.replace(/:([A-Za-z][A-Za-z0-9_]*)/g, (_, name) => {
    if (!Object.hasOwn(paramSource, name) || paramSource[name] === undefined || paramSource[name] === null) {
      missingParam = name;
      return '';
    }
    return encodeURIComponent(String(paramSource[name]));
  });
  if (missingParam) {
    return { ok: false, reason: `HTTP input is missing route parameter "${missingParam}".` };
  }

  let url;
  try {
    url = new URL(`${baseUrl}${path}`);
  } catch {
    return { ok: false, reason: `Invalid HTTP request URL for path "${path}".` };
  }

  if (input.query !== undefined) {
    if (!isPlainObject(input.query)) return { ok: false, reason: 'HTTP input.query must be a plain object.' };
    for (const [key, val] of Object.entries(input.query)) {
      if (val === undefined || val === null) continue;
      if (Array.isArray(val)) {
        for (const item of val) url.searchParams.append(key, String(item));
      } else {
        url.searchParams.append(key, String(val));
      }
    }
  }

  const headers = {};
  for (const [key, val] of Object.entries(defaultHeaders ?? {})) {
    headers[key.toLowerCase()] = String(val);
  }
  if (input.headers !== undefined) {
    if (!isPlainObject(input.headers)) return { ok: false, reason: 'HTTP input.headers must be a plain object.' };
    for (const [key, val] of Object.entries(input.headers)) {
      if (!key || hasControlChars(key)) return { ok: false, reason: `Invalid HTTP header name "${key}".` };
      if (typeof val !== 'string' || hasControlChars(val)) {
        return { ok: false, reason: `Invalid HTTP header value for "${key}".` };
      }
      headers[key.toLowerCase()] = val;
    }
  }

  let body = null;
  if (Object.hasOwn(input, 'body') && input.body !== undefined) {
    if (typeof input.body === 'string') {
      body = input.body;
      if (!Object.hasOwn(headers, 'content-type')) headers['content-type'] = 'text/plain; charset=utf-8';
    } else {
      body = stringifyScenarioJson(input.body);
      if (!Object.hasOwn(headers, 'content-type')) headers['content-type'] = 'application/json; charset=utf-8';
    }
  }

  return { ok: true, method, url: url.toString(), headers, body };
}

function allocateLoopbackPort() {
  return new Promise((resolve, reject) => {
    const server = net.createServer();
    server.unref();
    server.on('error', reject);
    server.listen(0, '127.0.0.1', () => {
      const addr = server.address();
      const port = typeof addr === 'object' && addr ? addr.port : null;
      server.close(err => {
        if (err) reject(err);
        else if (!Number.isInteger(port) || port < 1 || port > 65535) reject(new Error('Failed to reserve loopback port.'));
        else resolve(port);
      });
    });
  });
}

function sendHttpRequest({ method, url, headers, body, timeoutMs = DEFAULT_HTTP_TIMEOUT_MS }) {
  return new Promise((resolve, reject) => {
    const parsed = new URL(url);
    const transport = parsed.protocol === 'https:' ? https : http;
    const reqHeaders = { ...headers };
    const payload = body === null ? null : Buffer.from(body, 'utf8');
    if (payload !== null && !Object.hasOwn(reqHeaders, 'content-length')) {
      reqHeaders['content-length'] = String(payload.byteLength);
    }
    const req = transport.request(
      {
        protocol: parsed.protocol,
        hostname: parsed.hostname,
        port: parsed.port || (parsed.protocol === 'https:' ? 443 : 80),
        path: `${parsed.pathname}${parsed.search}`,
        method,
        headers: reqHeaders,
        timeout: timeoutMs,
      },
      res => {
        const chunks = [];
        let size = 0;
        res.on('data', chunk => {
          size += chunk.length;
          if (size > MAX_OUTPUT_BYTES) {
            req.destroy(new Error('HTTP response body exceeded 10 MiB cap.'));
            return;
          }
          chunks.push(chunk);
        });
        res.on('end', () => {
          const rawText = Buffer.concat(chunks).toString('utf8');
          const resHeaders = {};
          for (const [k, v] of Object.entries(res.headers)) {
            resHeaders[k.toLowerCase()] = Array.isArray(v) ? v.join(', ') : String(v ?? '');
          }
          const contentType = resHeaders['content-type'] ?? '';
          const isJson = /\b(?:application\/json|\+json)\b/i.test(contentType);
          let parsedBody = rawText;
          if (isJson) {
            if (!rawText.trim()) parsedBody = null;
            else {
              try {
                parsedBody = parseScenarioJson(rawText);
              } catch {
                parsedBody = rawText;
              }
            }
          }
          resolve({ status: res.statusCode ?? 0, headers: resHeaders, body: parsedBody });
        });
        res.on('error', reject);
      },
    );
    req.on('timeout', () => req.destroy(new Error(`HTTP request timed out after ${timeoutMs}ms.`)));
    req.on('error', reject);
    if (payload !== null) req.write(payload);
    req.end();
  });
}

function probeTcpPort(host, port, timeoutMs = 500) {
  return new Promise(resolve => {
    const socket = net.createConnection({ host, port });
    let done = false;
    const finish = ok => {
      if (done) return;
      done = true;
      socket.destroy();
      resolve(ok);
    };
    socket.setTimeout(timeoutMs);
    socket.on('connect', () => finish(true));
    socket.on('timeout', () => finish(false));
    socket.on('error', () => finish(false));
  });
}

function delay(ms) {
  return new Promise(resolve => setTimeout(resolve, ms));
}

async function stopChildProcess(child) {
  if (!child || child.exitCode !== null || child.signalCode !== null) return;
  await new Promise(resolve => {
    let settled = false;
    const done = () => {
      if (settled) return;
      settled = true;
      clearTimeout(killer);
      clearTimeout(fallback);
      resolve();
    };
    child.once('exit', done);
    child.once('close', done);
    try { child.kill('SIGTERM'); } catch { done(); return; }
    const killer = setTimeout(() => {
      try { child.kill('SIGKILL'); } catch {}
    }, 2000);
    killer.unref();
    const fallback = setTimeout(done, 4000);
    fallback.unref();
  });
}

async function waitForHttpReady({ baseUrl, port, readyPath, timeoutMs, childExited }) {
  const deadline = Date.now() + timeoutMs;
  while (Date.now() < deadline) {
    const exitInfo = childExited();
    if (exitInfo) {
      return { ok: false, reason: `HTTP server exited before becoming ready (${exitInfo}).` };
    }
    if (readyPath) {
      try {
        const res = await sendHttpRequest({
          method: 'GET',
          url: `${baseUrl}${readyPath}`,
          headers: {},
          body: null,
          timeoutMs: Math.min(2000, Math.max(200, deadline - Date.now())),
        });
        if (res.status >= 200 && res.status < 400) return { ok: true };
      } catch {
        // retry until deadline
      }
    } else if (await probeTcpPort('127.0.0.1', port, 300)) {
      return { ok: true };
    }
    await delay(50);
  }
  return { ok: false, reason: `HTTP server did not become ready within ${timeoutMs}ms.` };
}

export async function createHttpSession(binding, { cwd, env = process.env, spawn = nodeSpawn } = {}) {
  let child = null;
  let baseUrl = binding.url;
  let exitedInfo = null;
  let stderrTail = '';

  if (binding.command) {
    let port;
    try {
      port = await allocateLoopbackPort();
    } catch (err) {
      return { ok: false, not_run: `Could not reserve HTTP port: ${err.message}`, transport_error: 'transport-http-error' };
    }
    baseUrl = `http://127.0.0.1:${port}`;
    const argv = binding.command.map(word => word.replaceAll('{port}', String(port)).replaceAll('{PORT}', String(port)));
    try {
      child = spawn(argv[0], argv.slice(1), {
        cwd,
        env: { ...env, ...(binding.env ?? {}), PORT: String(port), HOST: '127.0.0.1' },
        shell: false,
        stdio: ['ignore', 'pipe', 'pipe'],
      });
    } catch (err) {
      return { ok: false, not_run: `HTTP server failed to start: ${err.message}`, transport_error: 'spawn-error' };
    }
    child.stderr?.on('data', chunk => {
      stderrTail = (stderrTail + chunk.toString('utf8')).slice(-4096);
    });
    child.stdout?.resume();
    child.on('error', err => {
      exitedInfo = `spawn error: ${err.message}`;
    });
    child.on('exit', (code, signal) => {
      exitedInfo = signal ? `signal ${signal}` : `exit ${code}`;
    });

    const ready = await waitForHttpReady({
      baseUrl,
      port,
      readyPath: binding.ready,
      timeoutMs: binding.ready_timeout_ms ?? DEFAULT_READY_TIMEOUT_MS,
      childExited: () => exitedInfo,
    });
    if (!ready.ok) {
      await stopChildProcess(child);
      const tailNote = stderrTail.trim() ? ` stderr: ${stderrTail.trim().split('\n').at(-1)}` : '';
      return { ok: false, not_run: `${ready.reason}${tailNote}`, transport_error: 'transport-http-error' };
    }
  } else if (binding.ready) {
    const ready = await waitForHttpReady({
      baseUrl,
      port: null,
      readyPath: binding.ready,
      timeoutMs: binding.ready_timeout_ms ?? 5000,
      childExited: () => null,
    });
    if (!ready.ok) {
      return { ok: false, not_run: ready.reason, transport_error: 'transport-http-error' };
    }
  }

  return {
    ok: true,
    baseUrl,
    async invoke(step, { entry = null } = {}) {
      const req = buildHttpRequest(step.input, { entry, baseUrl, defaultHeaders: binding.headers });
      if (!req.ok) return { not_run: req.reason };
      try {
        const res = await sendHttpRequest({
          method: req.method,
          url: req.url,
          headers: req.headers,
          body: req.body,
          timeoutMs: binding.timeout_ms ?? DEFAULT_HTTP_TIMEOUT_MS,
        });
        if (Object.hasOwn(step, 'expected_error') && res.status >= 400) {
          const bodyErr = isPlainObject(res.body?.error) ? res.body.error : isPlainObject(res.body) && typeof res.body.code === 'string' ? res.body : null;
          const error = bodyErr ?? { code: String(res.status), message: typeof res.body === 'string' ? res.body : `HTTP ${res.status}`, status: res.status };
          return { error, result: res };
        }
        return { result: res };
      } catch (err) {
        return { not_run: `HTTP request did not complete: ${err.message}`, transport_error: 'transport-http-error' };
      }
    },
    async close() {
      await stopChildProcess(child);
    },
  };
}

export async function createMcpSession(binding, { cwd, env = process.env, spawn = nodeSpawn } = {}) {
  let child;
  try {
    child = spawn(binding.command[0], binding.command.slice(1), {
      cwd,
      env: { ...env, ...(binding.env ?? {}) },
      shell: false,
      stdio: ['pipe', 'pipe', 'pipe'],
    });
  } catch (err) {
    return { ok: false, not_run: `MCP server failed to start: ${err.message}`, transport_error: 'spawn-error' };
  }

  let nextId = 1;
  let closed = false;
  let exitReason = null;
  let stderrTail = '';
  const pending = new Map();

  const failAllPending = reason => {
    for (const entry of pending.values()) {
      clearTimeout(entry.timer);
      entry.reject(new Error(reason));
    }
    pending.clear();
  };

  child.stderr?.on('data', chunk => {
    stderrTail = (stderrTail + chunk.toString('utf8')).slice(-4096);
  });
  child.stdin?.on('error', () => {});
  child.on('error', err => {
    exitReason = `spawn error: ${err.message}`;
    closed = true;
    failAllPending(exitReason);
  });
  child.on('exit', (code, signal) => {
    exitReason = signal ? `signal ${signal}` : `exit ${code}`;
    closed = true;
    failAllPending(`MCP server exited (${exitReason})`);
  });

  const rl = createInterface({ input: child.stdout, crlfDelay: Infinity });
  rl.on('line', line => {
    const trimmed = line.trim();
    if (!trimmed) return;
    let msg;
    try {
      msg = parseScenarioJson(trimmed);
    } catch {
      return;
    }
    if (!isPlainObject(msg) || msg.id === undefined || msg.id === null) return;
    const key = String(msg.id);
    const waiter = pending.get(key);
    if (!waiter) return;
    pending.delete(key);
    clearTimeout(waiter.timer);
    waiter.resolve(msg);
  });

  const request = (method, params, timeoutMs) => new Promise((resolve, reject) => {
    if (closed || !child.stdin?.writable) {
      reject(new Error(exitReason ?? 'MCP server is closed.'));
      return;
    }
    const id = nextId++;
    const key = String(id);
    const timer = setTimeout(() => {
      pending.delete(key);
      reject(new Error(`MCP ${method} timed out after ${timeoutMs}ms.`));
    }, timeoutMs);
    timer.unref();
    pending.set(key, { resolve, reject, timer });
    const frame = stringifyScenarioJson({ jsonrpc: '2.0', id, method, params }) + '\n';
    child.stdin.write(frame, err => {
      if (err) {
        pending.delete(key);
        clearTimeout(timer);
        reject(err);
      }
    });
  });

  const close = async () => {
    closed = true;
    failAllPending('MCP session closed.');
    rl.close();
    try { child.stdin?.end(); } catch {}
    await stopChildProcess(child);
  };

  const timeoutMs = binding.timeout_ms ?? DEFAULT_MCP_TIMEOUT_MS;
  try {
    const init = await request(
      'initialize',
      {
        protocolVersion: '2025-03-26',
        capabilities: {},
        clientInfo: { name: 'pdd', version: '0.1.59' },
      },
      Math.min(timeoutMs, DEFAULT_READY_TIMEOUT_MS),
    );
    if (init.error) {
      await close();
      return { ok: false, not_run: `MCP initialize failed: ${init.error.message ?? JSON.stringify(init.error)}`, transport_error: 'transport-mcp-error' };
    }
    if (!closed && child.stdin?.writable) {
      child.stdin.write(stringifyScenarioJson({ jsonrpc: '2.0', method: 'notifications/initialized' }) + '\n');
    }
  } catch (err) {
    await close();
    const tailNote = stderrTail.trim() ? ` stderr: ${stderrTail.trim().split('\n').at(-1)}` : '';
    return { ok: false, not_run: `MCP initialize did not complete: ${err.message}${tailNote}`, transport_error: 'transport-mcp-error' };
  }

  return {
    ok: true,
    async invoke(step) {
      const input = step.input;
      if (!isPlainObject(input)) return { not_run: 'MCP step input must be an object.' };
      let toolName = binding.tool ?? step.operation;
      let toolArgs = input;
      if ((typeof input.tool === 'string' || typeof input.name === 'string') && isPlainObject(input.arguments)) {
        toolName = input.tool ?? input.name;
        toolArgs = input.arguments;
      }
      if (typeof toolName !== 'string' || !toolName) {
        return { not_run: 'MCP step requires a tool name.' };
      }
      let response;
      try {
        response = await request('tools/call', { name: toolName, arguments: toolArgs }, timeoutMs);
      } catch (err) {
        return { not_run: `MCP tools/call did not complete: ${err.message}`, transport_error: 'transport-mcp-error' };
      }
      if (response.error) {
        return {
          error: {
            code: String(response.error.code ?? 'mcp-error'),
            message: typeof response.error.message === 'string' ? response.error.message : 'MCP error',
            ...(response.error.data !== undefined ? { data: response.error.data } : {}),
          },
        };
      }
      const result = response.result;
      if (Object.hasOwn(step, 'expected_error') && isPlainObject(result) && result.isError === true) {
        const text = Array.isArray(result.content) && typeof result.content[0]?.text === 'string' ? result.content[0].text : '';
        let parsedErr = null;
        if (text) {
          try {
            const parsed = parseScenarioJson(text);
            if (isPlainObject(parsed) && typeof parsed.code === 'string') parsedErr = parsed;
          } catch {}
        }
        return { error: parsedErr ?? { code: 'mcp-tool-error', message: text || 'MCP tool returned isError: true' }, result };
      }
      return { result };
    },
    close,
  };
}
