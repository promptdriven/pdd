#!/usr/bin/env node
/**
 * Transparent local recording proxy for the Stock vs PDD Parity Canary.
 * Supports BOTH https:// live gateways and http:// local FastAPI / mock gateways,
 * forwards HTTP/1.1 + WebSocket upgrades transparently, rewrites lease gateway URLs
 * back through this proxy, measures wire vs decoded bytes, and NEVER logs secrets.
 */

import http from 'node:http';
import https from 'node:https';
import net from 'node:net';
import tls from 'node:tls';
import zlib from 'node:zlib';
import fs from 'node:fs';
import { fileURLToPath } from 'node:url';

const SAFE_HEADERS = [
  'accept-encoding',
  'content-encoding',
  'content-type',
  'content-length',
  'cache-control',
  'vary',
  'x-pdd-agy-gzip-response',
  'x-pdd-upstream-content-encoding',
  'x-pdd-no-retry',
  'x-pdd-lease-invalid',
  'x-pdd-client-version',
  'x-codex-primary-used-percent',
  'x-codex-secondary-used-percent',
  'openai-beta',
  'version',
  'user-agent',
  'upgrade',
  'connection',
];

function sanitizePath(rawUrl) {
  try {
    const u = new URL(rawUrl, 'http://127.0.0.1');
    const query_keys = [...new Set([...u.searchParams.keys()])].sort();
    return { path: u.pathname, query_keys, query_len: u.search.length };
  } catch {
    return { path: String(rawUrl || '/'), query_keys: [], query_len: 0 };
  }
}

function safeHeaderSummary(headers) {
  const names = Object.keys(headers || {}).sort();
  const safe = {};
  for (const k of SAFE_HEADERS) {
    if (headers && headers[k] !== undefined) {
      safe[k] = String(headers[k]);
    }
  }
  return {
    names,
    has_etag: Boolean(headers && headers.etag !== undefined),
    has_if_none_match: Boolean(headers && headers['if-none-match'] !== undefined),
    safe,
  };
}

function measureDecoded(buf, encoding) {
  if (!buf || buf.length === 0) return 0;
  const enc = String(encoding || '').toLowerCase().trim();
  try {
    if (enc === 'gzip' || enc === 'x-gzip') return zlib.gunzipSync(buf).length;
    if (enc === 'deflate') return zlib.inflateSync(buf).length;
    if (enc === 'br') return zlib.brotliDecompressSync(buf).length;
  } catch {
    return -1;
  }
  return buf.length;
}

function extractNonSecretLeaseMetadata(plainJsonText) {
  try {
    const parsed = JSON.parse(plainJsonText);
    const lease = parsed?.lease && typeof parsed.lease === 'object' ? parsed.lease : parsed;
    const account = parsed?.account && typeof parsed.account === 'object' ? parsed.account : null;
    return {
      state: typeof parsed?.state === 'string' ? parsed.state : null,
      provider: typeof account?.provider === 'string' ? account.provider : null,
      account_label: typeof account?.label === 'string' ? account.label : null,
      lease_id: typeof lease?.lease_id === 'string' ? lease.lease_id : null,
      rate_limit_tier:
        lease && Object.prototype.hasOwnProperty.call(lease, 'rate_limit_tier')
          ? lease.rate_limit_tier
          : undefined,
      plan_type: typeof lease?.plan_type === 'string' ? lease.plan_type : null,
      auto_rotate: typeof lease?.auto_rotate === 'boolean' ? lease.auto_rotate : null,
    };
  } catch {
    return null;
  }
}

export async function startRecordingProxy({
  upstreamUrl = 'https://accounts.promptdriven.ai',
  logPath = null,
  label = 'canary',
  rewriteLeaseUrls = true,
} = {}) {
  const parsedUpstream = new URL(upstreamUrl);
  const isHttps = parsedUpstream.protocol === 'https:';
  const upstreamHost = parsedUpstream.hostname;
  const upstreamPort = parsedUpstream.port
    ? Number(parsedUpstream.port)
    : isHttps
      ? 443
      : 80;
  const upstreamOrigin = parsedUpstream.origin;
  const upstreamWsOrigin = upstreamOrigin.replace(/^http/, 'ws');
  const upstreamHostHeader = parsedUpstream.port
    ? `${upstreamHost}:${upstreamPort}`
    : upstreamHost;

  let currentLabel = label;
  const records = [];
  const leaseSnapshots = [];
  const logStream = logPath ? fs.createWriteStream(logPath, { flags: 'a' }) : null;

  function emit(obj) {
    const entry = { cli: currentLabel, ts_ms: Date.now(), ...obj };
    records.push(entry);
    if (logStream) {
      logStream.write(JSON.stringify(entry) + '\n');
    }
  }

  let listenPort = 0;

  const server = http.createServer((clientReq, clientRes) => {
    const started = Date.now();
    const { path, query_keys, query_len } = sanitizePath(clientReq.url || '/');
    const reqHdrs = safeHeaderSummary(clientReq.headers);
    const reqChunks = [];
    let reqBytes = 0;

    const isLeaseEndpoint =
      rewriteLeaseUrls &&
      clientReq.method === 'POST' &&
      (path === '/v1/accounts/lease' || path.endsWith('/lease'));

    clientReq.on('data', (chunk) => {
      reqBytes += chunk.length;
      reqChunks.push(chunk);
    });

    clientReq.on('end', () => {
      const reqBody = Buffer.concat(reqChunks);
      const outHeaders = { ...clientReq.headers, host: upstreamHostHeader };
      delete outHeaders['proxy-connection'];

      const transport = isHttps ? https : http;
      const upReq = transport.request(
        {
          hostname: upstreamHost,
          port: upstreamPort,
          method: clientReq.method,
          path: clientReq.url,
          headers: outHeaders,
        },
        (upRes) => {
          const respHdrs = safeHeaderSummary(upRes.headers);
          const respChunks = [];
          let respBytes = 0;
          const isStreaming =
            String(upRes.headers['content-type'] || '').includes('text/event-stream') ||
            path.includes('streamGenerateContent') ||
            path.includes('/v1/messages') ||
            path.includes('/codex/responses');

          if (isLeaseEndpoint) {
            upRes.on('data', (c) => {
              respBytes += c.length;
              respChunks.push(c);
            });
            upRes.on('end', () => {
              const rawBuf = Buffer.concat(respChunks);
              const enc = String(upRes.headers['content-encoding'] || '').toLowerCase();
              let plainBuf = rawBuf;
              try {
                if (enc === 'gzip' || enc === 'x-gzip') plainBuf = zlib.gunzipSync(rawBuf);
                else if (enc === 'br') plainBuf = zlib.brotliDecompressSync(rawBuf);
                else if (enc === 'deflate') plainBuf = zlib.inflateSync(rawBuf);
              } catch {
                // Keep raw buffer if decompression fails.
              }

              const plainText = plainBuf.toString('utf8');
              const meta = extractNonSecretLeaseMetadata(plainText);
              if (meta) leaseSnapshots.push({ cli: currentLabel, ...meta });

              const localHttp = `http://127.0.0.1:${listenPort}`;
              const localWs = `ws://127.0.0.1:${listenPort}`;
              const rewritten = plainText
                .replaceAll(upstreamOrigin, localHttp)
                .replaceAll(upstreamWsOrigin, localWs);
              const outBuf = Buffer.from(rewritten, 'utf8');

              const headersOut = { ...upRes.headers };
              delete headersOut['content-encoding'];
              delete headersOut['transfer-encoding'];
              headersOut['content-length'] = String(outBuf.length);
              clientRes.writeHead(upRes.statusCode || 502, headersOut);
              clientRes.end(outBuf);

              emit({
                kind: 'http',
                method: clientReq.method,
                path,
                query_keys,
                query_len,
                status: upRes.statusCode,
                duration_ms: Date.now() - started,
                req_wire_bytes: reqBytes,
                req_decoded_bytes: measureDecoded(reqBody, clientReq.headers['content-encoding']),
                resp_wire_bytes: respBytes,
                resp_decoded_bytes: plainBuf.length,
                req_content_encoding: clientReq.headers['content-encoding'] || null,
                resp_content_encoding: upRes.headers['content-encoding'] || null,
                upstream_req_content_encoding: upRes.headers['x-pdd-upstream-content-encoding'] || null,
                req_headers: reqHdrs,
                resp_headers: respHdrs,
                lease_rewritten: true,
              });
            });
          } else {
            clientRes.writeHead(upRes.statusCode || 502, upRes.headers);
            upRes.on('data', (c) => {
              respBytes += c.length;
              if (respBytes <= 4 * 1024 * 1024) respChunks.push(c);
              clientRes.write(c);
            });
            upRes.on('end', () => {
              clientRes.end();
              const rawBuf = respBytes <= 4 * 1024 * 1024 ? Buffer.concat(respChunks) : null;
              emit({
                kind: isStreaming ? 'http_stream' : 'http',
                method: clientReq.method,
                path,
                query_keys,
                query_len,
                status: upRes.statusCode,
                duration_ms: Date.now() - started,
                req_wire_bytes: reqBytes,
                req_decoded_bytes: measureDecoded(reqBody, clientReq.headers['content-encoding']),
                resp_wire_bytes: respBytes,
                resp_decoded_bytes: rawBuf
                  ? measureDecoded(rawBuf, upRes.headers['content-encoding'])
                  : -2,
                req_content_encoding: clientReq.headers['content-encoding'] || null,
                resp_content_encoding: upRes.headers['content-encoding'] || null,
                upstream_req_content_encoding: upRes.headers['x-pdd-upstream-content-encoding'] || null,
                req_headers: reqHdrs,
                resp_headers: respHdrs,
              });
            });
          }
        }
      );

      upReq.on('error', (err) => {
        emit({
          kind: 'http_error',
          method: clientReq.method,
          path,
          status: 502,
          error: err.message,
          duration_ms: Date.now() - started,
          req_wire_bytes: reqBytes,
          resp_wire_bytes: 0,
        });
        if (!clientRes.headersSent) {
          clientRes.writeHead(502);
          clientRes.end('Bad Gateway');
        }
      });

      if (reqBody.length > 0) upReq.write(reqBody);
      upReq.end();
    });
  });

  // Transparent WebSocket tunnel for both https:// (TLS) and http:// (plain TCP) upstreams.
  server.on('upgrade', (clientReq, clientSocket, head) => {
    const started = Date.now();
    const { path, query_keys, query_len } = sanitizePath(clientReq.url || '/');
    const reqHdrs = safeHeaderSummary(clientReq.headers);
    let clientBytes = head.length;
    let serverBytes = 0;
    let statusLine = '';
    let logged = false;

    const onConnected = () => {
      let rawReq = `${clientReq.method} ${clientReq.url} HTTP/1.1\r\n`;
      for (let i = 0; i < clientReq.rawHeaders.length; i += 2) {
        const k = clientReq.rawHeaders[i];
        const v = clientReq.rawHeaders[i + 1];
        if (k.toLowerCase() === 'host') {
          rawReq += `Host: ${upstreamHostHeader}\r\n`;
        } else {
          rawReq += `${k}: ${v}\r\n`;
        }
      }
      rawReq += '\r\n';
      upSocket.write(rawReq);
      if (head.length > 0) upSocket.write(head);
    };

    const upSocket = isHttps
      ? tls.connect({ host: upstreamHost, port: upstreamPort, servername: upstreamHost }, onConnected)
      : net.connect({ host: upstreamHost, port: upstreamPort }, onConnected);

    let headerParsed = false;
    let headerBuf = Buffer.alloc(0);

    upSocket.on('data', (chunk) => {
      serverBytes += chunk.length;
      if (!headerParsed) {
        headerBuf = Buffer.concat([headerBuf, chunk]);
        const idx = headerBuf.indexOf('\r\n\r\n');
        if (idx !== -1) {
          headerParsed = true;
          const hdrText = headerBuf.subarray(0, idx).toString('utf8');
          statusLine = hdrText.split('\r\n')[0] || '';
        }
      }
      clientSocket.write(chunk);
    });

    clientSocket.on('data', (chunk) => {
      clientBytes += chunk.length;
      upSocket.write(chunk);
    });

    function finish(reason) {
      if (logged) return;
      logged = true;
      const statusMatch = statusLine.match(/HTTP\/\S+\s+(\d+)/);
      emit({
        kind: 'websocket',
        method: clientReq.method,
        path,
        query_keys,
        query_len,
        status: statusMatch ? Number(statusMatch[1]) : 101,
        status_line: statusLine,
        duration_ms: Date.now() - started,
        req_wire_bytes: clientBytes,
        resp_wire_bytes: serverBytes,
        req_headers: reqHdrs,
        close_reason: reason,
      });
    }

    upSocket.on('end', () => {
      clientSocket.end();
      finish('upstream_end');
    });
    clientSocket.on('end', () => {
      upSocket.end();
      finish('client_end');
    });
    upSocket.on('error', (e) => {
      clientSocket.destroy();
      finish(`upstream_err:${e.message}`);
    });
    clientSocket.on('error', (e) => {
      upSocket.destroy();
      finish(`client_err:${e.message}`);
    });
  });

  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(0, '127.0.0.1', () => {
      listenPort = server.address().port;
      resolve();
    });
  });

  return {
    port: listenPort,
    origin: `http://127.0.0.1:${listenPort}`,
    setLabel(nextLabel) {
      currentLabel = nextLabel;
    },
    getRecords() {
      return records.slice();
    },
    getLeaseSnapshots() {
      return leaseSnapshots.slice();
    },
    resetRecords() {
      records.length = 0;
    },
    async close() {
      server.closeAllConnections?.();
      await new Promise((resolve) => server.close(() => resolve()));
      if (logStream) {
        await new Promise((resolve) => logStream.end(resolve));
      }
    },
  };
}

// Standalone CLI mode: node scripts/parity-canary/proxy.mjs <log.jsonl> [upstreamUrl] [label]
const isMain = process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1];
if (isMain) {
  const logPath = process.argv[2];
  const upstreamUrl = process.argv[3] || 'https://accounts.promptdriven.ai';
  const label = process.argv[4] || 'run';
  if (!logPath) {
    console.error('Usage: node scripts/parity-canary/proxy.mjs <log.jsonl> [upstreamUrl] [label]');
    process.exit(2);
  }
  const proxy = await startRecordingProxy({ upstreamUrl, logPath, label });
  process.stdout.write(`READY ${proxy.port}\n`);
}
