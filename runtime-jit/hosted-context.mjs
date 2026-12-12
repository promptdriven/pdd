// Helpers the hosted runner uses for each job: the Interpreter embed link, the repo and
// story labels sent with each job, and the "closed from the website" check.
// Agent timing (prompt and code time) lives in Rust: crates/pdd-runtime/src/agent_timing.rs.

import { readFileSync } from 'node:fs';
import { basename, join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';

const DEFAULT_WEB_ORIGIN = 'https://pdd.dev';
export function detectRepoSlug(cwd) {
  if (!cwd) return 'default';
  try {
    const res = spawnSync('git', ['remote', 'get-url', 'origin'], {
      cwd,
      encoding: 'utf8',
      timeout: 3000,
    });
    if (res.status === 0 && res.stdout.trim()) {
      const url = res.stdout.trim();
      const sshMatch = url.match(/[:/]([^/:]+\/[^/]+?)(?:\.git)?$/);
      if (sshMatch) return sshMatch[1];
    }
  } catch {}
  try {
    const top = spawnSync('git', ['rev-parse', '--show-toplevel'], {
      cwd,
      encoding: 'utf8',
      timeout: 3000,
    });
    if (top.status === 0 && top.stdout.trim()) {
      return basename(top.stdout.trim());
    }
  } catch {}
  return basename(resolve(cwd)) || 'default';
}

function isProductionRuntimeHost(hostname) {
  const h = String(hostname || '').toLowerCase();
  return (
    h === 'runtime.promptdriven.ai' ||
    h.endsWith('.promptdriven.ai') ||
    h === 'pdd.dev' ||
    h.endsWith('.pdd.dev')
  );
}

/**
 * Wrap a hosted `/s/<token>/` runtime URL into `${webOrigin}/account?tab=interpreter#s=<token>&repo=...&label=...`
 * unless `--direct` or `PDD_DIRECT_OPEN=1` is set.
 * Loopback test URLs (`127.0.0.1` / `localhost`) are only wrapped when `PDD_WEB_ORIGIN` is explicitly set,
 * keeping existing CLI parity tests against local stub servers 100% unchanged.
 */
export function buildHostedEmbedOpenUrl(rawUrl, {
  direct = false,
  env = process.env,
  repoSlug = '',
  label = '',
} = {}) {
  const str = String(rawUrl || '').trim();
  if (!str) return str;
  if (direct) return str;
  const directEnv = String(env.PDD_DIRECT_OPEN ?? '').trim().toLowerCase();
  if (directEnv === '1' || directEnv === 'true' || directEnv === 'yes') {
    return str;
  }

  let parsed;
  try {
    parsed = new URL(str);
  } catch {
    return str;
  }

  const explicitWebOrigin = String(env.PDD_WEB_ORIGIN ?? '').trim().replace(/\/+$/, '');
  const shouldWrap = Boolean(explicitWebOrigin) || isProductionRuntimeHost(parsed.hostname);
  if (!shouldWrap) {
    return str;
  }

  const sMatch = parsed.pathname.match(/^\/s\/([A-Za-z0-9_-]{4,160})\/?$/);
  const rMatch = parsed.pathname.match(/^\/r\/([A-Za-z0-9_-]{4,160})\/?$/);
  if (!sMatch && !rMatch) {
    return str;
  }

  const webOrigin = explicitWebOrigin || DEFAULT_WEB_ORIGIN;
  const frag = new URLSearchParams();
  if (sMatch) {
    frag.set('s', sMatch[1]);
  } else if (rMatch) {
    frag.set('r', rMatch[1]);
  }
  if (repoSlug) frag.set('repo', repoSlug);
  if (label) frag.set('label', label);
  return `${webOrigin}/account?tab=interpreter#${frag.toString()}`;
}

/**
 * Wrap the runtime fetch for one `pdd run` so the terminal can say why the session closed.
 * The saved-test watch ends when `/v1/try/<id>/tests` answers 401, 403 or 410. Then
 * `closedFromWebsite()` reads `/v1/runs/<id>` once and reports whether the owner ended the
 * session from the website (`ended_by: "website"`).
 */
export function watchTryClosedFromWebsite(fetchFn) {
  const seen = { runUrl: null, authorization: null };
  const fetch = async (url, init = {}) => {
    const response = await fetchFn(url, init);
    try {
      const parsed = new URL(String(url));
      const match = parsed.pathname.match(/^\/v1\/try\/([^/]+)\/tests$/);
      if (match && [401, 403, 410].includes(response.status)) {
        seen.runUrl = `${parsed.origin}/v1/runs/${match[1]}`;
        seen.authorization = headerValue(init?.headers, 'authorization');
      }
    } catch {}
    return response;
  };
  const closedFromWebsite = async () => {
    if (!seen.runUrl) return false;
    try {
      const headers = { Accept: 'application/json' };
      if (seen.authorization) headers.Authorization = seen.authorization;
      const response = await fetchFn(seen.runUrl, { headers });
      if (response.status !== 200) return false;
      const doc = await response.json();
      return doc?.ended_by === 'website';
    } catch {
      return false;
    }
  };
  return { fetch, closedFromWebsite };
}

function headerValue(headers, name) {
  if (!headers) return null;
  if (typeof headers.get === 'function') return headers.get(name);
  for (const [key, value] of Object.entries(headers)) {
    if (key.toLowerCase() === name) return value;
  }
  return null;
}

/** The git top-level folder of `cwd`, or `cwd` when git cannot tell. */
function gitTopLevel(cwd) {
  try {
    const top = spawnSync('git', ['rev-parse', '--show-toplevel'], { cwd, encoding: 'utf8', timeout: 3000 });
    if (top.status === 0 && top.stdout.trim()) return top.stdout.trim();
  } catch {}
  return resolve(cwd);
}

/**
 * The story heading for a job's scenario or seed: `tests/runtime/<name>.json` maps to
 * `user_stories/<name>.md`, whose first `# Story: <title>` (or `# <title>`) line wins.
 * Returns '' when there is no such story file. Reads only local files.
 */
export function storyTitleForScenario(repoRoot, scenario) {
  const raw = typeof scenario === 'string' ? scenario.trim().replace(/\\/g, '/') : '';
  if (!raw || raw.includes('..')) return '';
  const name = raw.replace(/^\.?\/+/, '').replace(/^tests\/runtime\//, '').replace(/^user_stories\//, '')
    .replace(/\.(json|md)$/i, '');
  if (!name) return '';
  try {
    const text = readFileSync(join(repoRoot, 'user_stories', `${name}.md`), 'utf8');
    const heading = text.split(/\r?\n/).find((line) => /^#\s+\S/.test(line));
    if (!heading) return '';
    return heading.replace(/^#\s+/, '').replace(/^story:\s*/i, '').replace(/\s+/g, ' ').trim().slice(0, 200);
  } catch {
    return '';
  }
}

async function readSubmitRequest(body) {
  try {
    if (typeof body === 'string') return JSON.parse(body);
    if (body && typeof body.get === 'function') {
      const part = body.get('request');
      if (part && typeof part.text === 'function') return JSON.parse(await part.text());
      if (typeof part === 'string') return JSON.parse(part);
    }
  } catch {}
  return null;
}

function plainHeaders(headers) {
  if (!headers) return {};
  if (typeof headers.entries === 'function' && typeof headers.get === 'function') {
    return Object.fromEntries(headers.entries());
  }
  return { ...headers };
}

/**
 * Wrap the runtime fetch so every job submit (`POST /v1/check`, `POST /v1/try`) carries the
 * repository (`X-PDD-Repo-Slug`, `owner/name`) and the story heading (`X-PDD-Story-Title`,
 * percent-encoded). PDD Cloud shows them in Billing and Repos. Other requests pass unchanged.
 */
export function withJobContextHeaders(fetchFn, { cwd = process.cwd() } = {}) {
  let repoRoot = null;
  let repoSlug = null;
  return async (url, init = {}) => {
    try {
      const method = String(init?.method || 'GET').toUpperCase();
      const path = new URL(String(url)).pathname;
      if (method === 'POST' && (path === '/v1/check' || path === '/v1/try')) {
        repoRoot ??= gitTopLevel(cwd);
        repoSlug ??= detectRepoSlug(cwd);
        const request = await readSubmitRequest(init.body);
        const title = storyTitleForScenario(repoRoot, request?.scenario ?? request?.seed);
        const headers = plainHeaders(init.headers);
        if (repoSlug && repoSlug.includes('/')) headers['X-PDD-Repo-Slug'] = repoSlug;
        if (title) headers['X-PDD-Story-Title'] = encodeURIComponent(title);
        init = { ...init, headers };
      }
    } catch {}
    return fetchFn(url, init);
  };
}
