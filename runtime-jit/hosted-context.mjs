// Helpers the hosted runner uses for each job: the Interpreter embed link, the repo and
// story labels sent with each job, and the "closed from the website" check.
// Agent timing (prompt and code time) lives in Rust: crates/pdd-runtime/src/agent_timing.rs.

import { closeSync, openSync, readSync, realpathSync, writeFileSync } from 'node:fs';
import { basename, join, relative, resolve, isAbsolute, sep } from 'node:path';
import { spawnSync } from 'node:child_process';

const DEFAULT_WEB_ORIGIN = 'https://pdd.dev';
/** The closed-from-website lookup gives up after this long. */
const CLOSE_LOOKUP_TIMEOUT_MS = 3000;
/** Only the start of a story file is read for its heading. */
const STORY_HEAD_BYTES = 4096;

const SLUG_PART = /^[A-Za-z0-9_.-]{1,100}$/;

/**
 * `owner/name` from a GitHub remote (`https://github.com/o/r`, `git@github.com:o/r`,
 * `ssh://git@github.com/o/r`), with any user name, password, query or fragment dropped.
 * Any other remote gives ''.
 */
export function slugFromRemote(url) {
  const u = String(url || '').trim();
  let path = '';
  if (u.startsWith('git@github.com:')) {
    path = u.slice('git@github.com:'.length);
  } else {
    let parsed;
    try {
      parsed = new URL(u);
    } catch {
      return '';
    }
    if (parsed.hostname.toLowerCase() !== 'github.com') return '';
    if (!['https:', 'ssh:', 'git+ssh:'].includes(parsed.protocol)) return '';
    path = parsed.pathname;
  }
  path = path.split(/[?#]/)[0].replace(/^\/+|\/+$/g, '').replace(/\.git$/, '');
  const parts = path.split('/');
  if (parts.length !== 2) return '';
  const [owner, name] = parts;
  if (!SLUG_PART.test(owner) || !SLUG_PART.test(name) || owner === '.' || owner === '..' || name === '.' || name === '..') {
    return '';
  }
  return `${owner}/${name}`;
}
/** The `owner/name` of the `origin` GitHub remote of `cwd`, or '' when there is none. */
export function detectRepoSlug(cwd) {
  if (!cwd) return '';
  try {
    const res = spawnSync('git', ['remote', 'get-url', 'origin'], {
      cwd,
      encoding: 'utf8',
      timeout: 3000,
    });
    if (res.status === 0) return slugFromRemote(res.stdout);
  } catch {}
  return '';
}

/**
 * `PDD_WEB_ORIGIN` when it is safe for the browser handoff: `https://pdd.dev`,
 * `https://promptdriven.ai` or a sub-domain of it, or a loopback address. Otherwise ''.
 */
export function allowedWebOrigin(raw) {
  const value = String(raw ?? '').trim();
  if (!value) return '';
  let u;
  try {
    u = new URL(value);
  } catch {
    return '';
  }
  if (u.username || u.password || u.search || u.hash || (u.pathname && u.pathname !== '/')) return '';
  const host = u.hostname.toLowerCase();
  const loopback = host === '127.0.0.1' || host === 'localhost' || host === '[::1]' || host === '::1';
  const trusted = u.protocol === 'https:'
    && (host === 'pdd.dev' || host === 'promptdriven.ai' || host.endsWith('.promptdriven.ai'));
  if (!trusted && !(loopback && (u.protocol === 'http:' || u.protocol === 'https:'))) return '';
  return u.origin;
}

/** The story name for a label: the last path part without `.md`/`.json`, at most 80 characters. */
export function storyLabel(word) {
  const raw = String(word || '').trim().replace(/\\/g, '/');
  const last = raw.split('/').filter(Boolean).pop() || '';
  return last.replace(/\.(md|json)$/i, '').replace(/[^A-Za-z0-9_. -]/g, '').slice(0, 80);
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

  const explicitWebOrigin = allowedWebOrigin(env.PDD_WEB_ORIGIN);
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
  const safeRepo = slugFromRemote(`https://github.com/${String(repoSlug || '')}`);
  const safeLabel = storyLabel(label);
  if (safeRepo) frag.set('repo', safeRepo);
  if (safeLabel) frag.set('label', safeLabel);
  return `${webOrigin}/account?tab=interpreter#${frag.toString()}`;
}

/**
 * Wrap the runtime fetch for one `pdd run` so the terminal can say why the session closed.
 * The saved-test watch ends when `/v1/try/<id>/tests` answers 401, 403 or 410. Then
 * `closedFromWebsite()` reads `/v1/runs/<id>` once and reports whether the owner ended the
 * session from the website (`ended_by: "website"`).
 */
export function watchTryClosedFromWebsite(fetchFn, { timeoutMs = CLOSE_LOOKUP_TIMEOUT_MS } = {}) {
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
    const controller = new AbortController();
    let timer;
    const timeout = new Promise((done) => {
      timer = setTimeout(() => {
        controller.abort();
        done(false);
      }, timeoutMs);
    });
    const lookup = (async () => {
      try {
        const headers = { Accept: 'application/json' };
        if (seen.authorization) headers.Authorization = seen.authorization;
        const response = await fetchFn(seen.runUrl, { headers, signal: controller.signal });
        if (response.status !== 200) return false;
        const doc = await response.json();
        return doc?.ended_by === 'website';
      } catch {
        return false;
      }
    })();
    try {
      return await Promise.race([lookup, timeout]);
    } finally {
      clearTimeout(timer);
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

/**
 * The exit code for `pdd run`: 0 with the closed message when the owner ended the session
 * from the website, otherwise the runner's own code unchanged.
 */
export function finishTryExit(code, closedFromWebsite) {
  if (closedFromWebsite) return { code: 0, message: 'This session was closed from the website.\n' };
  return { code: typeof code === 'number' ? code : 0, message: '' };
}

/** The command that opens `url` in the person's browser on this platform. */
export function openerCommand(url, platform = process.platform) {
  if (platform === 'darwin') return { cmd: 'open', args: [url] };
  // `start` needs an empty title first; the quotes keep `&` in the link from ending the command.
  if (platform === 'win32') return { cmd: 'cmd', args: ['/c', 'start', '""', `"${String(url).replace(/"/g, '')}"`] };
  return { cmd: 'xdg-open', args: [url] };
}

/** The git top-level folder of `cwd`, or `cwd` when git cannot tell. */
function gitTopLevel(cwd) {
  try {
    const top = spawnSync('git', ['rev-parse', '--show-toplevel'], { cwd, encoding: 'utf8', timeout: 3000 });
    if (top.status === 0 && top.stdout.trim()) return top.stdout.trim();
  } catch {}
  return resolve(cwd);
}

/** True when `child` is `root` or inside it (both are real paths). */
function isInside(root, child) {
  const rel = relative(root, child);
  return rel === '' || (!!rel && !rel.startsWith('..') && !isAbsolute(rel));
}

/** The story name for a scenario or seed path, or '' when it is not a plain story test path. */
export function storyNameForScenario(scenario) {
  const raw = typeof scenario === 'string' ? scenario.trim().replace(/\\/g, '/') : '';
  if (!raw || raw.includes('..') || raw.startsWith('/')) return '';
  const clean = raw.replace(/^\.\/+/, '');
  const match = clean.match(/^(?:tests\/runtime\/|tests\/|user_stories\/)?([A-Za-z0-9_.-]+)\.(?:json|md)$/i)
    || clean.match(/^([A-Za-z0-9_.-]+)$/);
  return match ? match[1] : '';
}

/**
 * The story heading for a job's scenario or seed: `tests/<name>.json`,
 * `tests/runtime/<name>.json` and `user_stories/<name>.md` map to `user_stories/<name>.md`,
 * whose first `# Story: <title>` (or `# <title>`) line wins. Returns '' when there is no
 * such story file, when the file (after symlinks) is outside the repository, or on any doubt.
 * Reads only the first 4 KiB of one local file.
 */
export function storyTitleForScenario(repoRoot, scenario) {
  const name = storyNameForScenario(scenario);
  if (!name || !repoRoot) return '';
  let fd;
  try {
    const realRoot = realpathSync(repoRoot);
    const realFile = realpathSync(join(realRoot, 'user_stories', `${name}.md`));
    if (!isInside(realRoot, realFile) || !realFile.startsWith(realRoot + sep)) return '';
    fd = openSync(realFile, 'r');
    const buf = Buffer.alloc(STORY_HEAD_BYTES);
    const n = readSync(fd, buf, 0, STORY_HEAD_BYTES, 0);
    const text = buf.subarray(0, n).toString('utf8');
    const heading = text.split(/\r?\n/).find((line) => /^#\s+\S/.test(line));
    if (!heading) return '';
    return heading.replace(/^#\s+/, '').replace(/^story:\s*/i, '').replace(/\s+/g, ' ').trim().slice(0, 200);
  } catch {
    return '';
  } finally {
    if (fd !== undefined) {
      try { closeSync(fd); } catch {}
    }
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
export function withJobContextHeaders(fetchFn, { cwd = process.cwd(), env = process.env } = {}) {
  let repoRoot = null;
  let repoSlug = null;
  return async (url, init = {}) => {
    let isCheckSubmit = false;
    try {
      const method = String(init?.method || 'GET').toUpperCase();
      const path = new URL(String(url)).pathname;
      isCheckSubmit = method === 'POST' && path === '/v1/check';
      if (method === 'POST' && (path === '/v1/check' || path === '/v1/try')) {
        repoRoot ??= gitTopLevel(cwd);
        repoSlug ??= detectRepoSlug(cwd);
        const request = await readSubmitRequest(init.body);
        const title = storyTitleForScenario(repoRoot, request?.scenario ?? request?.seed);
        const headers = plainHeaders(init.headers);
        if (repoSlug) headers['X-PDD-Repo-Slug'] = repoSlug;
        if (title) headers['X-PDD-Story-Title'] = encodeURIComponent(title);
        init = { ...init, headers };
      }
    } catch {}
    const response = await fetchFn(url, init);
    if (isCheckSubmit && response && response.status >= 200 && response.status < 300) {
      markHostedCheck(env);
    }
    return response;
  };
}

/** Tells `pdd` that a hosted check was really submitted, so agent timing may upload. */
function markHostedCheck(env) {
  const marker = String(env?.PDD_HOSTED_CHECK_MARKER ?? '').trim();
  if (!marker || !isAbsolute(marker) || !basename(marker).startsWith('pdd-hosted-check-')) return;
  try {
    writeFileSync(marker, '1', { flag: 'w', mode: 0o600 });
  } catch {}
}
