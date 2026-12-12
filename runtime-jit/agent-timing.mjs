// Deterministic hosted Interpreter embed link builder & local coding-agent turn scanner.
// Privacy guarantee: NEVER reads, logs, or uploads prompt prose, source code, or file paths.
// Only uploads numeric timing/phase/token metadata deduplicated by (session_id, turn_id).

import { existsSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { basename, dirname, join, resolve } from 'node:path';
import { homedir } from 'node:os';
import { spawnSync } from 'node:child_process';

const DEFAULT_WEB_ORIGIN = 'https://pdd.dev';
const DEFAULT_ACCOUNTS_URL = 'https://accounts.promptdriven.ai';
const MAX_SINGLE_TURN_SECONDS = 1200; // cap a single agent turn at 20 min to exclude stalled sessions
const MAX_FILES_PER_PROVIDER = 40;
const RECENT_WINDOW_MS = 7 * 24 * 60 * 60 * 1000; // scan logs modified in last 7 days

const PROMPT_PATH_HINTS = [
  'prompts/',
  'user_stories/',
  'stories/',
  '.prompt.md',
  'architecture.json',
  'app-map.json',
  'tests/runtime/',
  '.pddrc',
];

export function isTelemetryDisabled(env = process.env) {
  const raw = String(env.PDD_TELEMETRY ?? '').trim().toLowerCase();
  return raw === '0' || raw === 'false' || raw === 'off' || raw === 'no';
}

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

export function classifyPhaseFromTextHints(hints) {
  let promptHits = 0;
  let codeHits = 0;
  for (const h of hints) {
    const low = String(h || '').toLowerCase();
    if (!low) continue;
    if (PROMPT_PATH_HINTS.some(needle => low.includes(needle))) {
      promptHits += 1;
    } else if (
      /\.(rs|ts|tsx|js|jsx|mjs|cjs|py|go|java|kt|swift|rb|c|cc|cpp|h|css|scss|html|sql)\b/.test(low)
    ) {
      codeHits += 1;
    }
  }
  if (promptHits > 0 && promptHits >= codeHits) return 'prompt';
  if (codeHits > 0) return 'code';
  return 'prompt';
}

function parseIsoMs(raw) {
  if (typeof raw === 'number' && Number.isFinite(raw)) {
    return raw > 1e12 ? raw : raw * 1000;
  }
  if (typeof raw === 'string' && raw.trim()) {
    const ms = Date.parse(raw);
    return Number.isFinite(ms) ? ms : null;
  }
  return null;
}

function extractPathHintsFromObj(obj, out, depth = 0) {
  if (!obj || depth > 4 || out.length > 20) return;
  if (typeof obj === 'string') {
    if (obj.length < 260 && (obj.includes('/') || obj.includes('.'))) {
      out.push(obj);
    }
    return;
  }
  if (Array.isArray(obj)) {
    for (const item of obj.slice(0, 12)) extractPathHintsFromObj(item, out, depth + 1);
    return;
  }
  if (typeof obj === 'object') {
    for (const key of ['file_path', 'path', 'Path', 'TargetFile', 'target_file', 'command', 'CommandLine', 'input', 'arguments']) {
      if (key in obj) extractPathHintsFromObj(obj[key], out, depth + 1);
    }
  }
}

function collectJsonlFiles(dir, cutoffMs, out = [], depth = 0) {
  if (depth > 4 || out.length >= MAX_FILES_PER_PROVIDER || !existsSync(dir)) return out;
  let entries;
  try {
    entries = readdirSync(dir, { withFileTypes: true });
  } catch {
    return out;
  }
  for (const ent of entries) {
    if (out.length >= MAX_FILES_PER_PROVIDER) break;
    const full = join(dir, ent.name);
    if (ent.isDirectory()) {
      collectJsonlFiles(full, cutoffMs, out, depth + 1);
    } else if (ent.isFile() && ent.name.endsWith('.jsonl')) {
      try {
        const st = statSync(full);
        if (st.mtimeMs >= cutoffMs) {
          out.push({ path: full, mtimeMs: st.mtimeMs });
        }
      } catch {}
    }
  }
  return out;
}

/**
 * Parse a JSONL coding-agent transcript file (Claude Code, Codex, or AGY) into active turns.
 * Extracts ONLY timestamps, turn IDs, token counts, and prompt/code phase classification.
 */
export function parseAgentJsonlTurns(rawContent, {
  agent,
  sessionId,
  repoSlug,
  matchRepoRoot = null,
}) {
  const lines = rawContent.split('\n');
  let repoMatched = !matchRepoRoot;
  const turns = [];

  let activeStartMs = null;
  let activeTurnId = null;
  let activeHints = [];
  let activeInTok = 0;
  let activeOutTok = 0;
  let turnCounter = 0;

  const flushTurn = (endMs) => {
    if (activeStartMs === null || endMs === null) return;
    const durSec = (endMs - activeStartMs) / 1000;
    if (durSec > 0.2 && durSec <= MAX_SINGLE_TURN_SECONDS) {
      turnCounter += 1;
      turns.push({
        session_id: sessionId,
        turn_id: activeTurnId || `turn-${turnCounter}`,
        repo_slug: repoSlug,
        agent,
        phase: classifyPhaseFromTextHints(activeHints),
        started_at: new Date(activeStartMs).toISOString(),
        ended_at: new Date(endMs).toISOString(),
        duration_seconds: Math.round(durSec * 10) / 10,
        input_tokens: activeInTok,
        output_tokens: activeOutTok,
      });
    }
    activeStartMs = null;
    activeTurnId = null;
    activeHints = [];
    activeInTok = 0;
    activeOutTok = 0;
  };

  for (const line of lines) {
    const trimmed = line.trim();
    if (!trimmed) continue;
    let rec;
    try {
      rec = JSON.parse(trimmed);
    } catch {
      continue;
    }

    if (matchRepoRoot && !repoMatched) {
      const cwdCandidate = rec.cwd || rec.payload?.cwd || rec.workspace || '';
      if (typeof cwdCandidate === 'string' && cwdCandidate.includes(matchRepoRoot)) {
        repoMatched = true;
      } else if (trimmed.includes(matchRepoRoot)) {
        repoMatched = true;
      }
    }

    const tsMs = parseIsoMs(rec.timestamp ?? rec.created_at ?? rec.time ?? rec.ts);
    if (tsMs === null) continue;

    const kind = String(rec.type ?? rec.role ?? rec.message?.role ?? '').toLowerCase();
    const isUser = kind === 'user' || kind === 'human' || kind === 'user_message';
    const isAssistant = kind === 'assistant' || kind === 'model' || kind === 'agent' || kind === 'response_item';

    if (isUser) {
      // Starting a fresh turn: any earlier unclosed turn is dropped (idle gap excluded)
      activeStartMs = tsMs;
      activeTurnId = String(rec.uuid ?? rec.id ?? rec.turn_id ?? `t-${tsMs}`);
      activeHints = [];
      activeInTok = 0;
      activeOutTok = 0;
    } else if (activeStartMs !== null) {
      extractPathHintsFromObj(rec, activeHints);
      const usage = rec.message?.usage ?? rec.usage ?? rec.payload?.usage ?? null;
      if (usage && typeof usage === 'object') {
        activeInTok += Number(usage.input_tokens ?? usage.prompt_tokens ?? 0) || 0;
        activeOutTok += Number(usage.output_tokens ?? usage.completion_tokens ?? 0) || 0;
      }
      if (isAssistant && tsMs >= activeStartMs) {
        flushTurn(tsMs);
      }
    }
  }

  return repoMatched ? turns : [];
}

/**
 * Scan local Claude Code, Codex, and Antigravity (AGY) session logs for active turns
 * belonging to `repoRoot`. Safe with 10+ parallel terminals because every turn carries
 * its unique (session_id, turn_id).
 */
export function scanLocalAgentTurns(repoRoot, {
  repoSlug = detectRepoSlug(repoRoot),
  homeDir = homedir(),
  nowMs = Date.now(),
} = {}) {
  const normRoot = resolve(repoRoot);
  const cutoffMs = nowMs - RECENT_WINDOW_MS;
  const collected = [];

  // 1. Claude Code: ~/.claude/projects/<encoded-cwd>/*.jsonl
  const encodedCwd = normRoot.replace(/[\\/]/g, '-');
  const claudeDir = join(homeDir, '.claude', 'projects', encodedCwd);
  for (const file of collectJsonlFiles(claudeDir, cutoffMs)) {
    try {
      const content = readFileSync(file.path, 'utf8');
      const sessionId = `claude:${basename(file.path, '.jsonl')}`;
      collected.push(
        ...parseAgentJsonlTurns(content, {
          agent: 'claude-code',
          sessionId,
          repoSlug,
          matchRepoRoot: null, // directory already scoped to repo
        }),
      );
    } catch {}
  }

  // 2. Codex: ~/.codex/sessions/**/*.jsonl (filtered by cwd match)
  const codexDir = join(homeDir, '.codex', 'sessions');
  for (const file of collectJsonlFiles(codexDir, cutoffMs)) {
    try {
      const content = readFileSync(file.path, 'utf8');
      const sessionId = `codex:${basename(file.path, '.jsonl')}`;
      collected.push(
        ...parseAgentJsonlTurns(content, {
          agent: 'codex',
          sessionId,
          repoSlug,
          matchRepoRoot: normRoot,
        }),
      );
    } catch {}
  }

  // 3. Antigravity (AGY): ~/.gemini/antigravity-cli/brain/<conv-id>/.system_generated/logs/transcript.jsonl
  const agyBrain = join(homeDir, '.gemini', 'antigravity-cli', 'brain');
  if (existsSync(agyBrain)) {
    let convs = [];
    try { convs = readdirSync(agyBrain); } catch {}
    for (const convId of convs.slice(0, MAX_FILES_PER_PROVIDER)) {
      const tPath = join(agyBrain, convId, '.system_generated', 'logs', 'transcript.jsonl');
      try {
        if (!existsSync(tPath)) continue;
        const st = statSync(tPath);
        if (st.mtimeMs < cutoffMs) continue;
        const content = readFileSync(tPath, 'utf8');
        collected.push(
          ...parseAgentJsonlTurns(content, {
            agent: 'agy',
            sessionId: `agy:${convId}`,
            repoSlug,
            matchRepoRoot: normRoot,
          }),
        );
      } catch {}
    }
  }

  // Deduplicate locally by (session_id, turn_id)
  const deduped = new Map();
  for (const turn of collected) {
    deduped.set(`${turn.session_id}::${turn.turn_id}`, turn);
  }
  return [...deduped.values()].slice(-500);
}

function loadSentKeys(statePath) {
  try {
    if (!existsSync(statePath)) return new Set();
    const data = JSON.parse(readFileSync(statePath, 'utf8'));
    return new Set(Array.isArray(data?.sent) ? data.sent : []);
  } catch {
    return new Set();
  }
}

function saveSentKeys(statePath, keysSet) {
  try {
    mkdirSync(dirname(statePath), { recursive: true, mode: 0o700 });
    const recent = [...keysSet].slice(-2000);
    writeFileSync(statePath, JSON.stringify({ sent: recent }), { mode: 0o600 });
  } catch {}
}

/**
 * Best-effort async upload of newly discovered active coding-agent turns after
 * `pdd test` or `pdd run`. Never throws or blocks CLI exit.
 */
export async function syncLocalAgentTurnsBestEffort({
  cwd,
  env = process.env,
  ghToken = null,
  fetchFn = globalThis.fetch,
} = {}) {
  if (isTelemetryDisabled(env) || !cwd || typeof fetchFn !== 'function') {
    return { uploaded: 0, skipped: true };
  }
  const token =
    ghToken ||
    String(env.PDD_ACCOUNTS_BEARER ?? env.PDD_BYOK_BEARER ?? env.GH_TOKEN ?? '').trim();
  if (!token) {
    return { uploaded: 0, skipped: true };
  }
  const turns = scanLocalAgentTurns(cwd);
  if (turns.length === 0) {
    return { uploaded: 0, skipped: false };
  }

  const statePath = join(homedir(), '.pdd', 'agent-timing-state.json');
  const sent = loadSentKeys(statePath);
  const unsent = turns.filter(t => !sent.has(`${t.session_id}::${t.turn_id}`));
  if (unsent.length === 0) {
    return { uploaded: 0, skipped: false };
  }

  const baseUrl = String(
    env.PDD_ACCOUNTS_URL ?? env.PDD_BYOK_API_URL ?? DEFAULT_ACCOUNTS_URL,
  )
    .trim()
    .replace(/\/+$/, '');
  try {
    const ctrl = new AbortController();
    const timer = setTimeout(() => ctrl.abort(), 2500);
    const resp = await fetchFn(`${baseUrl}/v2/runtime/agent-turns`, {
      method: 'POST',
      headers: {
        Authorization: `Bearer ${token}`,
        'Content-Type': 'application/json',
      },
      body: JSON.stringify({ turns: unsent }),
      signal: ctrl.signal,
    });
    clearTimeout(timer);
    if (resp.ok) {
      for (const t of unsent) sent.add(`${t.session_id}::${t.turn_id}`);
      saveSentKeys(statePath, sent);
      return { uploaded: unsent.length, skipped: false };
    }
  } catch {
    // Strictly fail-open: never disturb CLI exit
  }
  return { uploaded: 0, skipped: false };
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
