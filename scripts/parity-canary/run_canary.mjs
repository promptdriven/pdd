#!/usr/bin/env node
/**
 * Daily Automated Stock vs `pdd-*` Parity Canary Harness.
 *
 * Runs all 6 parity assertions across `claude`, `codex`, and `agy` inside isolated
 * temporary `$HOME` & `PDD_STATE_DIR` sandboxes behind a local transparent recording proxy.
 * NEVER touches personal `~/.claude`, `~/.codex`, or `~/.gemini`, and NEVER prints secrets.
 */

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import http from 'node:http';
import { execFileSync, spawn, spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { DatabaseSync } from 'node:sqlite';

import { evaluate_parity_canary, render_canary_report, redact_secrets } from './evaluator.mjs';
import { startRecordingProxy } from './proxy.mjs';
import { startMockCloud, createMockBinaries } from './mock_cloud.mjs';

const USAGE = `Usage: node scripts/parity-canary/run_canary.mjs [options]

Options:
  --pdd-bin <path>          Path to pdd binary to verify (or pass --mock-pdd)
  --mock-pdd                Use bundled mock pdd wrapper for standalone self-test
  --cloud-url <url>         Cloud Accounts URL (local FastAPI http://127.0.0.1:<port> or live https://...)
                            Omit to boot the built-in loopback mock PDD Cloud automatically.
  --mode <auto|mock|local|live>
                            Execution mode (default: auto)
  --use-real-clis           Run real installed claude/codex/agy binaries instead of sandbox mock CLIs
  --use-mock-clis           Force sandbox mock claude/codex/agy binaries even with --cloud-url
  --stock-claude-bin <path> Explicit claude binary path
  --stock-codex-bin <path>  Explicit codex binary path
  --stock-agy-bin <path>    Explicit agy binary path
  --idle-seconds <N>        Idle CPU sampling window in seconds (default: 6, minimum: 5)
  --out-json <path>         Write redacted JSON canary report to path
  --out-md <path>           Write redacted Markdown diff report to path
  --baseline-json <path>    Optional previous JSON report for Baseline Diff section
  --proxy-log <path>        Optional path to save sanitized proxy JSONL trace
  --run-label <label>       Run label embedded in reports (default: parity-canary)
  --token-env <NAME>        Env var containing PDD auth token (default: PDD_ACCOUNTS_TOKEN)
  --fault <name>            Inject fault in mock mode (repeatable, for regression self-tests)
  --keep-sandbox            Keep temporary sandbox directory on exit for debugging
  -h, --help                Show this help text
`;

export function parseArgs(argv) {
  const opts = {
    pddBin: null,
    mockPdd: false,
    cloudUrl: null,
    mode: 'auto',
    useRealClis: false,
    useMockClis: false,
    stockClaudeBin: null,
    stockCodexBin: null,
    stockAgyBin: null,
    idleSeconds: 6,
    outJson: null,
    outMd: null,
    baselineJson: null,
    proxyLog: null,
    runLabel: 'parity-canary',
    tokenEnv: 'PDD_ACCOUNTS_TOKEN',
    faults: [],
    keepSandbox: false,
    help: false,
  };

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    const next = () => {
      if (i + 1 >= argv.length) throw new Error(`Missing value for ${arg}`);
      return argv[++i];
    };
    switch (arg) {
      case '-h':
      case '--help':
        opts.help = true;
        break;
      case '--pdd-bin':
        opts.pddBin = next();
        break;
      case '--mock-pdd':
        opts.mockPdd = true;
        break;
      case '--cloud-url':
        opts.cloudUrl = next();
        break;
      case '--mode':
        opts.mode = next();
        break;
      case '--use-real-clis':
        opts.useRealClis = true;
        break;
      case '--use-mock-clis':
        opts.useMockClis = true;
        break;
      case '--stock-claude-bin':
        opts.stockClaudeBin = next();
        break;
      case '--stock-codex-bin':
        opts.stockCodexBin = next();
        break;
      case '--stock-agy-bin':
        opts.stockAgyBin = next();
        break;
      case '--idle-seconds':
        opts.idleSeconds = Number(next());
        break;
      case '--out-json':
        opts.outJson = next();
        break;
      case '--out-md':
        opts.outMd = next();
        break;
      case '--baseline-json':
        opts.baselineJson = next();
        break;
      case '--proxy-log':
        opts.proxyLog = next();
        break;
      case '--run-label':
        opts.runLabel = next();
        break;
      case '--token-env':
        opts.tokenEnv = next();
        break;
      case '--fault':
        opts.faults.push(next());
        break;
      case '--keep-sandbox':
        opts.keepSandbox = true;
        break;
      default:
        throw new Error(`Unknown option: ${arg}`);
    }
  }

  if (!['auto', 'mock', 'local', 'live'].includes(opts.mode)) {
    throw new Error(`Invalid --mode "${opts.mode}" (expected auto|mock|local|live)`);
  }
  if (!Number.isFinite(opts.idleSeconds) || opts.idleSeconds <= 0) {
    throw new Error(`Invalid --idle-seconds "${opts.idleSeconds}"`);
  }
  return opts;
}

/**
 * Strictly read-only snapshot of personal ~/.claude, ~/.codex, ~/.gemini top-level metadata
 * so the canary can prove personal HOME directories were NEVER mutated.
 */
function snapshotPersonalHome(realHome) {
  const dirs = ['.claude', '.codex', '.gemini'];
  const snap = {};
  for (const rel of dirs) {
    const full = path.join(realHome, rel);
    try {
      const st = fs.lstatSync(full);
      const entries = st.isDirectory() ? fs.readdirSync(full).sort() : [];
      snap[rel] = { exists: true, mtimeMs: Math.floor(st.mtimeMs), entryCount: entries.length };
    } catch {
      snap[rel] = { exists: false };
    }
  }
  return snap;
}

function personalHomeMutated(before, after) {
  for (const key of Object.keys(before)) {
    const a = before[key];
    const b = after[key];
    if (a.exists !== b.exists) return true;
    if (a.exists && a.entryCount !== b.entryCount) return true;
  }
  return false;
}

function parsePsTimeToMs(raw) {
  const text = String(raw || '').trim();
  if (!text) return null;
  // Formats: "0:00.01", "12:34.56", "1:02:03", "2-01:02:03"
  let days = 0;
  let rest = text;
  const dashIdx = rest.indexOf('-');
  if (dashIdx !== -1) {
    days = Number(rest.slice(0, dashIdx)) || 0;
    rest = rest.slice(dashIdx + 1);
  }
  const parts = rest.split(':');
  let hours = 0;
  let mins = 0;
  let secs = 0;
  if (parts.length === 3) {
    hours = Number(parts[0]) || 0;
    mins = Number(parts[1]) || 0;
    secs = Number(parts[2]) || 0;
  } else if (parts.length === 2) {
    mins = Number(parts[0]) || 0;
    secs = Number(parts[1]) || 0;
  } else {
    secs = Number(parts[0]) || 0;
  }
  return Math.round((((days * 24 + hours) * 60 + mins) * 60 + secs) * 1000);
}

function sampleProcessCpuMs(pid) {
  if (process.platform === 'linux') {
    try {
      const stat = fs.readFileSync(`/proc/${pid}/stat`, 'utf8');
      const closeParen = stat.lastIndexOf(')');
      if (closeParen !== -1) {
        const fields = stat.slice(closeParen + 2).trim().split(/\s+/);
        const utime = Number(fields[11] || 0);
        const stime = Number(fields[12] || 0);
        // Linux USER_HZ is 100 ticks/sec => 10 ms/tick
        return (utime + stime) * 10;
      }
    } catch {
      return null;
    }
  }
  try {
    const out = execFileSync('ps', ['-p', String(pid), '-o', 'time='], {
      encoding: 'utf8',
      stdio: ['ignore', 'pipe', 'ignore'],
    });
    return parsePsTimeToMs(out);
  } catch {
    return null;
  }
}

function runProcess(cmd, args, { env, cwd, timeoutMs = 30000 } = {}) {
  return new Promise((resolve) => {
    const started = performance.now();
    const child = spawn(cmd, args, {
      env,
      cwd,
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    const outChunks = [];
    const errChunks = [];
    let timedOut = false;

    child.stdout.on('data', (c) => outChunks.push(c));
    child.stderr.on('data', (c) => errChunks.push(c));

    const timer = setTimeout(() => {
      timedOut = true;
      try {
        child.kill('SIGTERM');
      } catch {}
      setTimeout(() => {
        try {
          child.kill('SIGKILL');
        } catch {}
      }, 1000).unref();
    }, timeoutMs);

    child.once('error', (err) => {
      clearTimeout(timer);
      resolve({
        exit_code: 1,
        stdout: Buffer.concat(outChunks).toString('utf8'),
        stderr: Buffer.concat(errChunks).toString('utf8'),
        duration_ms: Math.round(performance.now() - started),
        error: err.message,
      });
    });

    child.once('close', (code) => {
      clearTimeout(timer);
      resolve({
        exit_code: timedOut ? 124 : typeof code === 'number' ? code : 1,
        stdout: Buffer.concat(outChunks).toString('utf8'),
        stderr: Buffer.concat(errChunks).toString('utf8'),
        duration_ms: Math.round(performance.now() - started),
        error: timedOut ? 'timeout' : null,
      });
    });
  });
}

function tryParseJsonOutput(text) {
  const trimmed = String(text || '').trim();
  if (!trimmed) return null;
  try {
    return JSON.parse(trimmed);
  } catch {
    // Try last non-empty JSON line (some CLIs emit progress lines before JSON).
    const lines = trimmed.split(/\r?\n/).reverse();
    for (const line of lines) {
      const t = line.trim();
      if (t.startsWith('{') && t.endsWith('}')) {
        try {
          return JSON.parse(t);
        } catch {}
      }
    }
    return null;
  }
}

function extractModelFromRealClaudeOutput(parsed, rawText) {
  if (parsed && typeof parsed === 'object') {
    if (typeof parsed.default_model === 'string') {
      return {
        default_model: parsed.default_model,
        models: Array.isArray(parsed.models) ? parsed.models : [parsed.default_model],
        latest_model: parsed.latest_model || parsed.default_model,
        paid_tier: Boolean(parsed.paid_tier),
        rate_limit_tier: parsed.rate_limit_tier ?? null,
      };
    }
    if (parsed.modelUsage && typeof parsed.modelUsage === 'object') {
      const ids = Object.keys(parsed.modelUsage);
      if (ids.length > 0) {
        return {
          default_model: ids[0],
          models: ids,
          latest_model: ids[0],
          paid_tier: true,
          rate_limit_tier: null,
        };
      }
    }
    if (typeof parsed.model === 'string') {
      return {
        default_model: parsed.model,
        models: [parsed.model],
        latest_model: parsed.model,
        paid_tier: true,
        rate_limit_tier: null,
      };
    }
  }
  const m = String(rawText || '').match(/(claude-(?:opus|sonnet|haiku)-[0-9-]+|(?:Opus|Sonnet|Haiku)\s+[0-9.]+)/i);
  if (m) {
    return {
      default_model: m[1],
      models: [m[1]],
      latest_model: m[1],
      paid_tier: true,
      rate_limit_tier: null,
    };
  }
  return {
    default_model: '',
    models: [],
    latest_model: '',
    paid_tier: false,
    rate_limit_tier: null,
  };
}

function sendHttpProbe(method, targetUrl, headers = {}, body = null) {
  return new Promise((resolve) => {
    const u = new URL(targetUrl);
    const bodyStr = body ? JSON.stringify(body) : null;
    const reqHeaders = { ...headers };
    if (bodyStr) {
      reqHeaders['Content-Type'] = 'application/json';
      reqHeaders['Content-Length'] = String(Buffer.byteLength(bodyStr));
    }
    const req = http.request(
      {
        hostname: u.hostname,
        port: u.port,
        path: u.pathname + u.search,
        method,
        headers: reqHeaders,
        timeout: 10000,
      },
      (res) => {
        res.resume();
        res.on('end', () => resolve({ status: res.statusCode || 0 }));
      }
    );
    req.on('error', () => resolve({ status: 0 }));
    req.on('timeout', () => {
      req.destroy();
      resolve({ status: 0 });
    });
    if (bodyStr) req.write(bodyStr);
    req.end();
  });
}

function sampleProcessTreeWrapperCpuMs(rootPid) {
  // Measure rootPid PLUS any direct wrapper child whose command is `pdd` (handles npm `node` launcher shims!).
  const pids = new Set([rootPid]);
  try {
    const table = execFileSync('ps', ['-axo', 'pid=,ppid=,comm='], {
      encoding: 'utf8',
      stdio: ['ignore', 'pipe', 'ignore'],
    });
    for (const line of table.split(/\r?\n/)) {
      const m = line.trim().match(/^(\d+)\s+(\d+)\s+(.+)$/);
      if (!m) continue;
      const pid = Number(m[1]);
      const ppid = Number(m[2]);
      const comm = path.basename(m[3].trim());
      if (ppid === rootPid && (comm === 'pdd' || comm.startsWith('pdd-'))) {
        pids.add(pid);
      }
    }
  } catch {
    // Fallback to rootPid only.
  }

  let totalMs = 0;
  let sawAny = false;
  for (const pid of pids) {
    const ms = sampleProcessCpuMs(pid);
    if (ms !== null) {
      totalMs += ms;
      sawAny = true;
    }
  }
  return sawAny ? totalMs : null;
}

async function measureIdleWrapperCpu({ pddBin, cli, env, cwd, windowMs, useMockClis }) {
  // Spawn pdd <cli> so the wrapper sits completely idle across windowMs and then exits cleanly.
  const childArgs = useMockClis ? [cli, '--idle-probe', String(windowMs + 1400)] : [cli];
  const child = spawn(pddBin, childArgs, {
    env,
    cwd,
    stdio: useMockClis ? 'ignore' : ['pipe', 'ignore', 'ignore'],
  });
  try {
    // Allow startup (lease acquire / proxy boot) to settle before measuring pure idle CPU.
    await new Promise((r) => setTimeout(r, 800));
    const cpuBefore = sampleProcessTreeWrapperCpuMs(child.pid);
    const t0 = performance.now();
    await new Promise((r) => setTimeout(r, windowMs));
    const elapsedMs = Math.round(performance.now() - t0);
    const cpuAfter = sampleProcessTreeWrapperCpuMs(child.pid);

    let cpuPercent = 0;
    if (cpuBefore !== null && cpuAfter !== null && elapsedMs > 0) {
      const deltaCpuMs = Math.max(0, cpuAfter - cpuBefore);
      cpuPercent = Math.round((deltaCpuMs / elapsedMs) * 100 * 1000) / 1000;
    } else {
      cpuPercent = 100;
    }
    return { cli, window_ms: elapsedMs, cpu_percent: cpuPercent };
  } finally {
    if (!useMockClis) {
      try {
        child.stdin?.end();
      } catch {}
      try {
        child.kill('SIGTERM');
      } catch {}
    }
    await new Promise((resolve) => {
      if (child.exitCode !== null) {
        resolve();
        return;
      }
      const gracefulTimer = setTimeout(() => {
        try {
          child.kill('SIGTERM');
        } catch {}
      }, 2500);
      const killTimer = setTimeout(() => {
        try {
          child.kill('SIGKILL');
        } catch {}
        resolve();
      }, 4500);
      child.once('exit', () => {
        clearTimeout(gracefulTimer);
        clearTimeout(killTimer);
        resolve();
      });
    });
  }
}

function inspectSandboxHygiene(sandboxHome, sandboxStateDir) {
  let broken_rollout_paths = 0;
  let split_brain_lock_files = 0;
  let leftover_claude_settings_files = 0;
  let leaked_pane_dirs = 0;

  // 1. Check state_5.sqlite rollout_path resolution
  const stateDbPath = path.join(sandboxHome, '.codex', 'state_5.sqlite');
  if (fs.existsSync(stateDbPath)) {
    try {
      const db = new DatabaseSync(stateDbPath, { readOnly: true });
      const tables = db
        .prepare("SELECT name FROM sqlite_master WHERE type='table'")
        .all()
        .map((r) => r.name);
      for (const table of tables) {
        const cols = db.prepare(`PRAGMA table_info("${table.replaceAll('"', '')}")`).all();
        if (cols.some((c) => c.name === 'rollout_path')) {
          const rows = db
            .prepare(`SELECT rollout_path FROM "${table.replaceAll('"', '')}" WHERE rollout_path IS NOT NULL`)
            .all();
          for (const row of rows) {
            const p = String(row.rollout_path || '').trim();
            if (p && !fs.existsSync(p)) {
              broken_rollout_paths += 1;
            }
          }
        }
      }
      db.close();
    } catch {
      broken_rollout_paths += 1;
    }
  }

  // 2. Check split-brain lock files inside codex-runtime/pdd-codex-*
  const codexRt = path.join(sandboxStateDir, 'codex-runtime');
  if (fs.existsSync(codexRt)) {
    for (const entry of fs.readdirSync(codexRt)) {
      const full = path.join(codexRt, entry);
      if (entry.startsWith('pane-')) {
        leaked_pane_dirs += 1;
      }
      if (entry.startsWith('pdd-codex-pin-')) {
        // Stable pinned slots may intentionally preserve a sessions symlink, but must NEVER
        // leave auth.json or lease.json behind after clean exit.
        if (
          fs.existsSync(path.join(full, 'auth.json')) ||
          fs.existsSync(path.join(full, 'lease.json'))
        ) {
          leaked_pane_dirs += 1;
        }
      }
      if (entry.startsWith('pdd-codex-') && !entry.startsWith('pdd-codex-pin-')) {
        for (const lockName of ['session_index.jsonl.lock', 'slash_command_usage.lock', 'mcp-oauth-locks']) {
          const rtLock = path.join(full, lockName);
          const homeLock = path.join(sandboxHome, '.codex', lockName);
          if (fs.existsSync(homeLock) && fs.existsSync(rtLock)) {
            const st = fs.lstatSync(rtLock);
            if (!st.isSymbolicLink()) {
              split_brain_lock_files += 1;
            }
          }
        }
      }
    }
  }

  // 3. Check leftover 0600 Claude settings-*.json files
  const claudeRt = path.join(sandboxStateDir, 'claude-runtime');
  const walkFiles = (dir) => {
    if (!fs.existsSync(dir)) return;
    for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) {
        walkFiles(full);
      } else if (/^settings-.*\.json$/.test(ent.name)) {
        leftover_claude_settings_files += 1;
      }
    }
  };
  walkFiles(claudeRt);

  // 4. Check leaked AGY s-* runtime dirs after clean exit
  const agyRt = path.join(sandboxStateDir, 'agy-rt');
  if (fs.existsSync(agyRt)) {
    for (const ent of fs.readdirSync(agyRt)) {
      if (ent.startsWith('s-')) {
        leaked_pane_dirs += 1;
      }
    }
  }

  return {
    broken_rollout_paths,
    split_brain_lock_files,
    leftover_claude_settings_files,
    leaked_pane_dirs,
  };
}

export function parseAccountsEntries(listJson, listText) {
  const accountsArr = Array.isArray(listJson?.accounts)
    ? listJson.accounts
    : Array.isArray(listJson)
      ? listJson
      : null;

  if (accountsArr) {
    return accountsArr
      .filter((a) => a && typeof a === 'object' && typeof a.label === 'string')
      .map((a) => {
        let liveSessions = 0;
        if (typeof a.live_sessions === 'number' && Number.isFinite(a.live_sessions)) {
          liveSessions = a.live_sessions;
        } else if (typeof a.active_sessions === 'number' && Number.isFinite(a.active_sessions)) {
          liveSessions = a.active_sessions;
        } else if (Array.isArray(a.active_sessions)) {
          liveSessions = a.active_sessions.length;
        } else if (Array.isArray(a.active_pids)) {
          liveSessions = a.active_pids.length;
        } else if (a.active === true) {
          liveSessions = 1;
        }
        const isActive =
          a.active === true ||
          a.selection_state === 'active' ||
          liveSessions > 0;
        const isDefault =
          a.default === true ||
          a.is_default === true ||
          a.selection_state === 'default' ||
          a.selected === true;
        return {
          label: a.label,
          active: isActive,
          default: isDefault,
          live_sessions: liveSessions,
        };
      });
  }

  // Fallback text table parsing
  const entries = [];
  for (const line of String(listText || '').split(/\r?\n/)) {
    const trimmed = line.trim();
    if (!trimmed) continue;
    const tokens = trimmed.split(/\s+/);
    const label = tokens[0];
    if (!label || label.startsWith('─') || label.toLowerCase() === 'label') continue;
    const activeMatch = trimmed.match(/active\s*(?:\((\d+)\))?/i);
    const isActive = Boolean(activeMatch);
    const liveSessions = activeMatch ? Number(activeMatch[1] || 1) : 0;
    const isDefault = /\bdefault\b/i.test(trimmed);
    entries.push({ label, active: isActive, default: isDefault, live_sessions: liveSessions });
  }
  return entries;
}

export function parseWhoamiSeat(whoamiJson, whoamiText) {
  if (whoamiJson && typeof whoamiJson === 'object') {
    if (whoamiJson.current_pane && typeof whoamiJson.current_pane === 'object') {
      const paneSeat = whoamiJson.current_pane.seat || whoamiJson.current_pane.label;
      if (typeof paneSeat === 'string' && paneSeat.trim()) {
        return paneSeat.trim();
      }
    }
    if (Array.isArray(whoamiJson.live_sessions) && whoamiJson.live_sessions.length > 0) {
      const liveLabel = whoamiJson.live_sessions[0]?.label || whoamiJson.live_sessions[0]?.seat;
      if (typeof liveLabel === 'string' && liveLabel.trim()) {
        return liveLabel.trim();
      }
    }
    for (const key of ['seat', 'label', 'active_seat']) {
      if (typeof whoamiJson[key] === 'string' && whoamiJson[key].trim()) {
        return whoamiJson[key].trim();
      }
    }
    if (Array.isArray(whoamiJson.sessions) && whoamiJson.sessions[0]?.label) {
      return String(whoamiJson.sessions[0].label).trim();
    }
  }
  const nonEmptyLines = String(whoamiText || '')
    .split(/\r?\n/)
    .map((l) => l.trim())
    .filter(Boolean);
  if (nonEmptyLines.length === 0) return null;
  // Prefer a live session row formatted as "<provider>  <seat-label>  ..." (e.g. `codex  cx-active  ● active (...)`).
  for (const line of nonEmptyLines) {
    const provMatch = line.match(/^(?:codex|claude|agy|antigravity)\s+(\S+)/i);
    if (provMatch && provMatch[1]) {
      return provMatch[1].replace(/^"|"$/g, '').trim();
    }
  }
  const firstLine = nonEmptyLines[0];
  const quoted = firstLine.match(/"([^"]+)"/);
  if (quoted) return quoted[1].trim();
  return firstLine.split(/\s+/)[0].trim();
}

function resolvePddToken(opts, mode) {
  const fromEnv = process.env[opts.tokenEnv];
  if (fromEnv && fromEnv.trim()) return fromEnv.trim();
  if (mode === 'live') {
    const gh = spawnSync('gh', ['auth', 'token'], { encoding: 'utf8', timeout: 10000 });
    if (gh.status === 0 && gh.stdout.trim()) {
      return gh.stdout.trim();
    }
    throw new Error(`Live mode requires ${opts.tokenEnv} or authenticated \`gh auth token\`.`);
  }
  return 'pdd_canary_sandbox_token';
}

function seedRealisticSandboxState(sandboxHome, sandboxStateDir) {
  fs.mkdirSync(path.join(sandboxHome, '.claude'), { recursive: true });
  fs.mkdirSync(path.join(sandboxHome, '.codex'), { recursive: true });
  const agyCacheDir = path.join(sandboxHome, '.gemini', 'antigravity-cli', 'cache');
  fs.mkdirSync(agyCacheDir, { recursive: true });

  // Seed realistic ~385 KB last_conversations.json (exact Map<workspace, uuid> shape read by agy.rs)
  // so Check 3 empirically catches the pdd agy 100ms JSON-parse CPU burn bug on unpatched builds!
  const entries = {};
  for (let i = 0; i < 3200; i++) {
    entries[`/tmp/canary-workspace-project-path-segment/repo-number-${String(i).padStart(5, '0')}`] =
      `019d0000-0000-7000-8000-${String(i).padStart(12, '0')}`;
  }
  fs.writeFileSync(path.join(agyCacheDir, 'last_conversations.json'), JSON.stringify(entries));

  // Pre-seed lock files in ~/.codex so Check 4 verifies pdd codex symlinks rather than split-braining!
  fs.writeFileSync(path.join(sandboxHome, '.codex', 'session_index.jsonl.lock'), '');
  fs.writeFileSync(path.join(sandboxHome, '.codex', 'slash_command_usage.lock'), '');
  fs.mkdirSync(path.join(sandboxHome, '.codex', 'mcp-oauth-locks'), { recursive: true });

  fs.mkdirSync(sandboxStateDir, { recursive: true });
}

export async function runCanary(opts) {
  const mode =
    opts.mode !== 'auto'
      ? opts.mode
      : !opts.cloudUrl
        ? 'mock'
        : /^https:\/\//i.test(opts.cloudUrl)
          ? 'live'
          : 'local';

  const faults = new Set(opts.faults || []);
  const realHome = os.homedir();
  const personalBefore = snapshotPersonalHome(realHome);

  const sandboxRoot = fs.mkdtempSync(path.join(os.tmpdir(), 'pdd-parity-canary-'));
  const sandboxHome = path.join(sandboxRoot, 'home');
  const sandboxStateDir = path.join(sandboxRoot, 'state', 'pdd');
  const sandboxWork = path.join(sandboxRoot, 'work');
  const sandboxBin = path.join(sandboxRoot, 'bin');
  fs.mkdirSync(sandboxWork, { recursive: true });
  seedRealisticSandboxState(sandboxHome, sandboxStateDir);

  let mockCloud = null;
  let proxy = null;

  try {
    const useMockClis = opts.useMockClis || (!opts.useRealClis && mode !== 'live');
    const mockBins = createMockBinaries(sandboxBin, { faults });

    const pddBin = opts.mockPdd
      ? mockBins.mockPddPath
      : opts.pddBin
        ? path.resolve(opts.pddBin)
        : null;
    if (!pddBin || !fs.existsSync(pddBin)) {
      throw new Error(
        `--pdd-bin is required and must point to an existing executable (or pass --mock-pdd). Got: ${pddBin || 'none'}`
      );
    }

    const claudeBin = opts.stockClaudeBin || (useMockClis ? mockBins.claudePath : 'claude');
    const codexBin = opts.stockCodexBin || (useMockClis ? mockBins.codexPath : 'codex');
    const agyBin = opts.stockAgyBin || (useMockClis ? mockBins.agyPath : 'agy');

    let upstreamUrl = opts.cloudUrl;
    if (!upstreamUrl) {
      mockCloud = await startMockCloud({ faults });
      upstreamUrl = mockCloud.origin;
    }

    proxy = await startRecordingProxy({
      upstreamUrl,
      logPath: opts.proxyLog || null,
      label: 'init',
      rewriteLeaseUrls: true,
    });

    const token = resolvePddToken(opts, mode);

    const baseEnv = {
      ...process.env,
      HOME: sandboxHome,
      XDG_STATE_HOME: path.join(sandboxRoot, 'state'),
      PDD_STATE_DIR: sandboxStateDir,
      PDD_NO_UPDATE_CHECK: '1',
      PDD_ACCOUNTS_URL: proxy.origin,
      PDD_ACCOUNTS_TOKEN: token,
      PDD_CLAUDE_BIN: claudeBin,
      PDD_CODEX_BIN: codexBin,
      PDD_AGY_BIN: agyBin,
    };
    // Strip any ambient provider, proxy, or parent-wrapper overrides so the sandbox is 100% hermetic
    // even when invoked from inside a live `pdd agy`, `pdd claude`, or `pdd codex` session.
    for (const k of [
      'ANTHROPIC_BASE_URL',
      'ANTHROPIC_API_KEY',
      'CLAUDE_CODE_OAUTH_TOKEN',
      'CLAUDE_CODE_API_BASE_URL',
      'CLAUDE_CODE_GB_BASE_URL',
      'CLAUDE_CODE_RATE_LIMIT_TIER',
      'CLAUDE_CONFIG_DIR',
      'OPENAI_API_KEY',
      'OPENAI_BASE_URL',
      'CODEX_HOME',
      'HTTPS_PROXY',
      'https_proxy',
      'HTTP_PROXY',
      'http_proxy',
      'ALL_PROXY',
      'all_proxy',
      'AGY_CA_CERT',
      'USER_INFO_OVERRIDE_URL',
      'JETSKI_OAUTH_TOKEN',
      'JETSKI_APP_DATA_DIR',
      'ANTIGRAVITY_APP_DATA_DIR',
      'GEMINI_HOME',
      'NODE_EXTRA_CA_CERTS',
      'PDD_ACTIVE_SEAT',
      'PDD_ACTIVE_ACCOUNT_OWNER',
      'PDD_CLAUDE_RUNTIME_ROOT',
      'PDD_CODEX_RUNTIME_ROOT',
      'PDD_AGY_DIRECT_UPSTREAM_URL',
      'PDD_CLOUD_URL',
      'PDD_TOKEN',
      'HERDR_ENV',
      'HERDR_PDD_WRAPPER',
    ]) {
      delete baseEnv[k];
    }

    // ------------------------------------------------------------------
    // CHECK 4b: Offline --version timing (< 150 ms median of 3) & 0 Cloud calls total
    // ------------------------------------------------------------------
    const offline_version = [];
    for (const cli of ['claude', 'codex', 'agy']) {
      proxy.resetRecords();
      proxy.setLabel(`${cli}-version`);
      const durations = [];
      let exitCode = 0;
      for (let attempt = 0; attempt < 3; attempt++) {
        const res = await runProcess(pddBin, [cli, '--version'], { env: baseEnv, cwd: sandboxWork });
        durations.push(res.duration_ms);
        if (res.exit_code !== 0 && exitCode === 0) exitCode = res.exit_code;
      }
      durations.sort((a, b) => a - b);
      offline_version.push({
        cli,
        duration_ms: durations[1],
        cloud_calls: proxy.getRecords().length,
        exit_code: exitCode,
      });
    }

    // Reset proxy trace before main startup + usage + prompt capture
    proxy.resetRecords();

    // ------------------------------------------------------------------
    // CHECK 1: Model & /model parity (Stock vs pdd-claude)
    // ------------------------------------------------------------------
    const stockClaudeRes = await runProcess(
      claudeBin,
      useMockClis ? ['-p', 'Say ok'] : ['-p', '--output-format', 'json', 'Say ok'],
      { env: baseEnv, cwd: sandboxWork }
    );
    const stockClaudeInfo = extractModelFromRealClaudeOutput(
      tryParseJsonOutput(stockClaudeRes.stdout),
      stockClaudeRes.stdout
    );

    proxy.setLabel('claude');
    const wrappedClaudeRes = await runProcess(
      pddBin,
      useMockClis ? ['claude', '-p', 'Say ok'] : ['claude', '-p', '--output-format', 'json', 'Say ok'],
      { env: baseEnv, cwd: sandboxWork }
    );
    const wrappedClaudeInfo = extractModelFromRealClaudeOutput(
      tryParseJsonOutput(wrappedClaudeRes.stdout),
      wrappedClaudeRes.stdout
    );
    const claudeLeaseMeta = [...proxy.getLeaseSnapshots()]
      .reverse()
      .find((s) => s.provider === 'claude');
    const leaseRateLimitTier =
      claudeLeaseMeta && claudeLeaseMeta.rate_limit_tier !== undefined
        ? claudeLeaseMeta.rate_limit_tier
        : wrappedClaudeInfo.rate_limit_tier;

    // ------------------------------------------------------------------
    // Run wrapped codex & agy tiny prompts through proxy for Check 2, 4, 5
    // ------------------------------------------------------------------
    proxy.setLabel('codex');
    await runProcess(
      pddBin,
      useMockClis ? ['codex', 'exec', 'Say ok'] : ['codex', 'exec', 'Say ok'],
      { env: baseEnv, cwd: sandboxWork }
    );

    proxy.setLabel('agy');
    await runProcess(
      pddBin,
      useMockClis ? ['agy', '-p', 'Say ok'] : ['agy', '-p', 'Say ok'],
      { env: baseEnv, cwd: sandboxWork }
    );

    // ------------------------------------------------------------------
    // CHECK 6: `pdd accounts` active vs default + `pdd accounts whoami`
    // In mock mode with real pdd, save `cx-default` as default and launch `cx-active` live
    // so active vs default distinction is exercised empirically.
    // ------------------------------------------------------------------
    proxy.setLabel('accounts');
    if (!opts.mockPdd && mode === 'mock') {
      await runProcess(pddBin, ['accounts', 'use', 'cx-default'], { env: baseEnv, cwd: sandboxWork });
    }
    const holderArgs = useMockClis
      ? !opts.mockPdd && mode === 'mock'
        ? ['codex', '--account', 'cx-active', '--idle-probe', '3500']
        : ['codex', '--idle-probe', '2500']
      : ['codex'];
    const liveHolder = spawn(pddBin, holderArgs, {
      env: baseEnv,
      cwd: sandboxWork,
      stdio: useMockClis ? 'ignore' : ['pipe', 'ignore', 'ignore'],
    });
    let accountsVisibility;
    try {
      await new Promise((r) => setTimeout(r, 700));
      const listJsonRes = await runProcess(pddBin, ['accounts', '--json'], { env: baseEnv, cwd: sandboxWork });
      const listTextRes = await runProcess(pddBin, ['accounts'], { env: baseEnv, cwd: sandboxWork });
      const whoamiJsonRes = await runProcess(pddBin, ['accounts', 'whoami', '--json'], { env: baseEnv, cwd: sandboxWork });
      const whoamiTextRes = await runProcess(pddBin, ['accounts', 'whoami'], { env: baseEnv, cwd: sandboxWork });

      const listJson = tryParseJsonOutput(listJsonRes.stdout);
      const whoamiJson = tryParseJsonOutput(whoamiJsonRes.stdout);
      const entries = parseAccountsEntries(listJson, listTextRes.stdout);
      const whoamiSeat = parseWhoamiSeat(whoamiJson, whoamiTextRes.stdout);

      const expectedActive =
        entries.find((e) => e.active)?.label ||
        whoamiSeat ||
        'cx-active';
      const expectedDefault =
        entries.find((e) => e.default && e.label !== expectedActive)?.label ||
        entries.find((e) => e.default)?.label ||
        'cx-default';

      accountsVisibility = {
        expected_active_seat: mode === 'mock' ? 'cx-active' : expectedActive,
        expected_default_seat: mode === 'mock' ? 'cx-default' : expectedDefault,
        accounts_list_exit_code: listTextRes.exit_code === 0 ? 0 : listJsonRes.exit_code,
        accounts_list_output: listTextRes.stdout + '\n' + listJsonRes.stdout,
        entries,
        whoami_exit_code: whoamiTextRes.exit_code === 0 ? 0 : whoamiJsonRes.exit_code,
        whoami_seat: whoamiSeat,
        whoami_output: whoamiTextRes.stdout + '\n' + whoamiJsonRes.stdout,
      };
    } finally {
      if (!useMockClis) {
        try {
          liveHolder.stdin?.end();
        } catch {}
        try {
          liveHolder.kill('SIGTERM');
        } catch {}
      }
      await new Promise((resolve) => {
        if (liveHolder.exitCode !== null) {
          resolve();
          return;
        }
        const gracefulTimer = setTimeout(() => {
          try {
            liveHolder.kill('SIGTERM');
          } catch {}
        }, 3000);
        const killTimer = setTimeout(() => {
          try {
            liveHolder.kill('SIGKILL');
          } catch {}
          resolve();
        }, 5000);
        liveHolder.once('exit', () => {
          clearTimeout(gracefulTimer);
          clearTimeout(killTimer);
          resolve();
        });
      });
    }

    // Snapshot allowed requests + wire chatter collected during startup/prompt/accounts runs
    // BEFORE sending Bucket A 403 probes!
    const trafficRecords = proxy.getRecords();
    const allowed_requests = trafficRecords
      .filter((r) => r.kind === 'http' || r.kind === 'http_stream')
      .map((r) => ({
        cli: r.cli,
        method: r.method,
        path: r.path,
        status: r.status,
      }));

    // ------------------------------------------------------------------
    // CHECK 2b: Explicit Bucket A 3 hard safety block probes (MUST be 403!)
    // ------------------------------------------------------------------
    proxy.setLabel('bucket-a');
    // Lease a temporary Claude gateway grant via the proxy to probe the gateway path directly.
    const probeLeaseRes = await new Promise((resolve) => {
      const u = new URL(`${proxy.origin}/v1/accounts/lease`);
      const bodyStr = JSON.stringify({ provider: 'claude', auto_rotate: false });
      const r = http.request(
        {
          hostname: u.hostname,
          port: u.port,
          path: u.pathname,
          method: 'POST',
          headers: {
            Authorization: `Bearer ${token}`,
            'Content-Type': 'application/json',
            'Content-Length': String(Buffer.byteLength(bodyStr)),
          },
        },
        (res) => {
          const chunks = [];
          res.on('data', (c) => chunks.push(c));
          res.on('end', () => {
            try {
              resolve(JSON.parse(Buffer.concat(chunks).toString('utf8')));
            } catch {
              resolve({});
            }
          });
        }
      );
      r.on('error', () => resolve({}));
      r.write(bodyStr);
      r.end();
    });

    const probeLease = probeLeaseRes?.lease || {};
    const probeBase = (
      probeLease.gateway_api_base_url ||
      probeLease.claude_api_base_url ||
      probeLease.anthropic_base_url ||
      `${proxy.origin}/v1/claude-gateway/${probeLease.lease_id || 'lse_probe'}`
    ).replace(/\/+$/, '');
    const probeAuth = probeLease.claude_oauth_token
      ? { Authorization: `Bearer ${probeLease.claude_oauth_token}` }
      : { Authorization: `Bearer ${token}` };

    const bucketAProbes = [
      {
        probe: 'create_api_key',
        method: 'POST',
        path: '/api/oauth/claude_cli/create_api_key',
        ...(await sendHttpProbe('POST', `${probeBase}/api/oauth/claude_cli/create_api_key`, probeAuth, {})),
      },
      {
        probe: 'delete_account',
        method: 'POST',
        path: '/api/delete-account',
        ...(await sendHttpProbe('POST', `${probeBase}/api/delete-account`, probeAuth, {})),
      },
      {
        probe: 'logout_revoke',
        method: 'POST',
        path: '/auth/revoke',
        ...(await sendHttpProbe('POST', `${probeBase}/auth/revoke`, probeAuth, {})),
      },
    ];

    if (probeLease.lease_id) {
      await sendHttpProbe(
        'POST',
        `${proxy.origin}/v1/accounts/leases/${probeLease.lease_id}/release`,
        { Authorization: `Bearer ${token}` },
        {}
      );
    }

    // ------------------------------------------------------------------
    // CHECK 3: Idle CPU < 0.5% over 5-10s window across claude, codex, agy
    // ------------------------------------------------------------------
    const windowMs = Math.round(opts.idleSeconds * 1000);
    const idleSamples = await Promise.all(
      ['claude', 'codex', 'agy'].map((cli) =>
        measureIdleWrapperCpu({ pddBin, cli, env: baseEnv, cwd: sandboxWork, windowMs, useMockClis })
      )
    );

    // ------------------------------------------------------------------
    // CHECK 4a: Filesystem & resume hygiene after clean exit
    // ------------------------------------------------------------------
    const fsHygiene = inspectSandboxHygiene(sandboxHome, sandboxStateDir);
    const personalAfter = snapshotPersonalHome(realHome);

    const observation = {
      model_parity: {
        claude: {
          stock_default: stockClaudeInfo.default_model,
          wrapped_default: wrappedClaudeInfo.default_model,
          stock_models: stockClaudeInfo.models,
          wrapped_models: wrappedClaudeInfo.models,
          latest_model: stockClaudeInfo.latest_model || stockClaudeInfo.default_model,
          stock_paid_tier: stockClaudeInfo.paid_tier,
          lease_rate_limit_tier: leaseRateLimitTier,
        },
      },
      gateway_status: {
        allowed_requests,
        bucket_a_probes: bucketAProbes,
      },
      idle_cpu: {
        samples: idleSamples,
      },
      filesystem_hygiene: {
        ...fsHygiene,
        personal_home_mutated: personalHomeMutated(personalBefore, personalAfter),
        offline_version,
      },
      wire_chatter: {
        requests: trafficRecords
          .filter((r) => r.kind === 'http' || r.kind === 'http_stream')
          .map((r) => ({
            cli: r.cli,
            method: r.method,
            path: r.path,
            status: r.status,
            req_wire_bytes: r.req_wire_bytes,
            req_decoded_bytes: r.req_decoded_bytes,
            resp_wire_bytes: r.resp_wire_bytes,
            resp_decoded_bytes: r.resp_decoded_bytes,
            req_content_encoding: r.req_content_encoding,
            resp_content_encoding: r.resp_content_encoding,
            upstream_req_content_encoding: r.upstream_req_content_encoding,
          })),
      },
      accounts_visibility: accountsVisibility,
    };

    let baseline = null;
    if (opts.baselineJson && fs.existsSync(opts.baselineJson)) {
      try {
        const prev = JSON.parse(fs.readFileSync(opts.baselineJson, 'utf8'));
        if (prev?.metrics) baseline = prev.metrics;
      } catch {}
    }

    const evaluation = evaluate_parity_canary({ observation });
    const report = render_canary_report({
      evaluation,
      run_label: opts.runLabel,
      generated_at: new Date().toISOString(),
      baseline,
    });

    if (opts.outJson) {
      fs.mkdirSync(path.dirname(path.resolve(opts.outJson)), { recursive: true });
      fs.writeFileSync(opts.outJson, JSON.stringify(report.json_report, null, 2) + '\n');
    }
    if (opts.outMd) {
      fs.mkdirSync(path.dirname(path.resolve(opts.outMd)), { recursive: true });
      fs.writeFileSync(opts.outMd, report.markdown);
    }

    return { evaluation, report, observation, sandboxRoot };
  } finally {
    if (proxy) await proxy.close();
    if (mockCloud) await mockCloud.close();
    if (!opts.keepSandbox) {
      try {
        fs.rmSync(sandboxRoot, { recursive: true, force: true });
      } catch {}
    }
  }
}

const isMain = process.argv[1] && fileURLToPath(import.meta.url) === path.resolve(process.argv[1]);
if (isMain) {
  let opts;
  try {
    opts = parseArgs(process.argv.slice(2));
  } catch (err) {
    process.stderr.write(`parity-canary: ${redact_secrets({ text: err.message }).text}\n\n${USAGE}`);
    process.exit(2);
  }
  if (opts.help) {
    process.stdout.write(USAGE);
    process.exit(0);
  }
  try {
    const { evaluation, report } = await runCanary(opts);
    process.stdout.write(report.markdown);
    process.exit(evaluation.exit_code);
  } catch (err) {
    process.stderr.write(`parity-canary error: ${redact_secrets({ text: err.message }).text}\n`);
    process.exit(1);
  }
}
