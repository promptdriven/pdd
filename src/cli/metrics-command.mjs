// Prompt: prompts/cli/metrics-command.prompt.md

import * as nativeFs from 'node:fs';
import { homedir } from 'node:os';
import { join } from 'node:path';
import { createGhApi, resolvePinnedRepo, unwrapEnvelope } from '../autopilot/claims-and-trust.mjs';
import { readLedger } from '../autopilot/cli-and-ledger.mjs';
import { loadWorkflow } from '../autopilot/workflow-loader.mjs';
import { validateRepoName } from '../shared/github-repo.mjs';
import { autopilotStateRoot, shortHash } from '../shared/state-dir.mjs';
import {
  MetricsInputError,
  calculateMetricsReport,
  formatMetricsMarkdown,
  formatMetricsText,
  parseDayStart,
  parseGroupBy,
  parsePositiveIntOption,
  parseScope,
  resolveTimeWindow,
  validateTimezone,
} from './metrics-model.mjs';

const MAX_PR_PAGES = 15;
const MAX_ISSUE_PAGES = 20;
const MAX_COMMIT_PAGES = 5;
const MERGED_ACTIONS = new Set(['merge-squash', 'merge-commit']);
const MACHINE_METRICS_KEYS = new Set(['timezone', 'day_start', 'window', 'days', 'weeks', 'by', 'scope', 'repos']);
const WINDOW_SPEC_RE = /^(?:today|yesterday|([1-9]\d{0,3})([hdw]))$/i;
const PR_FIELDS = `number title state headRefName createdAt updatedAt mergedAt closedAt url body
  mergeCommit { oid }
  labels(first: 20) { nodes { name } }
  closingIssuesReferences(first: 10) {
    nodes {
      number state
      timelineItems(last: 10, itemTypes: [REOPENED_EVENT]) {
        nodes { ... on ReopenedEvent { createdAt } }
      }
    }
  }`;
const REPO_INITIAL_QUERY = `query($owner: String!, $repo: String!, $since: DateTime!) {
  repository(owner: $owner, name: $repo) {
    issues(states: OPEN, first: 100, orderBy: { field: CREATED_AT, direction: DESC }) {
      totalCount
      pageInfo { hasNextPage endCursor }
      nodes { number state createdAt closedAt }
    }
    closedIssues: issues(states: CLOSED, filterBy: { since: $since }, first: 100, orderBy: { field: UPDATED_AT, direction: DESC }) {
      pageInfo { hasNextPage endCursor }
      nodes { number state createdAt closedAt }
    }
    pullRequests(first: 100, orderBy: { field: UPDATED_AT, direction: DESC }) {
      pageInfo { hasNextPage endCursor }
      nodes { ${PR_FIELDS} }
    }
  }
}`;
const REPO_PRS_PAGE_QUERY = `query($owner: String!, $repo: String!, $cursor: String) {
  repository(owner: $owner, name: $repo) {
    pullRequests(first: 100, after: $cursor, orderBy: { field: UPDATED_AT, direction: DESC }) {
      pageInfo { hasNextPage endCursor }
      nodes { ${PR_FIELDS} }
    }
  }
}`;
const REPO_OPEN_ISSUES_PAGE_QUERY = `query($owner: String!, $repo: String!, $cursor: String!) {
  repository(owner: $owner, name: $repo) {
    issues(states: OPEN, first: 100, after: $cursor, orderBy: { field: CREATED_AT, direction: DESC }) {
      pageInfo { hasNextPage endCursor }
      nodes { number state createdAt closedAt }
    }
  }
}`;
const REPO_CLOSED_ISSUES_PAGE_QUERY = `query($owner: String!, $repo: String!, $since: DateTime!, $cursor: String!) {
  repository(owner: $owner, name: $repo) {
    closedIssues: issues(states: CLOSED, filterBy: { since: $since }, first: 100, after: $cursor, orderBy: { field: UPDATED_AT, direction: DESC }) {
      pageInfo { hasNextPage endCursor }
      nodes { number state createdAt closedAt }
    }
  }
}`;

const isPlainObj = v => {
  if (v === null || typeof v !== 'object' || Array.isArray(v)) return false;
  const proto = Object.getPrototypeOf(v);
  return proto === Object.prototype || proto === null;
};

export function resolveMachineMetricsConfigPath({ env = process.env, home } = {}) {
  if (typeof env?.PDD_MACHINE_CONFIG === 'string' && env.PDD_MACHINE_CONFIG.trim()) {
    return env.PDD_MACHINE_CONFIG.trim();
  }
  if (typeof env?.XDG_CONFIG_HOME === 'string' && env.XDG_CONFIG_HOME.trim()) {
    return join(env.XDG_CONFIG_HOME.trim(), 'pdd', 'machine.json');
  }
  const h = (typeof env?.HOME === 'string' && env.HOME.trim()) ? env.HOME.trim() : (home || homedir());
  return join(h, '.config', 'pdd', 'machine.json');
}

function parseRepoInputs(rawRepo) {
  if (rawRepo == null) return [];
  const items = Array.isArray(rawRepo) ? rawRepo : [rawRepo], out = [], seen = new Set();
  for (const item of items) {
    for (const part of String(item).split(',')) {
      const trimmed = part.trim();
      if (!trimmed) continue;
      let valid;
      try { valid = validateRepoName(trimmed); } catch (err) { throw new MetricsInputError(err.message, 'invalid_repo'); }
      const key = valid.toLowerCase();
      if (!seen.has(key)) { seen.add(key); out.push(valid); }
    }
  }
  return out;
}

function validateWindowSpec(raw, label) {
  if (typeof raw !== 'string' || !raw.trim()) {
    throw new MetricsInputError(`Invalid ${label} "${raw ?? ''}".`, 'invalid_machine_config');
  }
  const clean = raw.trim(), m = WINDOW_SPEC_RE.exec(clean);
  if (!m) throw new MetricsInputError(`Invalid ${label} "${clean}". Use today, yesterday, <N>h, <N>d, or <N>w.`, 'invalid_machine_config');
  if (m[2]) {
    const n = Number(m[1]), u = m[2].toLowerCase();
    const max = u === 'h' ? 8760 : (u === 'd' ? 365 : 52);
    if (n < 1 || n > max) throw new MetricsInputError(`Invalid ${label} "${clean}" (out of range).`, 'invalid_machine_config');
  }
  return clean;
}

export function loadMachineMetricsConfig({ env = process.env, fs = nativeFs, home, path } = {}) {
  const cfgPath = path || resolveMachineMetricsConfigPath({ env, home });
  let st;
  try { st = fs.lstatSync(cfgPath); } catch { return { metrics: {}, path: cfgPath, exists: false }; }
  if (!st.isFile() || st.isSymbolicLink()) return { metrics: {}, path: cfgPath, exists: false };

  let parsed;
  try { parsed = JSON.parse(fs.readFileSync(cfgPath, 'utf8')); }
  catch (err) { throw new MetricsInputError(`Invalid JSON in ${cfgPath}: ${err.message}`, 'invalid_machine_config'); }
  if (!isPlainObj(parsed) || !Object.hasOwn(parsed, 'metrics') || parsed.metrics === undefined || parsed.metrics === null) {
    return { metrics: {}, path: cfgPath, exists: true };
  }
  const raw = parsed.metrics;
  if (!isPlainObj(raw)) throw new MetricsInputError(`"metrics" in ${cfgPath} must be an object.`, 'invalid_machine_config');
  for (const k of Object.keys(raw)) {
    if (!MACHINE_METRICS_KEYS.has(k)) {
      throw new MetricsInputError(`Unknown metrics config key "${k}" in ${cfgPath}.`, 'invalid_machine_config');
    }
  }
  const metrics = {};
  if (Object.hasOwn(raw, 'timezone') && raw.timezone !== '' && raw.timezone !== null && raw.timezone !== undefined) {
    metrics.timezone = validateTimezone(raw.timezone);
  }
  if (Object.hasOwn(raw, 'day_start') && raw.day_start !== '' && raw.day_start !== null && raw.day_start !== undefined) {
    metrics.day_start = parseDayStart(raw.day_start).text;
  }
  if (Object.hasOwn(raw, 'window') && raw.window !== '' && raw.window !== null && raw.window !== undefined) {
    metrics.window = validateWindowSpec(raw.window, 'metrics.window');
  }
  if (Object.hasOwn(raw, 'days') && raw.days !== '' && raw.days !== null && raw.days !== undefined) {
    metrics.days = parsePositiveIntOption(raw.days, 'metrics.days', 1, 365, 'invalid_machine_config');
  }
  if (Object.hasOwn(raw, 'weeks') && raw.weeks !== '' && raw.weeks !== null && raw.weeks !== undefined) {
    metrics.weeks = parsePositiveIntOption(raw.weeks, 'metrics.weeks', 1, 52, 'invalid_machine_config');
  }
  if ([metrics.window, metrics.days, metrics.weeks].filter(v => v !== undefined).length > 1) {
    throw new MetricsInputError(`Choose only one of metrics.window, metrics.days, or metrics.weeks in ${cfgPath}.`, 'invalid_machine_config');
  }
  if (Object.hasOwn(raw, 'by') && raw.by !== '' && raw.by !== null && raw.by !== undefined) {
    metrics.by = parseGroupBy(raw.by);
  }
  if (Object.hasOwn(raw, 'scope') && raw.scope !== '' && raw.scope !== null && raw.scope !== undefined) {
    metrics.scope = parseScope(raw.scope);
  }
  if (Object.hasOwn(raw, 'repos') && raw.repos !== null && raw.repos !== undefined) {
    if (!Array.isArray(raw.repos) || raw.repos.some(v => typeof v !== 'string')) {
      throw new MetricsInputError(`"metrics.repos" in ${cfgPath} must be an array of OWNER/REPO strings.`, 'invalid_machine_config');
    }
    metrics.repos = parseRepoInputs(raw.repos);
  }
  return { metrics, path: cfgPath, exists: true };
}

function detectSystemTimezone(override) {
  if (typeof override === 'string' && override.trim()) return override.trim();
  try { const tz = Intl.DateTimeFormat().resolvedOptions().timeZone; if (typeof tz === 'string' && tz.trim()) return tz.trim(); } catch {}
  return 'UTC';
}

function readLocalRepoLedger(stateRoot, repo, fs, env) {
  const file = join(stateRoot, 'ledger', `${shortHash(repo.toLowerCase())}.jsonl`);
  try {
    const st = fs.lstatSync(file);
    if (!st.isFile() || st.isSymbolicLink()) return { ledgerAvailable: false, entries: [] };
    return { ledgerAvailable: true, entries: readLedger({ stateRoot, repoKey: repo, limit: 5000, fs, env }) };
  } catch { return { ledgerAvailable: false, entries: [] }; }
}

function synthesizePrsFromLedger(repo, entries) {
  const byPr = new Map();
  for (const e of entries) {
    if (e?.event !== 'tick' || !Number.isSafeInteger(e.prNumber) || e.prNumber <= 0) continue;
    const merged = e.executed === true && MERGED_ACTIONS.has(String(e.mergeAction ?? '')), prev = byPr.get(e.prNumber);
    byPr.set(e.prNumber, {
      number: e.prNumber, title: Number.isSafeInteger(e.issue) ? `Autopilot PR #${e.prNumber} (issue #${e.issue})` : `Autopilot PR #${e.prNumber}`,
      state: merged ? 'MERGED' : 'OPEN', createdAt: prev?.createdAt ?? e.at, mergedAt: merged ? e.at : (prev?.mergedAt ?? null),
      closedAt: merged ? e.at : null, mergeCommitSha: e.mergeSha ?? e.headSha ?? null,
      headRef: Number.isSafeInteger(e.issue) ? `pdd/issue-${e.issue}` : '', url: `https://github.com/${repo}/pull/${e.prNumber}`, body: '', labels: [],
    });
  }
  return [...byPr.values()];
}

async function fetchRepoViaGraphql({ owner, name, repo, sinceMs, sinceIso, ghApi }) {
  const first = unwrapEnvelope(await ghApi({
    method: 'POST', path: 'graphql',
    body: { query: REPO_INITIAL_QUERY, variables: { owner, repo: name, since: sinceIso } },
    repository: repo,
  }));
  const repoNode = first?.data?.repository, prConn = repoNode?.pullRequests;
  if (!Array.isArray(prConn?.nodes)) return null;

  const prs = [...prConn.nodes];
  const openIssues = Number.isSafeInteger(repoNode?.issues?.totalCount) ? repoNode.issues.totalCount : null;
  let issues = null, truncatedIssues = false;

  if (Array.isArray(repoNode?.issues?.nodes)) {
    issues = [...repoNode.issues.nodes];
    let openHasNext = Boolean(repoNode.issues.pageInfo?.hasNextPage);
    let openCursor = repoNode.issues.pageInfo?.endCursor ?? null;
    for (let p = 2; openHasNext && openCursor && p <= MAX_ISSUE_PAGES; p += 1) {
      const pageRes = unwrapEnvelope(await ghApi({
        method: 'POST', path: 'graphql',
        body: { query: REPO_OPEN_ISSUES_PAGE_QUERY, variables: { owner, repo: name, cursor: openCursor } },
        repository: repo,
      }));
      const conn = pageRes?.data?.repository?.issues;
      if (!Array.isArray(conn?.nodes)) break;
      issues.push(...conn.nodes);
      openHasNext = Boolean(conn.pageInfo?.hasNextPage);
      openCursor = conn.pageInfo?.endCursor ?? null;
    }
    if (openHasNext) truncatedIssues = true;

    if (Array.isArray(repoNode?.closedIssues?.nodes)) {
      issues.push(...repoNode.closedIssues.nodes);
      let closedHasNext = Boolean(repoNode.closedIssues.pageInfo?.hasNextPage);
      let closedCursor = repoNode.closedIssues.pageInfo?.endCursor ?? null;
      for (let p = 2; closedHasNext && closedCursor && p <= MAX_ISSUE_PAGES; p += 1) {
        const pageRes = unwrapEnvelope(await ghApi({
          method: 'POST', path: 'graphql',
          body: { query: REPO_CLOSED_ISSUES_PAGE_QUERY, variables: { owner, repo: name, since: sinceIso, cursor: closedCursor } },
          repository: repo,
        }));
        const conn = pageRes?.data?.repository?.closedIssues;
        if (!Array.isArray(conn?.nodes)) break;
        issues.push(...conn.nodes);
        closedHasNext = Boolean(conn.pageInfo?.hasNextPage);
        closedCursor = conn.pageInfo?.endCursor ?? null;
      }
      if (closedHasNext) truncatedIssues = true;
    }
  }

  let prHasNext = Boolean(prConn.pageInfo?.hasNextPage);
  let prCursor = prConn.pageInfo?.endCursor ?? null;
  let lastUpdated = Date.parse(String(prConn.nodes.at(-1)?.updatedAt ?? ''));
  for (let p = 2; prHasNext && prCursor && !(Number.isFinite(lastUpdated) && lastUpdated < sinceMs) && p <= MAX_PR_PAGES; p += 1) {
    const pageRes = unwrapEnvelope(await ghApi({
      method: 'POST', path: 'graphql',
      body: { query: REPO_PRS_PAGE_QUERY, variables: { owner, repo: name, cursor: prCursor } },
      repository: repo,
    }));
    const conn = pageRes?.data?.repository?.pullRequests;
    if (!Array.isArray(conn?.nodes)) break;
    prs.push(...conn.nodes);
    lastUpdated = Date.parse(String(conn.nodes.at(-1)?.updatedAt ?? ''));
    prHasNext = Boolean(conn.pageInfo?.hasNextPage);
    prCursor = conn.pageInfo?.endCursor ?? null;
  }
  const warning = truncatedIssues ? `Issue history reached the ${MAX_ISSUE_PAGES * 100}-issue page cap; Pool values are lower bounds.` : null;
  return { prs, openIssues, issues, warning };
}

async function fetchRepoGithubData({ repo, sinceMs, sinceIso, ghApi }) {
  const [owner, name] = repo.split('/');
  let prs = null, openIssues = null, issues = null, warning = null;
  try {
    const gql = await fetchRepoViaGraphql({ owner, name, repo, sinceMs, sinceIso, ghApi });
    if (gql) { prs = gql.prs; openIssues = gql.openIssues; issues = gql.issues; warning = gql.warning; }
  } catch {}

  if (!prs) {
    prs = [];
    for (let page = 1; page <= MAX_PR_PAGES; page += 1) {
      const raw = unwrapEnvelope(await ghApi({ method: 'GET', path: `repos/${owner}/${name}/pulls?state=all&sort=updated&direction=desc&per_page=100&page=${page}`, repository: repo }));
      if (!Array.isArray(raw)) throw new Error('Unexpected GitHub pulls response.');
      prs.push(...raw);
      if (raw.length < 100) break;
      const lastUpdated = Date.parse(String(raw.at(-1)?.updated_at ?? raw.at(-1)?.updatedAt ?? ''));
      if (Number.isFinite(lastUpdated) && lastUpdated < sinceMs) break;
    }
  }

  const commits = [];
  if (prs.some(p => p?.merged_at || p?.mergedAt || String(p?.state ?? '').toUpperCase() === 'MERGED')) {
    try {
      for (let page = 1; page <= MAX_COMMIT_PAGES; page += 1) {
        const rawCommits = unwrapEnvelope(await ghApi({ method: 'GET', path: `repos/${owner}/${name}/commits?since=${encodeURIComponent(sinceIso)}&per_page=100&page=${page}`, repository: repo }));
        if (!Array.isArray(rawCommits)) break;
        commits.push(...rawCommits);
        if (rawCommits.length < 100) break;
      }
    } catch {}
  }
  return { prs, commits, openIssues, issues, warning };
}

function hasAny(val) {
  return val !== undefined && val !== null && String(val).trim() !== '';
}

function inferCliGroupBy(options) {
  if (hasAny(options['--by'])) return options['--by'];
  if (hasAny(options['--weeks'])) return 'week';
  if (hasAny(options['--days'])) return 'day';
  if (hasAny(options['--window'])) {
    const w = String(options['--window']).trim().toLowerCase();
    return w.endsWith('w') ? 'week' : 'day';
  }
  return undefined;
}

export async function runMetricsCommand({ options = {}, cwd = process.cwd(), env = process.env, deps = {} } = {}) {
  try {
    const asJson = options['--json'] === true, asMarkdown = options['--markdown'] === true, offline = options['--offline'] === true;
    const details = options['--details'] === true;
    if (asJson && asMarkdown) throw new MetricsInputError('Choose either --json or --markdown, not both.', 'conflicting_format');

    const fs = deps.fs ?? nativeFs;
    const machineCfg = loadMachineMetricsConfig({ env, fs, path: deps.machineConfigPath }).metrics;

    let wfMetrics = {}, autopilotLabel = 'pdd:autopilot';
    try {
      const wf = loadWorkflow({ cwd, baseRef: deps.baseRef, gitExec: deps.gitExec });
      wfMetrics = wf.config?.metrics ?? {};
      if (typeof wf.config?.label === 'string' && wf.config.label) autopilotLabel = wf.config.label;
    } catch {}

    let repos = parseRepoInputs(options['--repo']);
    if (repos.length === 0) {
      try { repos = [resolvePinnedRepo({ cwd, gitExec: deps.gitExec }).fullName]; }
      catch {
        if (Array.isArray(machineCfg.repos) && machineCfg.repos.length > 0) repos = machineCfg.repos;
        else throw new MetricsInputError('No GitHub repository detected. Run inside a Git checkout or pass --repo OWNER/REPO.', 'missing_repo');
      }
    }

    const nowMs = typeof deps.now === 'function' ? deps.now() : (deps.now ?? Date.now());
    const tz = hasAny(options['--tz']) ? options['--tz']
      : (hasAny(wfMetrics.timezone) ? wfMetrics.timezone
        : (hasAny(machineCfg.timezone) ? machineCfg.timezone : detectSystemTimezone(deps.systemTimezone)));
    const dayStart = hasAny(options['--day-start']) ? options['--day-start']
      : (hasAny(wfMetrics.day_start) ? wfMetrics.day_start
        : (hasAny(machineCfg.day_start) ? machineCfg.day_start : '00:00'));
    const scope = parseScope(hasAny(options['--scope']) ? options['--scope']
      : (hasAny(wfMetrics.scope) ? wfMetrics.scope
        : (hasAny(machineCfg.scope) ? machineCfg.scope : 'autopilot')));

    const cliHasRange = hasAny(options['--window']) || hasAny(options['--days']) || hasAny(options['--weeks']) || hasAny(options['--since']) || hasAny(options['--until']);
    const wfHasRange = hasAny(wfMetrics.window) || hasAny(wfMetrics.days) || hasAny(wfMetrics.weeks);
    const machineHasRange = hasAny(machineCfg.window) || hasAny(machineCfg.days) || hasAny(machineCfg.weeks);

    let windowOpt, daysOpt, weeksOpt, sinceOpt, untilOpt;
    if (cliHasRange) {
      windowOpt = options['--window']; daysOpt = options['--days']; weeksOpt = options['--weeks'];
      sinceOpt = options['--since']; untilOpt = options['--until'];
    } else if (hasAny(options['--by'])) {
      // Explicit --by with no CLI range: honor config range only if compatible or fall back cleanly (e.g. 4w for --by week).
      const explicitBy = parseGroupBy(options['--by']);
      if (wfHasRange) { windowOpt = wfMetrics.window; daysOpt = wfMetrics.days; weeksOpt = wfMetrics.weeks; }
      else if (machineHasRange) { windowOpt = machineCfg.window; daysOpt = machineCfg.days; weeksOpt = machineCfg.weeks; }
      else if (explicitBy === 'week') { weeksOpt = 4; }
    } else if (wfHasRange) {
      windowOpt = wfMetrics.window; daysOpt = wfMetrics.days; weeksOpt = wfMetrics.weeks;
    } else if (machineHasRange) {
      windowOpt = machineCfg.window; daysOpt = machineCfg.days; weeksOpt = machineCfg.weeks;
    }

    const groupBy = inferCliGroupBy(options) ?? (hasAny(wfMetrics.by) ? wfMetrics.by : (hasAny(machineCfg.by) ? machineCfg.by : undefined));
    const windowSpec = resolveTimeWindow({ nowMs, tz, dayStart, window: windowOpt, days: daysOpt, weeks: weeksOpt, groupBy, since: sinceOpt, until: untilOpt });

    const stateRoot = deps.stateRoot ?? autopilotStateRoot({ env });
    const ghApi = offline ? null : (deps.ghApi ?? createGhApi({ purpose: 'other', env, stateRoot, timeout: 30_000 }));

    const repoData = [];
    let liveSuccess = 0, anyLedger = false, firstGhError = null;
    for (const repo of repos) {
      const { ledgerAvailable, entries } = readLocalRepoLedger(stateRoot, repo, fs, env);
      if (ledgerAvailable) anyLedger = true;
      if (offline) {
        repoData.push({ repo, autopilotLabel, ledgerAvailable, ledgerEntries: entries, githubStatus: 'offline', prs: synthesizePrsFromLedger(repo, entries), commits: [], openIssues: null, issues: null });
        continue;
      }
      try {
        const gh = await fetchRepoGithubData({ repo, sinceMs: windowSpec.sinceMs, sinceIso: windowSpec.sinceIso, ghApi });
        liveSuccess += 1;
        repoData.push({ repo, autopilotLabel, ledgerAvailable, ledgerEntries: entries, githubStatus: 'live', ...gh });
      } catch (err) {
        const msg = String(err?.message ?? err).replace(/\s+/g, ' ').trim().slice(0, 180);
        if (!firstGhError) firstGhError = msg;
        repoData.push({ repo, autopilotLabel, ledgerAvailable, ledgerEntries: entries, githubStatus: 'unavailable', warning: `GitHub API unavailable (${msg})`, prs: ledgerAvailable ? synthesizePrsFromLedger(repo, entries) : [], commits: [], openIssues: null, issues: null });
      }
    }

    if (!offline && liveSuccess === 0 && !anyLedger) {
      return { exitCode: 1, stdout: '', stderr: `Could not load metrics from GitHub${firstGhError ? ` (${firstGhError})` : ''} and no local Autopilot ledger was found. Sign in with "gh auth login" or pass --offline.` };
    }

    const report = calculateMetricsReport({ repos: repoData, windowSpec, nowMs, scope });
    const stdout = asJson ? JSON.stringify(report, null, 2) : (asMarkdown ? formatMetricsMarkdown(report, { details }) : formatMetricsText(report, { details }));
    return { exitCode: 0, stdout, stderr: '', report };
  } catch (err) {
    if (err instanceof MetricsInputError || err?.exitCode === 2) return { exitCode: 2, stdout: '', stderr: err.message };
    return { exitCode: 1, stdout: '', stderr: `Metrics failed: ${err?.message ?? String(err)}` };
  }
}
