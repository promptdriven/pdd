// Prompt: prompts/cli/metrics-command.prompt.md

import * as nativeFs from 'node:fs';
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
  resolveTimeWindow,
} from './metrics-model.mjs';

const MAX_PR_PAGES = 10;
const MERGED_ACTIONS = new Set(['merge-squash', 'merge-commit']);
const REPO_PRS_QUERY = `query($owner: String!, $repo: String!, $cursor: String) {
  repository(owner: $owner, name: $repo) {
    issues(states: OPEN) { totalCount }
    pullRequests(first: 100, after: $cursor, orderBy: { field: UPDATED_AT, direction: DESC }) {
      pageInfo { hasNextPage endCursor }
      nodes { number title state headRefName createdAt updatedAt mergedAt closedAt url body mergeCommit { oid } labels(first: 20) { nodes { name } } }
    }
  }
}`;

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

async function fetchPrsViaGraphql({ owner, name, repo, sinceMs, ghApi }) {
  const prs = [];
  let cursor = null, openIssues = null;
  for (let page = 1; page <= MAX_PR_PAGES; page += 1) {
    const gql = unwrapEnvelope(await ghApi({ method: 'POST', path: 'graphql', body: { query: REPO_PRS_QUERY, variables: { owner, repo: name, cursor } }, repository: repo }));
    const repoNode = gql?.data?.repository, prConn = repoNode?.pullRequests;
    if (!Array.isArray(prConn?.nodes)) return null;
    if (page === 1 && Number.isSafeInteger(repoNode?.issues?.totalCount)) openIssues = repoNode.issues.totalCount;
    prs.push(...prConn.nodes);
    const lastUpdated = Date.parse(String(prConn.nodes.at(-1)?.updatedAt ?? ''));
    if (!prConn.pageInfo?.hasNextPage || !prConn.pageInfo?.endCursor || (Number.isFinite(lastUpdated) && lastUpdated < sinceMs)) break;
    cursor = prConn.pageInfo.endCursor;
  }
  return { prs, openIssues };
}

async function fetchRepoGithubData({ repo, sinceMs, sinceIso, ghApi }) {
  const [owner, name] = repo.split('/');
  let prs = null, openIssues = null;
  try {
    const gql = await fetchPrsViaGraphql({ owner, name, repo, sinceMs, ghApi });
    if (gql) { prs = gql.prs; openIssues = gql.openIssues; }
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

  let commits = [];
  if (prs.some(p => p?.merged_at || p?.mergedAt || String(p?.state ?? '').toUpperCase() === 'MERGED')) {
    try {
      const rawCommits = unwrapEnvelope(await ghApi({ method: 'GET', path: `repos/${owner}/${name}/commits?since=${encodeURIComponent(sinceIso)}&per_page=100`, repository: repo }));
      if (Array.isArray(rawCommits)) commits = rawCommits;
    } catch {}
  }
  return { prs, commits, openIssues };
}

export async function runMetricsCommand({ options = {}, cwd = process.cwd(), env = process.env, deps = {} } = {}) {
  try {
    const asJson = options['--json'] === true, asMarkdown = options['--markdown'] === true, offline = options['--offline'] === true;
    if (asJson && asMarkdown) throw new MetricsInputError('Choose either --json or --markdown, not both.', 'conflicting_format');

    let wfMetrics = {}, autopilotLabel = 'pdd:autopilot';
    try {
      const wf = loadWorkflow({ cwd, baseRef: deps.baseRef, gitExec: deps.gitExec });
      wfMetrics = wf.config?.metrics ?? {};
      if (typeof wf.config?.label === 'string' && wf.config.label) autopilotLabel = wf.config.label;
    } catch {}

    let repos = parseRepoInputs(options['--repo']);
    if (repos.length === 0) {
      try { repos = [resolvePinnedRepo({ cwd, gitExec: deps.gitExec }).fullName]; }
      catch { throw new MetricsInputError('No GitHub repository detected. Run inside a Git checkout or pass --repo OWNER/REPO.', 'missing_repo'); }
    }

    const nowMs = typeof deps.now === 'function' ? deps.now() : (deps.now ?? Date.now());
    const tz = options['--tz'] ?? (wfMetrics.timezone || detectSystemTimezone(deps.systemTimezone));
    const dayStart = options['--day-start'] ?? (wfMetrics.day_start || '00:00');
    const hasCustomBounds = options['--since'] !== undefined || options['--until'] !== undefined;
    const windowOpt = options['--window'] !== undefined ? options['--window'] : (!hasCustomBounds ? (wfMetrics.window || '7d') : undefined);
    const windowSpec = resolveTimeWindow({ nowMs, tz, dayStart, window: windowOpt, since: options['--since'], until: options['--until'] });

    const fs = deps.fs ?? nativeFs, stateRoot = deps.stateRoot ?? autopilotStateRoot({ env });
    const ghApi = offline ? null : (deps.ghApi ?? createGhApi({ purpose: 'other', env, stateRoot, timeout: 30_000 }));

    const repoData = [];
    let liveSuccess = 0, anyLedger = false, firstGhError = null;
    for (const repo of repos) {
      const { ledgerAvailable, entries } = readLocalRepoLedger(stateRoot, repo, fs, env);
      if (ledgerAvailable) anyLedger = true;
      if (offline) {
        repoData.push({ repo, autopilotLabel, ledgerAvailable, ledgerEntries: entries, githubStatus: 'offline', prs: synthesizePrsFromLedger(repo, entries), commits: [], openIssues: null });
        continue;
      }
      try {
        const gh = await fetchRepoGithubData({ repo, sinceMs: windowSpec.sinceMs, sinceIso: windowSpec.sinceIso, ghApi });
        liveSuccess += 1;
        repoData.push({ repo, autopilotLabel, ledgerAvailable, ledgerEntries: entries, githubStatus: 'live', ...gh });
      } catch (err) {
        const msg = String(err?.message ?? err).replace(/\s+/g, ' ').trim().slice(0, 180);
        if (!firstGhError) firstGhError = msg;
        repoData.push({ repo, autopilotLabel, ledgerAvailable, ledgerEntries: entries, githubStatus: 'unavailable', warning: `GitHub API unavailable (${msg})`, prs: ledgerAvailable ? synthesizePrsFromLedger(repo, entries) : [], commits: [], openIssues: null });
      }
    }

    if (!offline && liveSuccess === 0 && !anyLedger) {
      return { exitCode: 1, stdout: '', stderr: `Could not load metrics from GitHub${firstGhError ? ` (${firstGhError})` : ''} and no local Autopilot ledger was found. Sign in with "gh auth login" or pass --offline.` };
    }

    const report = calculateMetricsReport({ repos: repoData, windowSpec, nowMs });
    const stdout = asJson ? JSON.stringify(report, null, 2) : (asMarkdown ? formatMetricsMarkdown(report) : formatMetricsText(report));
    return { exitCode: 0, stdout, stderr: '', report };
  } catch (err) {
    if (err instanceof MetricsInputError || err?.exitCode === 2) return { exitCode: 2, stdout: '', stderr: err.message };
    return { exitCode: 1, stdout: '', stderr: `Metrics failed: ${err?.message ?? String(err)}` };
  }
}
