import test from 'node:test';
import assert from 'node:assert/strict';
import { defaultMachineConfig } from '../../src/autopilot/machine-config.mjs';
import {
  evaluateMachineHeadroom, executeTickBatch, extractOpenPrIssues, hasFileConflict,
  resolveResourceLimits, runParallelPool, selectTickCandidates,
} from '../../src/autopilot/parallel-scheduler.mjs';

const GIB = 1024 ** 3;

test('machine.json limits cannot be relaxed by repo WORKFLOW.md config', () => {
  const mc = defaultMachineConfig({ profile: 'laptop' });
  const lim = resolveResourceLimits({
    machineConfig: mc,
    configResources: { max_parallel: 12, min_free_ram_gb: 1, min_free_disk_gb: 2 },
    workflowMaxConcurrent: 10,
  });
  assert.equal(lim.profile, 'laptop');
  assert.equal(lim.testMode, 'fast_local');
  assert.equal(lim.maxParallel, 2, 'repo config must never exceed machine max_parallel_workers');
  assert.equal(lim.minFreeRamGb, 6, 'repo config must never lower machine min_free_ram_gb');
  assert.equal(lim.minFreeDiskGb, 15, 'repo config must never lower machine min_free_disk_gb');

  // Repo config CAN narrow below machine cap
  const narrowed = resolveResourceLimits({ machineConfig: mc, configResources: { max_parallel: 1 } });
  assert.equal(narrowed.maxParallel, 1);
});

test('evaluateMachineHeadroom enforces RAM, disk, CPU, and daily API USD budget cap', async () => {
  const limits = resolveResourceLimits({
    machineConfig: { ...defaultMachineConfig({ profile: 'laptop' }), budget: { mode: 'api', daily_usd: 25, per_issue_usd: 8, cooldown_minutes: 15 } },
  });
  const ok = await evaluateMachineHeadroom({
    limits, dailySpendUsd: 10,
    readResources: async () => ({ cpuCount: 8, load: 1.0, memory: { available: 16 * GIB }, disk: { available: 50 * GIB }, pressure: { level: 0 } }),
  });
  assert.equal(ok.canSpawn, true);

  const overBudget = await evaluateMachineHeadroom({
    limits, dailySpendUsd: 25.5,
    readResources: async () => ({ cpuCount: 8, load: 1.0, memory: { available: 16 * GIB }, disk: { available: 50 * GIB }, pressure: { level: 0 } }),
  });
  assert.equal(overBudget.canSpawn, false);
  assert.match(overBudget.reasons.join(' '), /daily AI budget/);

  const lowRam = await evaluateMachineHeadroom({
    limits, dailySpendUsd: 0,
    readResources: async () => ({ cpuCount: 8, load: 1.0, memory: { available: 2 * GIB }, disk: { available: 50 * GIB }, pressure: { level: 0 } }),
  });
  assert.equal(lowRam.canSpawn, false);
  assert.match(lowRam.reasons.join(' '), /free RAM/);
});

test('hasFileConflict uses exact normalized paths with zero hardcoded src/ stem regexes', () => {
  const active = [{ issue: 10, touchedFiles: ['src/foo.mjs'] }];
  assert.equal(hasFileConflict(['prompts/foo.prompt.md'], active).conflict, false, 'no hardcoded src/ stem guessing');
  assert.equal(hasFileConflict(['./src/foo.mjs'], active).conflict, true);
  assert.equal(hasFileConflict([], active).conflict, true, 'unknown scope fails closed while another worker runs');
});

test('selectTickCandidates respects buffer_minutes (default 0), optional max_open_prs (default unlimited), and GraphQL linked PRs', () => {
  const nowMs = Date.parse('2026-12-02T12:00:00Z');
  const openIssues = [
    { number: 1, title: 'Old ready', created_at: '2026-12-02T10:00:00Z', labels: [] },
    { number: 2, title: 'Brand new', created_at: '2026-12-02T11:55:00Z', labels: [] },
    { number: 3, title: 'Linked to open PR', created_at: '2026-12-02T09:00:00Z', labels: [] },
  ];
  const openPulls = [{ number: 100, state: 'open', head: { ref: 'feat/x' }, closingIssuesReferences: { nodes: [{ number: 3, repository: { nameWithOwner: 'acme/demo' } }] } }];
  assert.deepEqual([...extractOpenPrIssues(openPulls, null, 'acme/demo')], [3]);

  // Default buffer_minutes: 0 and max_open_prs: null -> issues 1 & 2 both ready immediately!
  const def = selectTickCandidates({ openIssues, openPulls, repoFullName: 'acme/demo', cfg: { buffer_minutes: 0, max_open_prs: null }, hasLbl: () => false, now: () => nowMs });
  assert.deepEqual(def.candidates.map(c => c.number), [1, 2]);

  // buffer_minutes: 30 holds back 5-min-old issue #2
  const buffered = selectTickCandidates({ openIssues, openPulls, repoFullName: 'acme/demo', cfg: { buffer_minutes: 30, max_open_prs: null }, hasLbl: () => false, now: () => nowMs });
  assert.deepEqual(buffered.candidates.map(c => c.number), [1]);

  // Optional max_open_prs: 1 pauses when 1 open PR exists
  const capped = selectTickCandidates({ openIssues, openPulls, repoFullName: 'acme/demo', cfg: { buffer_minutes: 0, max_open_prs: 1 }, hasLbl: () => false, now: () => nowMs });
  assert.equal(capped.cappedByMaxOpenPrs, true);
  assert.deepEqual(capped.candidates, []);
});

test('runParallelPool runs disjoint issues in parallel and defers overlapping file fences', async () => {
  const ran = [];
  const res = await runParallelPool({
    items: [
      { issue: 1, touchedFiles: ['src/a.mjs'] },
      { issue: 2, touchedFiles: ['src/b.mjs'] },
      { issue: 3, touchedFiles: ['src/a.mjs'] },
    ],
    limits: { maxParallel: 2, quotaBackoffMs: 0 },
    evaluateHeadroom: async ({ activeWorkers }) => ({ canSpawn: activeWorkers < 2, reasons: [] }),
    workerFn: async item => { ran.push(item.issue); return { ok: true, issue: item.issue }; },
  });
  assert.deepEqual(ran.sort(), [1, 2]);
  assert.equal(res.deferred.length, 1);
  assert.equal(res.deferred[0].item.issue, 3);
});

test('Bug #5 regression: parallel batch with zero ready items never double-processes triaged issues', async () => {
  const classified = [], processed = [];
  const res = await executeTickBatch({
    candidates: [{ number: 10 }, { number: 11 }],
    reqIssue: null, noPr: true, maxTriage: 5,
    limits: { maxParallel: 2, quotaBackoffMs: 0 },
    nextEligible: async c => ({ entry: { cand: c, issue: c.number } }),
    classifyEntry: async e => { classified.push(e.issue); return { ok: true, json: { bucket: 'out_of_scope', summary: 'external' } }; },
    processCandidate: async e => { processed.push(e.issue); e._triageItem = { issue: e.issue, status: 'out_of_scope' }; return { exitCode: 0, json: { ok: true, issue: e.issue, status: 'out_of_scope' } }; },
    shepherdOpenPr: async () => null,
    evalHr: async () => ({ canSpawn: true, reasons: [] }),
    repoFullName: 'acme/demo', effectiveMode: 'observe', log: () => {},
    makeReply: (code, msg, json) => ({ exitCode: code, stdout: msg, json }),
    asJson: true,
  });
  assert.equal(res.exitCode, 0);
  assert.equal(res.json.status, 'triaged-batch');
  assert.deepEqual(classified, [10, 11], 'each issue classified exactly once');
  assert.deepEqual(processed, [10, 11], 'each issue processed exactly once (zero double-processing)');
});
