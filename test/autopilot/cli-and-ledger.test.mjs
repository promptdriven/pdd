import '../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { appendLedgerEntry, formatDynamicPrBody, readLedger, runAutopilotCommand } from '../../src/autopilot/cli-and-ledger.mjs';

const makeRepo = (t, { isPdd = true } = {}) => {
  const root = mkdtempSync(join(tmpdir(), 'pdd-ap-e2e-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const repo = join(root, 'repo');
  mkdirSync(repo, { recursive: true });
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo });
  execFileSync('git', ['config', 'user.email', 't@example.com'], { cwd: repo });
  execFileSync('git', ['config', 'user.name', 't'], { cwd: repo });
  execFileSync('git', ['remote', 'add', 'origin', 'https://github.com/acme/demo.git'], { cwd: repo });
  writeFileSync(join(repo, 'src.mjs'), 'export const x = 1;\n', 'utf8');
  if (isPdd) {
    mkdirSync(join(repo, 'prompts'), { recursive: true });
    writeFileSync(join(repo, 'prompts', 'src.prompt.md'), '# Src\nOwn `src.mjs`.\n', 'utf8');
  }
  execFileSync('git', ['add', '-A'], { cwd: repo });
  execFileSync('git', ['commit', '-qm', 'init'], { cwd: repo });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: repo });
  return { root, repo, stateRoot: join(root, 'state'), runsDir: join(root, 'runs') };
};

test('Full Steps 1-7 pipeline in --no-pr mode: runs Prompt Space -> stacked PR 2 Code Space -> E2E -> Blind Review with ZERO GitHub writes and full audit bundle', async t => {
  const { root, repo, stateRoot, runsDir } = makeRepo(t, { isPdd: true });
  const env = { ...process.env, HOME: root, PDD_AUTOPILOT_RUNS_DIR: runsDir };
  const writeCalls = [];
  const ghApi = async ({ method, path }) => {
    if (method !== 'GET') writeCalls.push(`${method} ${path}`);
    if (path === 'repos/acme/demo') return { status: 200, data: { private: false } };
    if (path.startsWith('repos/acme/demo/issues/7/comments')) return { status: 200, data: [] };
    if (path === 'repos/acme/demo/issues/7') return { status: 200, data: { number: 7, state: 'open', title: 'Fix parser edge case', body: 'Parser fails on empty input', user: { login: 'alice' }, labels: [] } };
    if (path.includes('/collaborators/alice/permission')) return { status: 200, data: { permission: 'write', user: { login: 'alice' } } };
    if (path.includes('state=closed')) return { status: 200, data: [] };
    return { status: 200, data: [] };
  };
  const ghGraphql = async () => ({ data: { repository: { issue: { blockedBy: { nodes: [], pageInfo: { hasNextPage: false } } } } } });

  const stagesRun = [];
  const runStage = async ({ stage, worktreePath }) => {
    stagesRun.push(stage);
    if (stage === 'classify') return { ok: true, json: { bucket: 'ready', mode: 'bug', prompt_already_correct: false, touched_files: ['prompts/src.prompt.md', 'src.mjs'], summary: 'Fix empty input' } };
    if (stage === 'investigate-brief') return { ok: true, json: { outcome: 'ready', prompt_already_correct: false, touched_files: ['prompts/src.prompt.md', 'src.mjs'], appears_twice: { detected: false, occurrences: 1 }, brief_markdown: '## Root Cause\nEmpty input unchecked.' } };
    if (stage === 'prompt-space') {
      writeFileSync(join(worktreePath, 'prompts', 'src.prompt.md'), '# Src\nOwn `src.mjs`. Handle empty input.\n', 'utf8');
      execFileSync('git', ['add', '-A'], { cwd: worktreePath });
      execFileSync('git', ['commit', '-qm', 'prompt space update'], { cwd: worktreePath });
      return { ok: true, json: { outcome: 'ready', summary: 'Updated prompt for empty input' } };
    }
    if (stage === 'solve') {
      writeFileSync(join(worktreePath, 'src.mjs'), 'export const x = 2;\n', 'utf8');
      execFileSync('git', ['add', '-A'], { cwd: worktreePath });
      execFileSync('git', ['commit', '-qm', 'code space fix'], { cwd: worktreePath });
      return { ok: true, json: { outcome: 'solved', summary: 'Handled empty input cleanly.' } };
    }
    if (stage === 'verify-e2e') {
      return { ok: true, json: { verdict: 'PASS', surface: 'CLI binary', probes: [{ name: 'empty-input', passed: true }], not_proved: ['External webhook'], proof_markdown: '## Live E2E Proof\nPassed twice.\n\n### Not proved:\n- External webhook' } };
    }
    if (stage === 'review') {
      return { ok: true, json: { verdict: 'PASS', all_phases_complete: true, remaining_items: [], risk_tier: 'low', must_fix: [], findings: [] } };
    }
    return { ok: false, error: `unexpected stage ${stage}` };
  };

  const res = await runAutopilotCommand({
    subcommand: 'tick',
    flags: { '--issue': '7', '--no-pr': true, '--json': true },
    cwd: repo, env,
    deps: {
      stateRoot, ghApi, ghGraphql, runStage, availableProviders: ['claude', 'codex'],
      runVerifyGate: async ({ expectedHeadSha }) => ({ headSha: expectedHeadSha, passed: true, reviewBeforeExecRequired: false, checks: [{ name: 'pdd-lint', passed: true, exitCode: 0, summary: 'ok' }, { name: 'repo-tests', passed: true, exitCode: 0, summary: '12/12 pass' }] }),
    },
  });

  assert.equal(res.exitCode, 0, res.stderr);
  assert.equal(res.json.status, 'no-pr-complete');
  assert.equal(writeCalls.length, 0, 'ZERO GitHub write API calls allowed in --no-pr mode');
  assert.deepEqual(stagesRun, ['classify', 'investigate-brief', 'prompt-space', 'solve', 'verify-e2e', 'review']);

  // Verify complete local audit bundle under ~/.cache/pdd/runs/<repo>/<run-id>/
  const rd = res.json.runDir;
  for (const rel of ['issue.json', 'triage.json', 'brief.md', 'prompt-space.diff', 'pr-1-prompt-space.md', 'code-space.diff', 'verify-proof.md', 'review.json', 'pr-body.md', 'pr-metadata.json', 'would-be-github-writes.jsonl', 'summary.json']) {
    assert.ok(existsSync(join(rd, rel)), `Expected audit artifact ${rel} in ${rd}`);
  }
  const prBody = readFileSync(join(rd, 'pr-body.md'), 'utf8');
  assert.match(prBody, /Stacked on Prompt Space PR/);
  assert.match(prBody, /pdd lint.*PASS/);
  assert.match(prBody, /Not proved:.*External webhook/);
  assert.match(prBody, /Closes #7/);
  const writesLog = readFileSync(join(rd, 'would-be-github-writes.jsonl'), 'utf8');
  assert.match(writesLog, /reactions/);
  assert.match(writesLog, /git-push/);
  assert.match(writesLog, /open-pr/);

  // pdd autopilot logs reads back the run cleanly!
  const logsRes = await runAutopilotCommand({ subcommand: 'logs', flags: { '--json': true }, cwd: repo, env, deps: { stateRoot } });
  assert.equal(logsRes.exitCode, 0);
  assert.equal(logsRes.json.recentRuns.length, 1);
  assert.ok(logsRes.json.events.length >= 6);
});

test('Step 3 Appears Twice (ask_human vs auto_pr) and Step 4 k=0 pure-code fast path', async t => {
  const { root, repo, stateRoot, runsDir } = makeRepo(t, { isPdd: true });
  const env = { ...process.env, HOME: root, PDD_AUTOPILOT_RUNS_DIR: runsDir, PDD_AUTOPILOT_NO_PR: '1' };
  const ghApi = async ({ path }) => {
    if (path === 'repos/acme/demo') return { status: 200, data: { private: true } };
    if (path === 'repos/acme/demo/issues/9') return { status: 200, data: { number: 9, state: 'open', title: 'Regex false positive #3', body: 'Happened again', user: { login: 'alice' }, labels: [] } };
    if (path.includes('/collaborators/alice/permission')) return { status: 200, data: { permission: 'write', user: { login: 'alice' } } };
    return { status: 200, data: [] };
  };
  const ghGraphql = async () => ({ data: { repository: { issue: { blockedBy: { nodes: [], pageInfo: { hasNextPage: false } } } } } });

  // 1. Default appears_twice_action: ask_human pauses and records bounce-back comment
  const askRes = await runAutopilotCommand({
    subcommand: 'tick', flags: { '--issue': '9', '--json': true }, cwd: repo, env,
    deps: {
      stateRoot, ghApi, ghGraphql, availableProviders: ['claude'],
      runStage: async ({ stage }) => stage === 'classify'
        ? { ok: true, json: { bucket: 'needs_beef', mode: 'bug', touched_files: ['src.mjs'] } }
        : { ok: true, json: { outcome: 'ready', appears_twice: { detected: true, occurrences: 3, pattern: 'prose regex swamp' }, bounce_back_comment: 'Option A: AST redesign. Option B: patch.' } },
    },
  });
  assert.equal(askRes.exitCode, 0);
  assert.equal(askRes.json.status, 'appears-twice-ask-human');
  assert.match(readFileSync(join(askRes.json.runDir, 'would-be-github-writes.jsonl'), 'utf8'), /Option A: AST redesign/);

  // 2. k=0 pure-code fast path skips prompt-space stage completely!
  const k0Stages = [];
  const k0Res = await runAutopilotCommand({
    subcommand: 'tick', flags: { '--issue': '9', '--json': true }, cwd: repo, env,
    deps: {
      stateRoot, ghApi, ghGraphql, availableProviders: ['claude'],
      runStage: async ({ stage, worktreePath }) => {
        k0Stages.push(stage);
        if (stage === 'classify') return { ok: true, json: { bucket: 'ready', mode: 'bug', prompt_already_correct: true, touched_files: ['src.mjs'] } };
        if (stage === 'investigate-brief') return { ok: true, json: { outcome: 'ready', prompt_already_correct: true, appears_twice: { detected: false, occurrences: 1 }, brief_markdown: 'Prompt already right.' } };
        if (stage === 'solve') {
          writeFileSync(join(worktreePath, 'src.mjs'), 'export const x = 99;\n', 'utf8');
          execFileSync('git', ['add', '-A'], { cwd: worktreePath });
          execFileSync('git', ['commit', '-qm', 'k0 fix'], { cwd: worktreePath });
          return { ok: true, json: { outcome: 'solved', summary: 'Pure code fix' } };
        }
        if (stage === 'verify-e2e') return { ok: true, json: { verdict: 'PASS', surface: 'unit', probes: [], not_proved: [] } };
        if (stage === 'review') return { ok: true, json: { verdict: 'PASS', all_phases_complete: false, remaining_items: ['Follow-up metric'], risk_tier: 'low', must_fix: [], findings: [] } };
        return { ok: false };
      },
      runVerifyGate: async ({ expectedHeadSha }) => ({ headSha: expectedHeadSha, passed: true, reviewBeforeExecRequired: false, checks: [] }),
    },
  });
  assert.equal(k0Res.exitCode, 0);
  assert.equal(k0Stages.includes('prompt-space'), false, 'k=0 fast path MUST skip Prompt Space');
  assert.match(readFileSync(join(k0Res.json.runDir, 'pr-body.md'), 'utf8'), /Part of #9/);
});

test('Step 2 >30 issue cluster funnel triggers fast TOPIC-SHARDER then 6-bucket BACKLOG-PLANNER', async t => {
  const { root, repo, stateRoot, runsDir } = makeRepo(t, { isPdd: false });
  const env = { ...process.env, HOME: root, PDD_AUTOPILOT_RUNS_DIR: runsDir };
  const fakeIssues = Array.from({ length: 35 }, (_, i) => ({ number: i + 1, state: 'open', title: `Issue ${i + 1}`, body: 'details', labels: [] }));
  const ghApi = async () => ({ status: 200, data: fakeIssues });
  const stages = [];
  const res = await runAutopilotCommand({
    subcommand: 'cluster', flags: { '--no-pr': true, '--json': true }, cwd: repo, env,
    deps: {
      stateRoot, ghApi, availableProviders: ['claude'],
      runStage: async ({ stage }) => {
        stages.push(stage);
        if (stage === 'topic-shard') return { ok: true, json: { shards: [{ topic: 'cli', issues: fakeIssues.slice(0, 18).map(i => i.number) }, { topic: 'ui', issues: fakeIssues.slice(18).map(i => i.number) }] } };
        return { ok: true, json: { ready: [{ issue: 1 }], needs_beef: [], group_together: [], duplicate: [], conflict: [], out_of_scope: [{ issue: 35 }], dependencies: [] } };
      },
    },
  });
  assert.equal(res.exitCode, 0, res.stderr);
  assert.deepEqual(stages, ['topic-shard', 'cluster-1', 'cluster-2']);
  assert.ok(existsSync(join(res.json.runDir, 'triage.json')));
});

test('ledger append/read and dynamic PR body helper work cleanly', t => {
  const root = mkdtempSync(join(tmpdir(), 'pdd-ledger-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  appendLedgerEntry({ stateRoot: root, repoKey: 'acme/demo', entry: { event: 'tick', status: 'out-of-scope', issue: 5 } });
  const rows = readLedger({ stateRoot: root, repoKey: 'acme/demo' });
  assert.equal(rows.length, 1);
  assert.equal(rows[0].status, 'out-of-scope');
  const body = formatDynamicPrBody({ summary: 'Test', issueNumbers: [12], diffStats: { added: 10, removed: 4, files: 2 }, screenshots: ['before.png', 'after.png'], reviewJson: { all_phases_complete: true } });
  assert.match(body, /\+10 \/ -4 lines across 2 file\(s\)/);
  assert.match(body, /before\.png.*after\.png/);
  assert.match(body, /Closes #12/);
});
