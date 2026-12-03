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

test('Full Steps 1-7 pipeline in --no-pr mode: real read-only GraphQL passes through, Prompt Space runs verify + prompt_space_only blind review, ZERO GitHub writes', async t => {
  const { root, repo, stateRoot, runsDir } = makeRepo(t, { isPdd: true });
  const env = { ...process.env, HOME: root, PDD_AUTOPILOT_RUNS_DIR: runsDir };
  const nonReadOnlyCalls = [];
  let readOnlyGqlCalls = 0;

  // NOTE: Intentionally do NOT inject deps.ghGraphql so Bug #1 (real makeGhClient read-only GraphQL in --no-pr mode) is exercised!
  const ghApi = async ({ method, path, body }) => {
    if (path === 'graphql') {
      if (/^\s*mutation\b/i.test(String(body?.query ?? ''))) nonReadOnlyCalls.push(`GQL MUTATION`);
      else readOnlyGqlCalls += 1;
      return { status: 200, data: { data: { repository: { issue: { blockedBy: { nodes: [], pageInfo: { hasNextPage: false } } } } } } };
    }
    if (method !== 'GET') nonReadOnlyCalls.push(`${method} ${path}`);
    if (path === 'repos/acme/demo') return { status: 200, data: { private: false } };
    if (path.startsWith('repos/acme/demo/issues/7/comments')) return { status: 200, data: [] };
    if (path === 'repos/acme/demo/issues/7') return { status: 200, data: { number: 7, state: 'open', title: 'Fix parser edge case', body: 'Parser fails on empty input', user: { login: 'alice' }, labels: [] } };
    if (path.includes('/collaborators/alice/permission')) return { status: 200, data: { permission: 'write', user: { login: 'alice' } } };
    if (path.includes('state=closed')) return { status: 200, data: [] };
    return { status: 200, data: [] };
  };

  const stagesRun = [];
  const promptChecks = [];
  const runStage = async ({ stage, worktreePath, readOnly, prompt, payload, noPr, effort }) => {
    stagesRun.push(stage);
    assert.equal(noPr, true, `${stage} must receive noPr: true`);
    if (readOnly) {
      assert.match(prompt, /Do NOT write or modify any files/, `read-only stage ${stage} must not tell agent to write files`);
      assert.doesNotMatch(prompt, /Write your final structured JSON object to:/);
    }
    if (stage === 'classify') {
      assert.equal(effort, 'low');
      return { ok: true, json: { bucket: 'ready', mode: 'bug', prompt_already_correct: false, touched_files: ['prompts/src.prompt.md', 'src.mjs'], summary: 'Fix empty input' } };
    }
    if (stage === 'investigate-brief') {
      assert.equal(effort, 'high');
      return { ok: true, json: { outcome: 'ready', prompt_already_correct: false, touched_files: ['prompts/src.prompt.md', 'src.mjs'], appears_twice: { detected: false, occurrences: 1 }, brief_markdown: '## Root Cause\nEmpty input unchecked.' } };
    }
    if (stage === 'prompt-space') {
      writeFileSync(join(worktreePath, 'prompts', 'src.prompt.md'), '# Src\nOwn `src.mjs`. Handle empty input.\n', 'utf8');
      execFileSync('git', ['add', '-A'], { cwd: worktreePath });
      execFileSync('git', ['commit', '-qm', 'prompt space update'], { cwd: worktreePath });
      return { ok: true, json: { outcome: 'ready', summary: 'Updated prompt for empty input' } };
    }
    if (stage === 'prompt-space-review') {
      promptChecks.push(payload.prompt_space_only);
      return { ok: true, json: { verdict: 'PASS', all_phases_complete: false, remaining_items: ['Code Space'], risk_tier: 'medium', must_fix: [], findings: [], not_proved: ['Runtime integration deferred to Code Space PR 2'] } };
    }
    if (stage === 'solve') {
      writeFileSync(join(worktreePath, 'src.mjs'), 'export const x = 2;\n', 'utf8');
      execFileSync('git', ['add', '-A'], { cwd: worktreePath });
      execFileSync('git', ['commit', '-qm', 'code space fix'], { cwd: worktreePath });
      return { ok: true, json: { outcome: 'solved', summary: 'Handled empty input cleanly.' } };
    }
    if (stage === 'verify-e2e') {
      return { ok: true, json: { verdict: 'PASS', surface: 'CLI binary', probes: [{ name: 'empty-input', passed: true }], not_proved: ['External webhook'], proof_markdown: '## Live E2E Proof\nPassed twice.' } };
    }
    if (stage === 'review') {
      promptChecks.push(payload.prompt_space_only);
      return { ok: true, json: { verdict: 'PASS', all_phases_complete: true, remaining_items: [], risk_tier: 'low', must_fix: [], findings: [] } };
    }
    return { ok: false, error: `unexpected stage ${stage}` };
  };

  let verifyCalls = 0;
  const verifyRepoTestsFlags = [];
  const res = await runAutopilotCommand({
    subcommand: 'tick',
    flags: { '--issue': '7', '--no-pr': true, '--json': true },
    cwd: repo, env,
    deps: {
      stateRoot, ghApi, runStage, availableProviders: ['claude', 'codex'],
      runVerifyGate: async ({ expectedHeadSha, runRepoTests }) => {
        verifyCalls += 1;
        verifyRepoTestsFlags.push(runRepoTests ?? true);
        return { headSha: expectedHeadSha, passed: true, reviewBeforeExecRequired: false, checks: [{ name: 'pdd-lint', passed: true, exitCode: 0, summary: 'ok' }, { name: 'repo-tests', passed: true, exitCode: 0, summary: '12/12 pass' }] };
      },
    },
  });

  assert.equal(res.exitCode, 0, res.stderr);
  assert.equal(res.json.status, 'no-pr-complete');
  assert.equal(nonReadOnlyCalls.length, 0, 'ZERO GitHub write API calls allowed in --no-pr mode');
  assert.ok(readOnlyGqlCalls >= 1, 'Read-only GraphQL query must pass through in --no-pr mode');
  assert.deepEqual(stagesRun, ['classify', 'investigate-brief', 'prompt-space', 'prompt-space-review', 'solve', 'verify-e2e', 'review']);
  assert.deepEqual(promptChecks, [true, false], 'Prompt Space blind review sets prompt_space_only=true; Code Space sets false');
  assert.equal(verifyCalls, 2, 'runVerifyGate must run for BOTH Prompt Space and Code Space');
  assert.deepEqual(verifyRepoTestsFlags, [false, true], 'Prompt Space skips Code-Space repo-tests; Code Space runs them');

  const rd = res.json.runDir;
  for (const rel of ['issue.json', 'triage.json', 'brief.md', 'prompt-space.diff', 'prompt-space-review.json', 'pr-1-prompt-space.md', 'code-space.diff', 'verify-proof.md', 'review.json', 'pr-body.md', 'pr-metadata.json', 'would-be-github-writes.jsonl', 'summary.json']) {
    assert.ok(existsSync(join(rd, rel)), `Expected audit artifact ${rel} in ${rd}`);
  }
  const pr1Body = readFileSync(join(rd, 'pr-1-prompt-space.md'), 'utf8');
  assert.match(pr1Body, /Runtime integration deferred to Code Space PR 2/, '#196: PR 1 must preserve prompt-space-review not_proved');
  const prBody = readFileSync(join(rd, 'pr-body.md'), 'utf8');
  assert.match(prBody, /Stacked on Prompt Space PR/);
  assert.match(prBody, /Closes #7/);

  // Test logs --follow streams events cleanly
  let followBuf = '';
  const followRes = await runAutopilotCommand({
    subcommand: 'logs', flags: { '--follow': true }, cwd: repo, env,
    deps: { stateRoot, stdout: { write: s => { followBuf += s; } }, followPollMs: 5, followMaxPolls: 2, followStop: () => true },
  });
  assert.equal(followRes.exitCode, 0);
  assert.match(followBuf, /Following run/);
  assert.match(followBuf, /prompt-space-review/);
});

test('Bug #4 regression: shepherdOpenPr resolves PR reviewThreads GraphQL cleanly and passes no_pr to LAND.md', async t => {
  const { root, repo, stateRoot, runsDir } = makeRepo(t, { isPdd: false });
  const env = { ...process.env, HOME: root, PDD_AUTOPILOT_RUNS_DIR: runsDir };
  const headSha = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: repo, encoding: 'utf8' }).trim();
  execFileSync('git', ['update-ref', 'refs/remotes/origin/feat/open-pr', headSha], { cwd: repo });

  const ghApi = async ({ path, body }) => {
    if (path === 'repos/acme/demo') return { status: 200, data: { private: true } };
    if (path.startsWith('repos/acme/demo/issues?state=open')) return { status: 200, data: [] };
    if (path.startsWith('repos/acme/demo/pulls?state=open')) {
      return { status: 200, data: [{ number: 55, state: 'open', draft: false, merged: false, base: { ref: 'main' }, head: { ref: 'feat/open-pr', sha: headSha } }] };
    }
    if (path === 'graphql') {
      if (String(body?.query).includes('reviewThreads')) {
        return { status: 200, data: { data: { repository: { pullRequest: { reviewThreads: { nodes: [{ id: 'T1', isResolved: false, comments: { nodes: [{ id: 'C1', body: 'Please rename helper', author: { login: 'alice' } }] } }] } } } } } };
      }
      return { status: 200, data: { data: { repository: { pullRequests: { nodes: [] } } } } };
    }
    if (path.includes('/collaborators/alice/permission')) return { status: 200, data: { permission: 'write', user: { login: 'alice' } } };
    return { status: 200, data: [] };
  };

  let landPayload = null;
  const res = await runAutopilotCommand({
    subcommand: 'tick', flags: { '--no-pr': true, '--json': true }, cwd: repo, env,
    deps: {
      stateRoot, ghApi, availableProviders: ['claude'],
      runStage: async ({ stage, payload }) => {
        if (stage === 'land') { landPayload = payload; return { ok: true, json: { outcome: 'landed', actions: ['Renamed helper'] } }; }
        return { ok: false };
      },
    },
  });
  assert.equal(res.exitCode, 0, res.stderr);
  assert.equal(res.json.stage, 'land');
  assert.equal(res.json.prNumber, 55);
  assert.equal(landPayload.no_pr, true);
  assert.equal(landPayload.pr.unresolved_threads.length, 1);
});

test('Step 3 Appears Twice (ask_human) and Step 4 k=0 pure-code fast path', async t => {
  const { root, repo, stateRoot, runsDir } = makeRepo(t, { isPdd: true });
  const env = { ...process.env, HOME: root, PDD_AUTOPILOT_RUNS_DIR: runsDir, PDD_AUTOPILOT_NO_PR: '1' };
  const ghApi = async ({ path }) => {
    if (path === 'graphql') return { status: 200, data: { data: { repository: { issue: { blockedBy: { nodes: [], pageInfo: { hasNextPage: false } } } } } } };
    if (path === 'repos/acme/demo') return { status: 200, data: { private: true } };
    if (path === 'repos/acme/demo/issues/9') return { status: 200, data: { number: 9, state: 'open', title: 'Regex false positive #3', body: 'Happened again', user: { login: 'alice' }, labels: [] } };
    if (path.includes('/collaborators/alice/permission')) return { status: 200, data: { permission: 'write', user: { login: 'alice' } } };
    return { status: 200, data: [] };
  };

  const askRes = await runAutopilotCommand({
    subcommand: 'tick', flags: { '--issue': '9', '--json': true }, cwd: repo, env,
    deps: {
      stateRoot, ghApi, availableProviders: ['claude'],
      runStage: async ({ stage }) => stage === 'classify'
        ? { ok: true, json: { bucket: 'needs_beef', mode: 'bug', touched_files: ['src.mjs'] } }
        : { ok: true, json: { outcome: 'ready', appears_twice: { detected: true, occurrences: 3, pattern: 'prose regex swamp' }, bounce_back_comment: 'Option A: AST redesign. Option B: patch.' } },
    },
  });
  assert.equal(askRes.exitCode, 0);
  assert.equal(askRes.json.status, 'appears-twice-ask-human');

  const k0Stages = [];
  const k0Res = await runAutopilotCommand({
    subcommand: 'tick', flags: { '--issue': '9', '--json': true }, cwd: repo, env,
    deps: {
      stateRoot, ghApi, availableProviders: ['claude'],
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
  assert.equal(k0Stages.includes('prompt-space'), false);
  assert.match(readFileSync(join(k0Res.json.runDir, 'pr-body.md'), 'utf8'), /Part of #9/);
});

test('Step 2 >30 issue cluster funnel triggers fast TOPIC-SHARDER then parallel 6-bucket BACKLOG-PLANNER shards', async t => {
  const { root, repo, stateRoot, runsDir } = makeRepo(t, { isPdd: false });
  const env = { ...process.env, HOME: root, PDD_AUTOPILOT_RUNS_DIR: runsDir };
  const fakeIssues = Array.from({ length: 35 }, (_, i) => ({ number: i + 1, state: 'open', title: `Issue ${i + 1}`, body: 'details', labels: [] }));
  const ghApi = async () => ({ status: 200, data: fakeIssues });
  const stages = [], seenIssues = new Set();
  let inFlight = 0, maxConcurrent = 0;
  const res = await runAutopilotCommand({
    subcommand: 'cluster', flags: { '--no-pr': true, '--json': true }, cwd: repo, env,
    deps: {
      stateRoot, ghApi, availableProviders: ['claude'],
      runStage: async ({ stage, payload }) => {
        stages.push(stage);
        if (stage === 'topic-shard') {
          // Intentionally omit issue #35 to verify automatic rescue into smallest shard
          return { ok: true, json: { shards: [{ topic: 'cli', issues: fakeIssues.slice(0, 18).map(i => i.number) }, { topic: 'ui', issues: fakeIssues.slice(18, 34).map(i => i.number) }] } };
        }
        inFlight += 1;
        maxConcurrent = Math.max(maxConcurrent, inFlight);
        for (const it of payload.open_issues ?? []) seenIssues.add(it.number);
        await new Promise(r => setTimeout(r, 20));
        inFlight -= 1;
        return { ok: true, json: { ready: [{ issue: 1 }], needs_beef: [], group_together: [], duplicate: [], conflict: [], out_of_scope: [{ issue: 35 }], dependencies: [] } };
      },
    },
  });
  assert.equal(res.exitCode, 0, res.stderr);
  assert.deepEqual(stages, ['topic-shard', 'cluster-1', 'cluster-2']);
  assert.equal(maxConcurrent, 2, '#196: read-only cluster shards must execute concurrently');
  assert.equal(seenIssues.size, 35, '#196: omitted shard issue must be rescued automatically');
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

test('#167 regressions: read-only sandbox rule, recent_commits/repo_files snapshot, stage stdout/stderr logs, and error in failure JSON', async t => {
  const { root, repo, stateRoot, runsDir } = makeRepo(t);
  const env = { ...process.env, HOME: root, PDD_AUTOPILOT_RUNS_DIR: runsDir };
  const ghApi = async ({ method, path }) => {
    assert.equal(method, 'GET');
    if (path === 'repos/acme/demo') return { status: 200, data: { private: true } };
    if (path.includes('/issues/99/comments')) return { status: 200, data: [] };
    if (path.includes('/issues/99')) return { status: 200, data: { number: 99, state: 'open', title: 'Test failure error surface', body: 'Details', user: { login: 'alice' }, labels: [] } };
    return { status: 200, data: [] };
  };
  const ghGraphql = async () => ({ data: { repository: { issue: { blockedBy: { nodes: [], pageInfo: { hasNextPage: false } } } } } });
  let seenPrompt = '', seenPayload = null, seenEffort = '';
  const res = await runAutopilotCommand({
    subcommand: 'tick', flags: { '--issue': '99', '--no-pr': true, '--json': true }, cwd: repo, env,
    deps: {
      stateRoot, ghApi, ghGraphql, availableProviders: ['agy'],
      runStage: async ({ prompt, payload, effort }) => {
        seenPrompt = prompt;
        seenPayload = payload;
        seenEffort = effort;
        return { ok: false, error: 'provider denied 1 action(s)', stdout: '{"event":"result","token":"ghp_1234567890abcdef1234567890abcdef1234"}', stderr: 'soft-denying tool confirmation Bash', json: null };
      },
    },
  });
  assert.equal(res.exitCode, 1);
  assert.equal(res.json.ok, false);
  assert.match(res.json.error, /provider denied 1 action\(s\)/);
  assert.equal(seenEffort, 'low', 'single-issue classify must run with fast/low effort');
  assert.match(seenPrompt, /NEVER call run_command, Bash/i);
  assert.ok(Array.isArray(seenPayload.recent_commits) && seenPayload.recent_commits.length >= 1, 'recent_commits populated in input.json');
  assert.ok(Array.isArray(seenPayload.repo_files) && seenPayload.repo_files.includes('src.mjs'), 'repo_files populated in input.json');

  const stageDir = join(res.json.runDir, 'stages', 'classify');
  const savedStdout = readFileSync(join(stageDir, 'stdout.log'), 'utf8');
  const savedStderr = readFileSync(join(stageDir, 'stderr.log'), 'utf8');
  assert.doesNotMatch(savedStdout, /ghp_/, 'stdout.log must be redacted');
  assert.match(savedStderr, /soft-denying tool confirmation Bash/);

  // Every read-only playbook must enforce the no-Bash sandbox rule and stdout-only JSON output
  const roPlaybooks = ['ISSUE-CLASSIFIER.md', 'ISSUE-BEEFER.md', 'BACKLOG-PLANNER.md', 'TOPIC-SHARDER.md', 'REVIEW.md', 'INVESTIGATE.md'];
  for (const name of roPlaybooks) {
    const text = readFileSync(join(process.cwd(), 'src', 'autopilot', 'playbooks', name), 'utf8');
    assert.match(text, /NEVER.*run_command.*Bash/i, `${name} must forbid run_command/Bash`);
    assert.match(text, /stdout only/i, `${name} must instruct stdout-only JSON`);
    assert.doesNotMatch(text, /Required JSON Output \(`out\.json`\)/, `${name} must not contradict stdout-only`);
  }
});
