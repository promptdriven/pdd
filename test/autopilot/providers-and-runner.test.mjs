import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { defaultMachineConfig } from '../../src/autopilot/machine-config.mjs';
import { acquireProviderAccount } from '../../src/autopilot/account-pool-adapter.mjs';
import { assertValidProviderCommand, buildProviderInvocation, parseProviderOutput, resolveRoleProvider, selectReviewerProvider } from '../../src/autopilot/providers.mjs';
import { buildChildEnv, classifyRunnerFailure, createIssueWorktree, removeIssueWorktree, runBoundedProcess } from '../../src/autopilot/workspace-runner.mjs';

const makeTmp = (t, prefix) => {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
};

test('providers: per-role routing, cross-family vs single-CLI fresh observe review, and ephemeral flags', () => {
  const mc = defaultMachineConfig({ profile: 'laptop', detectedClis: [{ name: 'claude', family: 'anthropic' }, { name: 'codex', family: 'openai' }] });
  const wfCfg = {
    mode: 'observe',
    allow_same_family_in_observe: true,
    require_cross_family_in_auto: true,
    providers: {
      default: 'claude',
      reviewer: '',
      claude: { family: 'anthropic', cmd: ['claude', '-p'], read_only_cmd: ['claude', '-p', '--permission-mode', 'plan'], prompt_via: 'stdin' },
      codex: { family: 'openai', cmd: ['codex', 'exec'], read_only_cmd: ['codex', 'exec', '--sandbox', 'read-only'], prompt_via: 'stdin' },
    },
  };
  assert.equal(resolveRoleProvider({ role: 'builder', machineConfig: mc, workflowConfig: wfCfg }).providerName, 'claude');
  assert.equal(resolveRoleProvider({ role: 'reviewer', machineConfig: mc, workflowConfig: wfCfg }).providerName, 'codex');

  // 2+ CLIs -> picks cross-family reviewer automatically
  const cross = selectReviewerProvider({ providersConfig: wfCfg, builderName: 'claude', mode: 'auto', availableProviders: ['claude', 'codex'] });
  assert.equal(cross.reviewerName, 'codex');
  assert.equal(cross.crossFamily, true);

  // Single CLI -> allowed in observe with fresh context; blocked by default in auto
  const singleObs = selectReviewerProvider({ providersConfig: wfCfg, builderName: 'claude', mode: 'observe', availableProviders: ['claude'] });
  assert.equal(singleObs.reviewerName, 'claude');
  assert.equal(singleObs.crossFamily, false);
  assert.throws(() => selectReviewerProvider({ providersConfig: wfCfg, builderName: 'claude', mode: 'auto', availableProviders: ['claude'] }), err => err.code === 'cross_family_reviewer_required');

  // User-overridable auto single-CLI when require_cross_family_in_auto: false
  const singleAutoOverride = selectReviewerProvider({ providersConfig: { ...wfCfg, require_cross_family_in_auto: false }, builderName: 'claude', mode: 'auto', availableProviders: ['claude'] });
  assert.equal(singleAutoOverride.reviewerName, 'claude');

  // Ephemeral flags auto-injected for blind review
  const claudeInv = buildProviderInvocation({ providerName: 'claude', providerConfig: wfCfg.providers.claude, readOnly: true, ephemeral: true, prompt: 'Review diff' });
  assert.ok(claudeInv.args.includes('--no-session-persistence'));
  const codexInv = buildProviderInvocation({ providerName: 'codex', providerConfig: wfCfg.providers.codex, readOnly: true, ephemeral: true, prompt: 'Review diff' });
  assert.ok(codexInv.args.includes('--ephemeral'));

  assert.throws(() => assertValidProviderCommand('agy', ['agy', '--mode', 'plan', '--disable-slash-commands']), err => err.code === 'forbidden_agy_flags');
});

test('providers: Anthropic-harness out.json file handoff takes precedence over stdout scraping', t => {
  const dir = makeTmp(t, 'pdd-outjson-');
  const outPath = join(dir, 'out.json');
  writeFileSync(outPath, JSON.stringify({ verdict: 'PASS', all_phases_complete: true, findings: [] }), 'utf8');
  const parsed = parseProviderOutput({ providerName: 'claude', stdout: 'noisy log line\nnot json', stderr: '', exitCode: 0, outJsonPath: outPath });
  assert.equal(parsed.ok, true);
  assert.equal(parsed.json.verdict, 'PASS');
  assert.equal(parsed.json.all_phases_complete, true);
});

test('workspace-runner: strips secrets from child env, stacks Code Space on Prompt Space worktree, and reaps process groups', async t => {
  const childEnv = buildChildEnv({
    baseEnv: { HOME: '/u/a', PATH: '/usr/bin', GH_TOKEN: 'ghp_secret', ANTHROPIC_API_KEY: 'sk-ant', CLAUDECODE: '1', CUSTOM_SECRET: 'xyz' },
    providerEnv: { CODEX_HOME: '/tmp/cx', CLAUDE_CONFIG_DIR: '/tmp/cl' },
    providerName: 'codex',
  });
  assert.equal(childEnv.HOME, '/u/a');
  assert.equal(childEnv.CODEX_HOME, '/tmp/cx');
  assert.equal(childEnv.GH_TOKEN, undefined);
  assert.equal(childEnv.ANTHROPIC_API_KEY, undefined);
  assert.equal(childEnv.CLAUDE_CONFIG_DIR, undefined);
  assert.equal(childEnv.CLAUDECODE, undefined);
  assert.equal(childEnv.CUSTOM_SECRET, undefined);

  // Stacked PR 2 Code Space worktree off PR 1 Prompt Space commit
  const root = makeTmp(t, 'pdd-wt-');
  const repo = join(root, 'repo');
  mkdirSync(repo, { recursive: true });
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo });
  execFileSync('git', ['config', 'user.email', 't@example.com'], { cwd: repo });
  execFileSync('git', ['config', 'user.name', 't'], { cwd: repo });
  writeFileSync(join(repo, 'a.txt'), 'v1\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: repo });
  execFileSync('git', ['commit', '-qm', 'init'], { cwd: repo });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: repo });

  const wtRoot = join(root, 'worktrees');
  const wt1 = await createIssueWorktree({ repoRoot: repo, baseRef: 'main', issueNumber: 12, worktreeRoot: wtRoot });
  writeFileSync(join(wt1.worktreePath, 'spec.md'), 'prompt space\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: wt1.worktreePath });
  execFileSync('git', ['commit', '-qm', 'prompt space'], { cwd: wt1.worktreePath });
  const pr1Sha = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: wt1.worktreePath, encoding: 'utf8' }).trim();

  const wt2 = await createIssueWorktree({ repoRoot: repo, baseRef: 'main', stackOnRef: pr1Sha, branchPrefix: 'pdd/code', dirPrefix: 'code', issueNumber: 12, worktreeRoot: wtRoot });
  assert.equal(wt2.baseSha, pr1Sha);
  assert.ok(existsSync(join(wt2.worktreePath, 'spec.md')), 'Stacked PR 2 worktree must inherit PR 1 commit');

  await removeIssueWorktree({ repoRoot: repo, worktreePath: wt2.worktreePath, worktreeRoot: wtRoot });
  await removeIssueWorktree({ repoRoot: repo, worktreePath: wt1.worktreePath, worktreeRoot: wtRoot });

  // OS process-group reaping on timeout (SIGTERM -> SIGKILL)
  const proc = await runBoundedProcess(process.execPath, ['-e', 'setInterval(() => {}, 1000)'], { cwd: root, env: process.env, timeoutMs: 120, stallTimeoutMs: 120, graceMs: 50 });
  assert.equal(proc.timedOut, true);
  assert.equal(classifyRunnerFailure({ timedOut: true }).bucket, 'cap');
});

test('account-pool-adapter: hard blocks Codex reset-credit accounts unconditionally', async () => {
  const res = await acquireProviderAccount({
    providerConfig: { account_pool: 'codex' },
    accounts: [{ id: 'cx-reset', kind: 'codex', credits: true }, { id: 'cx-reset-2', kind: 'codex', allowReset: true }],
    now: 1_000_000,
    ports: { readPoolCooldowns: () => ({}) },
  });
  assert.equal(res.status, 'all_cooling');
  assert.equal(res.skippedCreditCount, 2);
  assert.equal(res.lease, null);
});
