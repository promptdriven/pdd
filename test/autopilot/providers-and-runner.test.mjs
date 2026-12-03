import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { defaultMachineConfig } from '../../src/autopilot/machine-config.mjs';
import { acquireProviderAccount } from '../../src/autopilot/account-pool-adapter.mjs';
import { assertValidProviderCommand, buildProviderInvocation, parseProviderOutput, resolveRoleProvider, selectReviewerProvider } from '../../src/autopilot/providers.mjs';
import { buildChildEnv, classifyRunnerFailure, createIssueWorktree, removeIssueWorktree, runBoundedProcess, runStageInWorktree } from '../../src/autopilot/workspace-runner.mjs';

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

test('Bug #3, #7, #8 regressions: GH_CONFIG_DIR isolation, noPr git push lock, effort & --add-dir flags, and prose-tolerant stdout JSON extraction', () => {
  const isoEnv = buildChildEnv({ baseEnv: { HOME: '/u/a', PATH: '/usr/bin' }, noPr: true });
  assert.equal(isoEnv.GH_CONFIG_DIR, '/nonexistent', 'child agents must never inherit ~/.config/gh/hosts.yml');
  assert.equal(isoEnv.PDD_AUTOPILOT_NO_PR, '1');
  assert.equal(isoEnv.GIT_CONFIG_VALUE_0, 'DISABLED');

  const codexInv = buildProviderInvocation({
    providerName: 'codex',
    providerConfig: { family: 'openai', cmd: ['codex', 'exec', '--full-auto', '-'], read_only_cmd: ['codex', 'exec', '--sandbox', 'read-only', '-'], prompt_via: 'stdin' },
    readOnly: false, effort: 'high', runDir: '/tmp/pdd-run-1', prompt: 'Build it',
  });
  assert.ok(codexInv.args.includes('-c') && codexInv.args.includes('model_reasoning_effort=high'));
  assert.ok(codexInv.args.includes('--add-dir') && codexInv.args.includes('/tmp/pdd-run-1'));

  const claudeInv = buildProviderInvocation({
    providerName: 'claude',
    providerConfig: { family: 'anthropic', cmd: ['claude', '-p'], read_only_cmd: ['claude', '-p', '--permission-mode', 'plan'], prompt_via: 'stdin' },
    readOnly: true, effort: 'xhigh', prompt: 'Review it',
  });
  assert.ok(claudeInv.args.includes('--effort') && claudeInv.args.includes('high'));
  assert.ok(claudeInv.args.includes('--no-session-persistence'));

  // Trailing commentary after fenced JSON block
  const fencedWithTail = parseProviderOutput({ providerName: 'claude', stdout: 'Here is my verdict:\n```json\n{"verdict":"PASS","all_phases_complete":true}\n```\nHope this helps!', exitCode: 0 });
  assert.equal(fencedWithTail.json.verdict, 'PASS');

  // Prose + bare balanced JSON + trailing text
  const bareWithProse = parseProviderOutput({ providerName: 'codex', stdout: 'Checked files.\n{"bucket":"ready","summary":"ok"}\nDone.', exitCode: 0 });
  assert.equal(bareWithProse.json.bucket, 'ready');

  // Claude stream-json assistant content array
  const streamOut = JSON.stringify({ type: 'assistant', message: { content: [{ type: 'text', text: 'Result:\n{"outcome":"ready","occurrences":2}\nThanks!' }] } });
  const parsedStream = parseProviderOutput({ providerName: 'claude', stdout: streamOut, exitCode: 0 });
  assert.equal(parsedStream.json.outcome, 'ready');
});

test('#155 regression: agy 1.5.22 stream-json parsing (step_update + nested result), --add-dir, --effort, and single-CLI observe review', () => {
  const agyCfg = {
    family: 'google',
    cmd: ['agy', '--input-format', 'text', '--output-format', 'stream-json', '--dangerously-skip-permissions'],
    read_only_cmd: ['agy', '--input-format', 'text', '--output-format', 'stream-json', '--mode', 'plan', '--sandbox'],
    prompt_via: 'stdin',
  };
  const inv = buildProviderInvocation({ providerName: 'agy', providerConfig: agyCfg, readOnly: true, effort: 'high', runDir: '/tmp/run-agy', prompt: 'Review diff' });
  assert.ok(inv.args.includes('--add-dir') && inv.args.includes('/tmp/run-agy'));
  assert.ok(inv.args.includes('--effort') && inv.args.includes('high'));
  assert.equal(inv.args.includes('--disable-slash-commands'), false);

  const agyStream = [
    JSON.stringify({ event: 'init', conversation_id: 'conv-1' }),
    JSON.stringify({ event: 'step_update', step_update: { step_type: 'agent_response', text_delta: 'Checked diff.\n' } }),
    JSON.stringify({ event: 'result', result: { status: 'success', num_turns: 3, usage: { input_tokens: 100, output_tokens: 50 }, response: 'Summary:\n```json\n{"verdict":"PASS","all_phases_complete":true,"risk_tier":"low","must_fix":[],"findings":[]}\n```\nAll clean!' } }),
  ].join('\n');
  const parsed = parseProviderOutput({ providerName: 'agy', stdout: agyStream, stderr: '', exitCode: 0 });
  assert.equal(parsed.ok, true);
  assert.equal(parsed.numTurns, 3);
  assert.equal(parsed.json.verdict, 'PASS');
  assert.equal(parsed.json.all_phases_complete, true);

  // Unrecovered denied_actions (empty JSON or error status) still fails closed
  const agyDenied = JSON.stringify({ event: 'result', result: { status: 'success', denied_actions: [{ tool: 'write_file' }], response: '{}' } });
  const parsedDenied = parseProviderOutput({ providerName: 'agy', stdout: agyDenied, stderr: '', exitCode: 0 });
  assert.equal(parsedDenied.ok, false);
  assert.equal(parsedDenied.status, 'denied');

  // #173 regression: soft-denied action where agent cleanly recovers (exitCode=0, no error frame, valid non-empty JSON) succeeds with warning
  const agyRecovered = JSON.stringify({ event: 'result', result: { status: 'success', denied_actions: [{ tool: 'Bash' }], response: '```json\n{"outcome":"ready","brief_markdown":"## Root Cause"}\n```' } });
  const parsedRec = parseProviderOutput({ providerName: 'agy', stdout: agyRecovered, stderr: '', exitCode: 0 });
  assert.equal(parsedRec.ok, true);
  assert.equal(parsedRec.status, 'ok');
  assert.equal(parsedRec.json.outcome, 'ready');
  assert.equal(parsedRec.deniedActions.length, 1);
  assert.ok(parsedRec.warnings.some(w => /soft-denied/i.test(w)));
});

test('#185 regression: createIssueWorktree shares untracked node_modules with clean git status (even with trailing slash in .gitignore) and safe removal', async t => {
  const root = makeTmp(t, 'pdd-wt-deps-');
  const repo = join(root, 'repo');
  mkdirSync(repo, { recursive: true });
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo });
  execFileSync('git', ['config', 'user.email', 't@example.com'], { cwd: repo });
  execFileSync('git', ['config', 'user.name', 't'], { cwd: repo });
  writeFileSync(join(repo, '.gitignore'), 'node_modules/\n', 'utf8');
  writeFileSync(join(repo, 'index.mjs'), 'export const ok = true;\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: repo });
  execFileSync('git', ['commit', '-qm', 'init'], { cwd: repo });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: repo });

  // Create untracked node_modules in source repo
  mkdirSync(join(repo, 'node_modules', 'demo-pkg'), { recursive: true });
  writeFileSync(join(repo, 'node_modules', 'demo-pkg', 'index.js'), 'module.exports = 42;\n', 'utf8');

  const wtRoot = join(root, 'worktrees');
  const wt = await createIssueWorktree({ repoRoot: repo, baseRef: 'main', issueNumber: 77, worktreeRoot: wtRoot });
  assert.ok(existsSync(join(wt.worktreePath, 'node_modules', 'demo-pkg', 'index.js')), 'node_modules must be accessible in worktree');
  const dirty = execFileSync('git', ['status', '--porcelain'], { cwd: wt.worktreePath, encoding: 'utf8' }).trim();
  assert.equal(dirty, '', 'symlinked node_modules must NOT dirty git status');

  await removeIssueWorktree({ repoRoot: repo, worktreePath: wt.worktreePath, worktreeRoot: wtRoot });
  assert.ok(existsSync(join(repo, 'node_modules', 'demo-pkg', 'index.js')), 'removing worktree must NEVER delete source repo node_modules');
});

test('#196 regression: runStageInWorktree auto-retries once without --effort when agy rejects unsupported effort on current model', async t => {
  const dir = makeTmp(t, 'pdd-effort-retry-');
  const seenArgvs = [];
  const fakeSpawn = (bin, args) => {
    seenArgvs.push([bin, ...args]);
    const handlers = {};
    const mkStream = () => ({ on: (ev, fn) => { handlers[`s_${ev}`] = fn; } });
    const stdoutCbs = [], stderrCbs = [], closeCbs = [];
    const child = {
      pid: 99999,
      stdin: { write: () => {}, end: () => {}, on: () => {} },
      stdout: { on: (ev, fn) => { if (ev === 'data') stdoutCbs.push(fn); } },
      stderr: { on: (ev, fn) => { if (ev === 'data') stderrCbs.push(fn); } },
      on: (ev, fn) => { if (ev === 'close') closeCbs.push(fn); },
      kill: () => {},
    };
    setImmediate(() => {
      if (args.includes('--effort')) {
        stderrCbs.forEach(fn => fn('invalid model selection (--model "" --effort "medium"): --effort is not supported for the current model\n'));
        closeCbs.forEach(fn => fn(1, null));
      } else {
        stdoutCbs.forEach(fn => fn(`${JSON.stringify({ event: 'result', result: { status: 'success', response: '{"outcome":"solved","summary":"Recovered without --effort"}' } })}\n`));
        closeCbs.forEach(fn => fn(0, null));
      }
    });
    void mkStream; void handlers;
    return child;
  };
  const res = await runStageInWorktree({
    stage: 'solve', worktreePath: dir, providerName: 'agy',
    providerConfig: { family: 'google', cmd: ['agy', '--input-format', 'text', '--output-format', 'stream-json', '--dangerously-skip-permissions'], read_only_cmd: ['agy', '--mode', 'plan'], prompt_via: 'stdin' },
    readOnly: false, effort: 'medium', prompt: 'Fix it', stateRoot: join(dir, 'state'),
    accountAdapter: { acquireProviderAccount: async () => ({ status: 'none' }), releaseProviderAccount: async () => {} },
    spawnFn: fakeSpawn,
  });
  assert.equal(res.ok, true);
  assert.equal(res.json.outcome, 'solved');
  assert.equal(seenArgvs.length, 2, 'must auto-retry once without burning a repair round');
  assert.equal(seenArgvs[0].includes('--effort'), true);
  assert.equal(seenArgvs[1].includes('--effort'), false);

  // #226 regression: buildChildEnv appends existing ~/.cargo/bin and ~/.local/bin when missing from PATH
  const homeDir = makeTmp(t, 'pdd-home-bins-');
  const cargoBin = join(homeDir, '.cargo', 'bin'), localBin = join(homeDir, '.local', 'bin');
  mkdirSync(cargoBin, { recursive: true });
  mkdirSync(localBin, { recursive: true });
  const envOut = buildChildEnv({ baseEnv: { HOME: homeDir, PATH: '/usr/bin:/bin' } });
  assert.ok(envOut.PATH.split(':').includes(cargoBin), '#226: ~/.cargo/bin must be appended to child PATH');
  assert.ok(envOut.PATH.split(':').includes(localBin), '#226: ~/.local/bin must be appended to child PATH');
});
