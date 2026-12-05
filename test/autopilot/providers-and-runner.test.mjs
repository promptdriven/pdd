import test from 'node:test';
import assert from 'node:assert/strict';
import { EventEmitter } from 'node:events';
import { execFileSync } from 'node:child_process';
import {
  existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, statSync, symlinkSync, writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';

import { loadWorkflow } from '../../src/autopilot/workflow-loader.mjs';
import {
  assertValidProviderCommand,
  buildProviderInvocation,
  parseProviderOutput,
  runProvider,
  selectReviewerProvider,
} from '../../src/autopilot/providers.mjs';
import {
  acquireProviderAccount,
  releaseProviderAccount,
} from '../../src/autopilot/account-pool-adapter.mjs';
import {
  buildChildEnv,
  classifyRunnerFailure,
  createIssueWorktree,
  removeIssueWorktree,
  runStageInWorktree,
} from '../../src/autopilot/workspace-runner.mjs';

function makeTempDir(t, prefix = 'pdd-ap-m3-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function gitRun(cwd, args) {
  return execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', ...args], {
    cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'],
  });
}

function createRepoWithRemote(t) {
  const root = makeTempDir(t, 'pdd-ap-wt-');
  const bare = join(root, 'remote.git');
  const local = join(root, 'repo');
  const worktrees = join(root, 'worktrees');
  mkdirSync(bare, { recursive: true });
  mkdirSync(local, { recursive: true });
  gitRun(bare, ['init', '--bare', '--initial-branch=main']);
  gitRun(local, ['init', '--initial-branch=main']);
  gitRun(local, ['remote', 'add', 'origin', bare]);
  writeFileSync(join(local, 'README.md'), 'base\n', 'utf8');
  gitRun(local, ['add', 'README.md']);
  gitRun(local, ['commit', '-m', 'init']);
  gitRun(local, ['push', '-u', 'origin', 'main']);
  const originSha = gitRun(local, ['rev-parse', 'origin/main']).trim();
  // Create a local unpushed commit + dirty working file so tests verify origin/main pinning
  writeFileSync(join(local, 'LOCAL_ONLY.txt'), 'unpushed\n', 'utf8');
  gitRun(local, ['add', 'LOCAL_ONLY.txt']);
  gitRun(local, ['commit', '-m', 'local ahead']);
  writeFileSync(join(local, 'DIRTY.txt'), 'dirty\n', 'utf8');
  return { root, bare, local, worktrees, originSha };
}

function waitForFile(filePath, timeoutMs = 3000) {
  const deadline = Date.now() + timeoutMs;
  while (Date.now() < deadline) {
    if (existsSync(filePath)) {
      const content = readFileSync(filePath, 'utf8').trim();
      if (content) return content;
    }
    Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 20);
  }
  return '';
}

function isPidAlive(pid) {
  try { process.kill(pid, 0); return true; } catch (e) { return e?.code !== 'ESRCH'; }
}

const BUNDLED_CONFIG = loadWorkflow({ cwd: tmpdir(), gitExec: () => null }).config;

// ---------------------------------------------------------------------------
// S1: Provider command validation & cross-family reviewer selection
// ---------------------------------------------------------------------------

test('S1: assertValidProviderCommand validates safe commands and blocks shell/agy hazards', () => {
  assert.deepEqual(assertValidProviderCommand('agy', BUNDLED_CONFIG.providers.agy.cmd), BUNDLED_CONFIG.providers.agy.cmd);
  assert.deepEqual(assertValidProviderCommand('agy', BUNDLED_CONFIG.providers.agy.read_only_cmd), BUNDLED_CONFIG.providers.agy.read_only_cmd);
  assert.deepEqual(assertValidProviderCommand('gemini', ['gemini', '-p', '', '--output-format', 'json']), ['gemini', '-p', '', '--output-format', 'json']);
  assert.deepEqual(assertValidProviderCommand('custom', ['my-agent', '--prompt', '{prompt_file}']), ['my-agent', '--prompt', '{prompt_file}']);
  // Non-agy provider may combine --mode plan and --disable-slash-commands
  assert.deepEqual(assertValidProviderCommand('custom', ['custom-cli', '--mode', 'plan', '--disable-slash-commands']), ['custom-cli', '--mode', 'plan', '--disable-slash-commands']);

  // Reject shell strings, empty argv, control chars, whitespace in argv[0], {prompt_file} in argv[0]
  assert.throws(() => assertValidProviderCommand('agy', 'agy --mode plan'), { code: 'invalid_provider_command' });
  assert.throws(() => assertValidProviderCommand('agy', []), { code: 'invalid_provider_command' });
  assert.throws(() => assertValidProviderCommand('agy', [123]), { code: 'invalid_provider_command' });
  assert.throws(() => assertValidProviderCommand('agy', ['agy --mode plan']), { code: 'invalid_provider_command' });
  assert.throws(() => assertValidProviderCommand('agy', ['agy', 'ok\nbad']), { code: 'invalid_provider_command' });
  assert.throws(() => assertValidProviderCommand('custom', ['{prompt_file}', '--flag']), { code: 'invalid_provider_command' });
  assert.throws(() => assertValidProviderCommand('custom', ['env', 'FOO=1', '{prompt_file}']), { code: 'invalid_provider_command' });
  assert.throws(() => assertValidProviderCommand('custom', ['env', 'FOO=1']), { code: 'invalid_provider_command' });

  // Reject agy --mode plan + --disable-slash-commands across flag styles and env wrappers
  const badAgyCommands = [
    ['agy', '--mode', 'plan', '--disable-slash-commands'],
    ['agy', '--mode=plan', '--disable-slash-commands'],
    ['agy', '--MODE', 'PLAN', '--disable-slash-commands=true'],
    ['/usr/local/bin/agy', '--mode=plan', '--disable-slash-commands'],
    ['C:\\tools\\agy.exe', '--mode', 'plan', '--disable-slash-commands'],
    ['env', 'FOO=1', 'agy', '--mode', 'plan', '--disable-slash-commands'],
    ['env', '-i', '--unset', 'BAR', 'agy', '--mode=plan', '--disable-slash-commands'],
    ['env', '-S', 'agy --mode plan --disable-slash-commands'],
    ['env', '--split-string=agy --mode=plan --disable-slash-commands=1'],
    ['env', 'env', 'A=1', '/bin/agy', '--mode', 'plan', '--disable-slash-commands'],
  ];
  for (const argv of badAgyCommands) {
    assert.throws(() => assertValidProviderCommand('agy', argv), { code: 'forbidden_agy_flags' }, `Expected rejection for ${JSON.stringify(argv)}`);
  }
  // Even under custom alias name, unwrapped agy binary is still blocked
  assert.throws(() => assertValidProviderCommand('google-alias', ['env', 'agy', '--mode=plan', '--disable-slash-commands']), { code: 'forbidden_agy_flags' });
});

test('S1: selectReviewerProvider enforces cross-family in auto and clean-context rules in observe', () => {
  // Works directly with full M1 loadWorkflow().config
  const autoPick = selectReviewerProvider({ providersConfig: BUNDLED_CONFIG, builderName: 'agy', mode: 'auto' });
  assert.equal(autoPick.crossFamily, true);
  assert.notEqual(autoPick.provider.family, 'google');
  assert.equal(autoPick.reason, 'auto-cross-family');

  // Auto mode strictly refuses same-family even when allow_same_family_in_observe: true
  assert.throws(() => selectReviewerProvider({
    providersConfig: { ...BUNDLED_CONFIG, mode: 'auto', allow_same_family_in_observe: true },
    builderName: 'agy',
    availableProviders: ['agy', 'gemini'],
  }), { code: 'cross_family_reviewer_required' });

  // Auto mode strictly refuses single-provider setup
  assert.throws(() => selectReviewerProvider({
    providersConfig: BUNDLED_CONFIG.providers,
    builderName: 'agy',
    mode: 'auto',
    availableProviders: ['agy'],
    allowSameFamilyInObserve: true,
  }), { code: 'cross_family_reviewer_required' });

  // Explicit cross-family reviewer works in auto
  const explicitCross = selectReviewerProvider({
    providersConfig: { ...BUNDLED_CONFIG.providers, reviewer: 'codex' },
    builderName: 'agy',
    mode: 'auto',
    availableProviders: ['agy', 'codex'],
  });
  assert.equal(explicitCross.reviewerName, 'codex');
  assert.equal(explicitCross.crossFamily, true);
  assert.equal(explicitCross.reason, 'configured-cross-family');

  // Explicit same-family reviewer (agy + gemini, both google) refused in observe without opt-in
  assert.throws(() => selectReviewerProvider({
    providersConfig: { ...BUNDLED_CONFIG.providers, reviewer: 'gemini' },
    builderName: 'agy',
    mode: 'observe',
    availableProviders: ['agy', 'gemini'],
  }), { code: 'cross_family_reviewer_required' });

  // Explicit same-family reviewer permitted in observe with allow_same_family_in_observe: true
  const observeSameExplicit = selectReviewerProvider({
    providersConfig: { ...BUNDLED_CONFIG, mode: 'observe', allow_same_family_in_observe: true, providers: { ...BUNDLED_CONFIG.providers, reviewer: 'gemini' } },
    builderName: 'agy',
    availableProviders: ['agy', 'gemini'],
  });
  assert.equal(observeSameExplicit.reviewerName, 'gemini');
  assert.equal(observeSameExplicit.crossFamily, false);
  assert.equal(observeSameExplicit.reason, 'observe-same-family-allowed');

  // Single-provider observe permits clean-context same-family session recording crossFamily: false
  const singleObserve = selectReviewerProvider({
    providersConfig: BUNDLED_CONFIG,
    builderName: 'agy',
    mode: 'observe',
    availableProviders: ['agy'],
  });
  assert.equal(singleObserve.reviewerName, 'agy');
  assert.equal(singleObserve.crossFamily, false);
  assert.equal(singleObserve.reason, 'observe-single-provider');

  // Observe prefers cross-family when available even if allow_same_family_in_observe: true
  const observePrefersCross = selectReviewerProvider({
    providersConfig: BUNDLED_CONFIG,
    builderName: 'agy',
    mode: 'observe',
    allowSameFamilyInObserve: true,
    availableProviders: ['agy', 'claude'],
  });
  assert.equal(observePrefersCross.reviewerName, 'claude');
  assert.equal(observePrefersCross.crossFamily, true);

  // Unavailable configured reviewer & invalid inputs fail closed
  assert.throws(() => selectReviewerProvider({ providersConfig: { ...BUNDLED_CONFIG.providers, reviewer: 'codex' }, builderName: 'agy', availableProviders: ['agy'] }), { code: 'reviewer_unavailable' });
  assert.throws(() => selectReviewerProvider({ providersConfig: BUNDLED_CONFIG, mode: 'yolo' }), { code: 'invalid_mode' });
  assert.throws(() => selectReviewerProvider({ providersConfig: BUNDLED_CONFIG, availableProviders: 'agy' }), { code: 'invalid_available_providers' });
});

// ---------------------------------------------------------------------------
// S2: Invocation builder, output parsers & real node provider execution
// ---------------------------------------------------------------------------

test('S2: buildProviderInvocation handles stdin, file (0600), flag splicing, and cleanup', (t) => {
  const dir = makeTempDir(t, 'pdd-ap-inv-');

  // Rejects empty/whitespace prompt (prevents agy interactive TUI hang)
  assert.throws(() => buildProviderInvocation({ providerName: 'agy', providerConfig: BUNDLED_CONFIG.providers.agy, prompt: '   \n\t ' }), { code: 'empty_prompt' });

  // agy write vs read-only, --model & --log-file injected only for agy
  const agyRo = buildProviderInvocation({
    providerName: 'agy',
    providerConfig: BUNDLED_CONFIG.providers.agy,
    readOnly: true,
    prompt: 'Inspect repo',
    modelOverride: 'gemini-2.5-pro',
    logFilePath: join(dir, 'agy.log'),
  });
  assert.equal(agyRo.bin, 'agy');
  assert.ok(agyRo.args.includes('--mode') && agyRo.args.includes('plan'));
  assert.ok(!agyRo.args.includes('--disable-slash-commands'));
  assert.ok(agyRo.args.includes('--model') && agyRo.args.includes('gemini-2.5-pro'));
  assert.ok(agyRo.args.includes('--log-file'));
  assert.equal(agyRo.stdinText, 'Inspect repo');
  assert.equal(agyRo.promptFileToCleanup, null);

  // codex splices --model and extraArgs BEFORE trailing "-" and ignores logFilePath
  const codexInv = buildProviderInvocation({
    providerName: 'codex',
    providerConfig: BUNDLED_CONFIG.providers.codex,
    prompt: 'Fix bug',
    modelOverride: 'gpt-5',
    logFilePath: join(dir, 'ignored.log'),
  });
  assert.equal(codexInv.bin, 'codex');
  assert.equal(codexInv.args.at(-1), '-');
  assert.equal(codexInv.args[codexInv.args.indexOf('--model') + 1], 'gpt-5');
  assert.ok(!codexInv.args.includes('--log-file'));

  // claude splices --settings extraArgs cleanly
  const claudeInv = buildProviderInvocation({
    providerName: 'claude',
    providerConfig: BUNDLED_CONFIG.providers.claude,
    prompt: 'Review diff',
    extraArgs: ['--settings', join(dir, 'settings.json')],
  });
  assert.ok(claudeInv.args.includes('--settings'));

  // gemini preserves empty string argument after -p
  const geminiInv = buildProviderInvocation({
    providerName: 'gemini',
    providerConfig: BUNDLED_CONFIG.providers.gemini,
    readOnly: true,
    prompt: 'Summarize',
  });
  assert.equal(geminiInv.args[geminiInv.args.indexOf('-p') + 1], '');

  // custom prompt_via: 'file' writes 0600 file with no shell interpolation
  const trickyPrompt = 'Fix $(echo pwned); `id` && "quotes"';
  const fileInv = buildProviderInvocation({
    providerName: 'acme',
    providerConfig: {
      family: 'custom',
      cmd: ['acme-cli', '--prompt-file', '{prompt_file}', '--json'],
      read_only_cmd: ['acme-cli', '--ro', '--file={prompt_file}'],
      prompt_via: 'file',
      account_pool: 'none',
    },
    readOnly: true,
    prompt: trickyPrompt,
    tempDir: dir,
  });
  assert.equal(fileInv.stdinText, '');
  assert.ok(fileInv.promptFileToCleanup && existsSync(fileInv.promptFileToCleanup));
  assert.equal(statSync(fileInv.promptFileToCleanup).mode & 0o777, 0o600);
  assert.equal(readFileSync(fileInv.promptFileToCleanup, 'utf8'), trickyPrompt);
  assert.equal(fileInv.args[1], `--file=${fileInv.promptFileToCleanup}`);
  rmSync(fileInv.promptFileToCleanup, { force: true });

  // Symlink promptFilePath rejected via O_NOFOLLOW
  const realFile = join(dir, 'target.txt');
  const linkFile = join(dir, 'link.txt');
  writeFileSync(realFile, 'orig', 'utf8');
  symlinkSync(realFile, linkFile);
  assert.throws(() => buildProviderInvocation({
    providerName: 'acme',
    providerConfig: { family: 'custom', cmd: ['acme', '{prompt_file}'], read_only_cmd: ['acme', '{prompt_file}'], prompt_via: 'file' },
    prompt: 'hello',
    promptFilePath: linkFile,
  }));

  // Post-validation failure cleans up generated temp file
  const failTarget = join(dir, 'should-clean.txt');
  assert.throws(() => buildProviderInvocation({
    providerName: 'agy',
    providerConfig: { family: 'google', cmd: ['agy', '--mode', 'plan', '{prompt_file}'], read_only_cmd: ['agy', '--mode', 'plan', '{prompt_file}'], prompt_via: 'file' },
    prompt: 'hello',
    promptFilePath: failTarget,
    extraArgs: ['--disable-slash-commands'],
  }), { code: 'forbidden_agy_flags' });
  assert.equal(existsSync(failTarget), false);
});

test('S2: parseProviderOutput handles agy, codex, claude, gemini, custom, denied_actions, and last JSON', () => {
  // Verified agy 1.5.18 NDJSON with multi-turn prose + earlier JSON + last fenced JSON
  const agyStdout = [
    JSON.stringify({ event: 'init', conversation_id: 'conv-1', init: { model: 'gemini-2.5-pro', permission_mode: 'plan' } }),
    JSON.stringify({ event: 'step_update', step_update: { conversation_id: 'conv-1', step_index: 1, step_type: 'tool', text_delta: 'ignored tool output' } }),
    JSON.stringify({ event: 'step_update', step_update: { conversation_id: 'conv-1', step_index: 2, step_type: 'agent_response', text_delta: 'Thinking...' } }),
    JSON.stringify({
      event: 'result',
      result: {
        conversation_id: 'conv-1',
        status: 'SUCCESS',
        response: 'Turn 1 draft:\n```json\n{"verdict":"OLD"}\n```\nTurn 2 final:\n```json\n{"verdict":"PASS","findings":[]}\n```',
        num_turns: 3,
        usage: { input_tokens: 1200, output_tokens: 300, thinking_tokens: 150, cache_read_tokens: 400, total_tokens: 2050 },
        denied_actions: [],
      },
    }),
  ].join('\n');
  const agyRes = parseProviderOutput({ providerName: 'agy', stdout: agyStdout, stderr: '', exitCode: 0 });
  assert.equal(agyRes.ok, true);
  assert.equal(agyRes.conversationId, 'conv-1');
  assert.equal(agyRes.numTurns, 3);
  assert.deepEqual(agyRes.json, { verdict: 'PASS', findings: [] });
  assert.deepEqual(agyRes.usage, { input_tokens: 1200, output_tokens: 300, thinking_tokens: 150, cache_read_tokens: 400, total_tokens: 2050, cost_usd: null });

  // Unfenced multi-turn prose with stray unclosed "{" still extracts LAST valid JSON object
  const strayRes = parseProviderOutput({
    providerName: 'custom',
    stdout: 'Note: { unclosed brace\nFirst {"step":1}\nFinal answer: {"step":2,"ok":true}',
    exitCode: 0,
  });
  assert.equal(strayRes.ok, true);
  assert.deepEqual(strayRes.json, { step: 2, ok: true });

  // agy denied_actions fails closed even when exitCode === 0 and status === SUCCESS
  const deniedRes = parseProviderOutput({
    providerName: 'agy',
    stdout: JSON.stringify({ event: 'result', result: { status: 'SUCCESS', response: 'Done', num_turns: 1, denied_actions: [{ tool: 'write_file', reason: 'sandbox' }] } }),
    exitCode: 0,
  });
  assert.equal(deniedRes.ok, false);
  assert.equal(deniedRes.status, 'denied');
  assert.equal(deniedRes.deniedActions.length, 1);

  // agy "--mode plan has no effect" warning fails closed & redacts embedded secret
  const planWarnRes = parseProviderOutput({
    providerName: 'agy',
    stdout: JSON.stringify({ event: 'result', result: { status: 'SUCCESS', response: '{"ok":true}' } }),
    stderr: 'warning: --mode plan has no effect while slash command expansion is disabled. token=ghp_1234567890abcdef1234567890abcdef1234',
    exitCode: 0,
  });
  assert.equal(planWarnRes.ok, false);
  assert.equal(planWarnRes.status, 'plan_mode_ignored');
  assert.equal(planWarnRes.warnings.length, 1);
  assert.ok(!planWarnRes.warnings[0].includes('ghp_1234567890'));

  // codex --json NDJSON sums multi-turn usage and counts turns
  const codexStdout = [
    JSON.stringify({ type: 'thread.started', thread_id: 'thr-9' }),
    JSON.stringify({ type: 'item.completed', item: { type: 'agent_message', text: 'Working...' } }),
    JSON.stringify({ type: 'turn.completed', usage: { input_tokens: 100, cached_input_tokens: 20, output_tokens: 40, reasoning_output_tokens: 10 } }),
    JSON.stringify({ type: 'item.completed', item: { type: 'agent_message', text: '{"verdict":"PASS"}' } }),
    JSON.stringify({ type: 'turn.completed', usage: { input_tokens: 50, cached_input_tokens: 5, output_tokens: 25, reasoning_output_tokens: 5 } }),
  ].join('\n');
  const codexRes = parseProviderOutput({ providerName: 'codex', stdout: codexStdout, exitCode: 0 });
  assert.equal(codexRes.ok, true);
  assert.equal(codexRes.conversationId, 'thr-9');
  assert.equal(codexRes.numTurns, 2);
  assert.deepEqual(codexRes.json, { verdict: 'PASS' });
  assert.equal(codexRes.usage.input_tokens, 150);
  assert.equal(codexRes.usage.cache_read_tokens, 25);
  assert.equal(codexRes.usage.thinking_tokens, 15);

  // claude JSON with structured_output & total_cost_usd
  const claudeRes = parseProviderOutput({
    providerName: 'claude',
    stdout: JSON.stringify({
      type: 'result', subtype: 'success', is_error: false, session_id: 'cl-7', num_turns: 4,
      result: 'ok', structured_output: { verdict: 'FAIL', findings: [{ file: 'a.mjs', line: 3 }] },
      usage: { input_tokens: 300, output_tokens: 90, cache_read_input_tokens: 50 }, total_cost_usd: 0.125,
    }),
    exitCode: 0,
  });
  assert.equal(claudeRes.ok, true);
  assert.equal(claudeRes.conversationId, 'cl-7');
  assert.equal(claudeRes.numTurns, 4);
  assert.equal(claudeRes.usage.cost_usd, 0.125);
  assert.equal(claudeRes.json.verdict, 'FAIL');

  // gemini stream-json delta reassembly + stats.models token normalization
  const geminiStdout = [
    JSON.stringify({ type: 'init', session_id: 'gem-2' }),
    JSON.stringify({ type: 'message', role: 'assistant', content: '{"class":', delta: true }),
    JSON.stringify({ type: 'message', role: 'assistant', content: '"ready"}', delta: true }),
    JSON.stringify({ type: 'result', status: 'success', stats: { models: { 'gemini-2.5-pro': { tokens: { prompt: 80, candidates: 20, thoughts: 15, cached: 10, total: 125 } } } } }),
  ].join('\n');
  const geminiRes = parseProviderOutput({ providerName: 'gemini', stdout: geminiStdout, exitCode: 0 });
  assert.equal(geminiRes.ok, true);
  assert.equal(geminiRes.conversationId, 'gem-2');
  assert.deepEqual(geminiRes.json, { class: 'ready' });
  assert.equal(geminiRes.usage.total_tokens, 125);
});

test('S2: runProvider executes real node child processes for stdin and 0600 file prompts with cleanup', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-runp-');

  // Real unmocked node child reading stdin and emitting agy NDJSON
  const stdinScript = "let d='';process.stdin.on('data',c=>d+=c);process.stdin.on('end',()=>{console.log(JSON.stringify({event:'result',result:{conversation_id:'live-1',status:'SUCCESS',response:JSON.stringify({echo:d.trim()}),num_turns:1,usage:{input_tokens:10,output_tokens:5,total_tokens:15},denied_actions:[]}}));});";
  const r1 = await runProvider({
    providerName: 'agy',
    providerConfig: { family: 'google', cmd: [process.execPath, '-e', stdinScript], read_only_cmd: [process.execPath, '-e', stdinScript], prompt_via: 'stdin' },
    prompt: 'hello real provider',
    cwd: dir,
    timeoutMs: 5000,
  });
  assert.equal(r1.ok, true);
  assert.deepEqual(r1.json, { echo: 'hello real provider' });
  assert.equal(r1.conversationId, 'live-1');

  // Real unmocked node child reading {prompt_file}, verifying 0600 mode, and confirming post-run unlink
  const seenFile = join(dir, 'seen-prompt-path.txt');
  const fileScript = `const fs=require('fs');const p=process.argv[1];const mode=fs.statSync(p).mode&0o777;fs.writeFileSync(${JSON.stringify(seenFile)},p);console.log(JSON.stringify({mode,text:fs.readFileSync(p,'utf8')}));`;
  const r2 = await runProvider({
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', fileScript, '{prompt_file}'], read_only_cmd: [process.execPath, '-e', fileScript, '{prompt_file}'], prompt_via: 'file' },
    prompt: 'file prompt body',
    cwd: dir,
    timeoutMs: 5000,
  });
  assert.equal(r2.ok, true);
  assert.equal(r2.json.mode, 0o600);
  assert.equal(r2.json.text, 'file prompt body');
  const usedPath = readFileSync(seenFile, 'utf8').trim();
  assert.equal(existsSync(usedPath), false, 'promptFileToCleanup must be removed in finally');

  // Synchronous spawnFn error still removes promptFileToCleanup in finally
  const leakPath = join(dir, 'cleanup-on-throw.txt');
  await assert.rejects(() => runProvider({
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: ['custom', '{prompt_file}'], read_only_cmd: ['custom', '{prompt_file}'], prompt_via: 'file' },
    prompt: 'must clean',
    promptFilePath: leakPath,
    spawnFn: () => { throw new Error('boom spawn'); },
  }), /boom spawn/);
  assert.equal(existsSync(leakPath), false);

  // Redacts secret in stderr on failure
  const secretScript = "console.error('leak ghp_aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa');process.exit(1);";
  const r3 = await runProvider({
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', secretScript], read_only_cmd: [process.execPath, '-e', secretScript], prompt_via: 'stdin' },
    prompt: 'trigger error',
    cwd: dir,
    timeoutMs: 5000,
  });
  assert.equal(r3.ok, false);
  assert.ok(!r3.stderr.includes('ghp_aaaa'));
  assert.ok(!r3.error.includes('ghp_aaaa'));
});

// ---------------------------------------------------------------------------
// S3: Account pool adapter & credit/reset hard block
// ---------------------------------------------------------------------------

test('S3: acquireProviderAccount hard-blocks credit/reset accounts and recovers on live clock', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-pool-');
  const stateRoot = join(dir, 'state');
  const homeA = join(dir, 'codex-a');
  mkdirSync(stateRoot, { recursive: true });
  mkdirSync(homeA, { recursive: true });

  // account_pool: 'none' or '' bypasses pooling
  const noneRes = await acquireProviderAccount({ providerConfig: { account_pool: 'none' }, env: { HOME: dir } });
  assert.equal(noneRes.status, 'none');
  assert.equal(noneRes.lease, null);
  assert.equal(noneRes.skippedCreditCount, 0);

  // Real pool.json on disk with credits, allowReset, allow_reset, and 1 clean account
  const poolFile = join(dir, 'pool.json');
  writeFileSync(poolFile, JSON.stringify({
    reset: 'never',
    logins: [
      { id: 'c1', kind: 'codex', credits: true },
      { id: 'c2', kind: 'codex', allowReset: true },
      { id: 'c3', kind: 'codex', allow_reset: true },
      { id: 'clean-1', kind: 'codex', codexHome: homeA },
    ],
  }), 'utf8');
  const probed = [];
  const t0 = 1_700_000_000_000;
  const okRes = await acquireProviderAccount({
    providerConfig: { account_pool: 'codex' },
    env: { HOME: dir },
    poolPath: poolFile,
    stateRoot,
    now: t0,
    ports: {
      probeLogin: login => { probed.push(login.id); return { ok: true }; },
      readCodexLimits: async () => ({ state: 'ok' }),
    },
  });
  assert.equal(okRes.status, 'ok');
  assert.equal(okRes.skippedCreditCount, 3);
  assert.deepEqual(probed, ['clean-1']);
  assert.equal(okRes.env.CODEX_HOME, homeA);

  // Rate-limiting release persists disk cooldown; cooling blocks at t0 + 1000, recovers at t0 + 30m
  const rel1 = await releaseProviderAccount(okRes.lease, { rateLimited: true, reason: 'http_429', now: t0 });
  assert.equal(rel1.released, true);
  assert.equal(rel1.recordedCooldown, true);
  // Idempotent second release is a no-op
  const relDup = await releaseProviderAccount(okRes.lease, { rateLimited: true, now: t0 });
  assert.equal(relDup.released, false);

  const coolingRes = await acquireProviderAccount({
    providerConfig: { account_pool: 'codex' },
    env: { HOME: dir },
    poolPath: poolFile,
    stateRoot,
    now: t0 + 1000,
    ports: { probeLogin: () => ({ ok: true }), readCodexLimits: async () => ({ state: 'ok' }) },
  });
  assert.equal(coolingRes.status, 'all_cooling');
  assert.equal(coolingRes.skippedCreditCount, 3);

  // Live clock advances past 30m cooldown -> automatically recovers!
  const recoveredRes = await acquireProviderAccount({
    providerConfig: { account_pool: 'codex' },
    env: { HOME: dir },
    poolPath: poolFile,
    stateRoot,
    now: () => t0 + 30 * 60 * 1000,
    ports: { probeLogin: () => ({ ok: true }), readCodexLimits: async () => ({ state: 'ok' }) },
  });
  assert.equal(recoveredRes.status, 'ok');
  assert.equal(recoveredRes.lease.accountId, 'clean-1');

  // Pool with ONLY credit/reset accounts refuses with 0 probes
  let probeCalled = false;
  const creditOnly = await acquireProviderAccount({
    providerConfig: { account_pool: 'codex' },
    env: { HOME: dir },
    pool: { configured: true, logins: [{ id: 'r1', kind: 'codex', allow_reset: true }, { id: 'r2', kind: 'codex', credits: true }] },
    stateRoot,
    now: t0,
    ports: { probeLogin: () => { probeCalled = true; return { ok: true }; } },
  });
  assert.equal(creditOnly.status, 'all_cooling');
  assert.equal(creditOnly.skippedCreditCount, 2);
  assert.equal(probeCalled, false);

  // Inline cooling.until > now blocks, <= now recovers
  const inlineCool = await acquireProviderAccount({
    providerConfig: { account_pool: 'agy' },
    env: { HOME: dir },
    pool: { configured: true, logins: [{ id: 'a1', kind: 'agy', cooling: { until: t0 + 5000 } }] },
    now: t0 + 4999,
    ports: { probeLogin: () => ({ ok: true }) },
  });
  assert.equal(inlineCool.status, 'all_cooling');
  const inlineExpired = await acquireProviderAccount({
    providerConfig: { account_pool: 'agy' },
    env: { HOME: dir },
    pool: { configured: true, logins: [{ id: 'a1', kind: 'agy', cooling: { until: t0 + 5000 } }] },
    now: t0 + 5000,
    ports: { probeLogin: () => ({ ok: true }) },
  });
  assert.equal(inlineExpired.status, 'ok');
});

test('S3: Cloud pool skips credit accounts, releases skipped leases, and cleans real overlays in finally', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-cloud-');
  const overlayDir = join(dir, 'claude-overlay');
  mkdirSync(overlayDir, { recursive: true });
  const settingsPath = join(overlayDir, 'settings.json');
  writeFileSync(settingsPath, '{"env":{}}', 'utf8');

  const releasedLeases = [];
  const usageReports = [];
  let leaseCalls = 0;

  const res = await acquireProviderAccount({
    providerConfig: { account_pool: 'claude' },
    env: { HOME: dir },
    now: 1_700_000_000_000,
    ports: {
      isCloudAccountsActive: () => true,
      leaseCloudAccount: async ({ skipAccountIds }) => {
        leaseCalls += 1;
        if (leaseCalls === 1) return { state: 'leased', account: { account_id: 'cred-1', credits: true }, lease: { lease_id: 'L-cred-1' } };
        if (leaseCalls === 2) {
          assert.ok(skipAccountIds.includes('cred-1'));
          return { state: 'leased', account: { account_id: 'rst-2', allow_reset: true }, lease: { lease_id: 'L-rst-2' } };
        }
        assert.ok(skipAccountIds.includes('rst-2'));
        return { state: 'leased', account: { account_id: 'good-3', provider: 'claude' }, lease: { lease_id: 'L-good-3' } };
      },
      releaseCloudLease: async id => {
        releasedLeases.push(id);
        if (id === 'L-good-3') throw new Error('release failed ghp_bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb');
      },
      reportCloudAccountUsage: async (accId, rep) => { usageReports.push({ accId, rep }); },
      prepareCloudStepExecution: () => ({
        env: { HOME: dir, ANTHROPIC_BASE_URL: 'https://gw.example', PDD_CLOUD_STEP_ISOLATED: '1' },
        extraArgs: ['--settings', settingsPath],
        overlayDir,
        cleanup: () => rmSync(overlayDir, { recursive: true, force: true }),
      }),
    },
  });

  assert.equal(res.status, 'ok');
  assert.equal(res.skippedCreditCount, 2);
  assert.deepEqual(releasedLeases, ['L-cred-1', 'L-rst-2']);
  assert.deepEqual(res.extraArgs, ['--settings', settingsPath]);
  assert.equal(existsSync(overlayDir), true);

  // Release reports usage, attempts lease release (no replacement lease!), cleans overlay in finally, redacts error
  const rel = await releaseProviderAccount(res.lease, { rateLimited: true, reason: 'HTTP 429', now: 1_700_000_001_000 });
  assert.equal(rel.released, false, 'released must reflect failure when releaseCloudLease throws');
  assert.equal(rel.recordedCooldown, true);
  assert.equal(rel.cleanedOverlay, true);
  assert.equal(existsSync(overlayDir), false, 'overlay dir must be deleted even when releaseCloudLease throws');
  assert.equal(usageReports.length, 1);
  assert.ok(releasedLeases.includes('L-good-3'));
  assert.equal(leaseCalls, 3, 'releaseProviderAccount must NEVER acquire a replacement Cloud lease');
  assert.ok(rel.error && !rel.error.includes('ghp_bbbb'));

  // Null lease is safe no-op
  assert.deepEqual(await releaseProviderAccount(null), { released: false, cleanedOverlay: false, recordedCooldown: false });
});

// ---------------------------------------------------------------------------
// S4: buildChildEnv strict dual allowlist & secret stripping
// ---------------------------------------------------------------------------

test('S4: buildChildEnv preserves safe runtime/scoped vars and strips secrets/harness markers from both envs', () => {
  const pollutedBase = {
    HOME: '/Users/alice',
    PATH: '/usr/bin:/bin',
    USER: 'alice',
    LOGNAME: 'alice',
    SHELL: '/bin/zsh',
    TMPDIR: '/var/tmp',
    LANG: 'en_US.UTF-8',
    LC_ALL: 'en_US.UTF-8',
    TERM: 'xterm-256color',
    COLORTERM: 'truecolor',
    TZ: 'UTC',
    XDG_CONFIG_HOME: '/Users/alice/.config',
    XDG_SECRET_TOKEN: 'must-strip',
    HTTP_PROXY: 'http://127.0.0.1:8080',
    https_proxy: 'http://127.0.0.1:8443',
    NO_PROXY: 'localhost',
    ALL_PROXY: 'socks5://127.0.0.1:1080',
    SSL_CERT_FILE: '/etc/ssl/cert.pem',
    SSL_CERT_DIR: '/etc/ssl/certs',
    NODE_EXTRA_CA_CERTS: '/etc/ssl/extra.pem',
    // Secrets & harness markers to strip unconditionally:
    GH_TOKEN: 'ghp_secret1',
    GITHUB_TOKEN: 'ghp_secret2',
    GITHUB_PAT: 'github_pat_secret3',
    GH_ENTERPRISE_TOKEN: 'secret4',
    GITHUB_ACTIONS: 'true',
    PDD_API_TOKEN: 'pdd_secret',
    NPM_TOKEN: 'npm_secret',
    NODE_AUTH_TOKEN: 'node_secret',
    AWS_SECRET_ACCESS_KEY: 'aws_secret',
    SLACK_BOT_TOKEN: 'xoxb-secret',
    DISCORD_WEBHOOK_URL: 'https://discord.com/api/webhooks/1/abc',
    SSH_AUTH_SOCK: '/tmp/ssh.sock',
    BASH_ENV: '/tmp/evil.sh',
    LD_PRELOAD: '/tmp/evil.so',
    DYLD_INSERT_LIBRARIES: '/tmp/evil.dylib',
    NODE_OPTIONS: '--require=/tmp/evil.js',
    PDD_TEST_ENV_LEAK: '1',
    CLAUDECODE: '1',
    CLAUDE_CODE_ENTRYPOINT: 'cli',
    CLAUDE_CODE_OAUTH_TOKEN: 'oauth_secret',
    CODEX_THREAD_ID: 'thr-123',
    CODEX_SANDBOX_NETWORK_DISABLED: '1',
    GEMINI_CLI_SESSION_ID: 'gem-123',
    AGY_SESSION_ID: 'agy-123',
    HERDR_RUN_ID: 'herdr-123',
    OPENAI_API_KEY: 'sk-openai',
    ANTHROPIC_API_KEY: 'sk-ant',
    GEMINI_API_KEY: 'gem-key',
    GOOGLE_API_KEY: 'goog-key',
    GOOGLE_APPLICATION_CREDENTIALS: '/tmp/creds.json',
    RANDOM_HOST_SECRET: 'should-not-leak',
    NUL_VAR: 'bad\0value',
  };

  // Even when providerEnv is a full-env clone (like loginEnvironment produces), unallowlisted & forbidden keys are stripped
  const codexEnv = buildChildEnv({
    baseEnv: pollutedBase,
    providerEnv: {
      ...pollutedBase,
      CODEX_HOME: '/tmp/codex-overlay',
      PDD_CODEX_GATEWAY_GRANT: 'grant-xyz',
      PDD_CLOUD_STEP_ISOLATED: '1',
      CLAUDE_CONFIG_DIR: '/tmp/claude-should-not-bleed',
      STRIPE_LIVE_KEY: 'sk_live_leak',
    },
    providerName: 'codex',
    readOnly: true,
  });

  // Safe vars preserved
  for (const k of ['HOME', 'PATH', 'USER', 'LOGNAME', 'SHELL', 'TMPDIR', 'LANG', 'LC_ALL', 'TERM', 'COLORTERM', 'TZ', 'XDG_CONFIG_HOME', 'HTTP_PROXY', 'https_proxy', 'NO_PROXY', 'ALL_PROXY', 'SSL_CERT_FILE', 'SSL_CERT_DIR', 'NODE_EXTRA_CA_CERTS']) {
    assert.equal(codexEnv[k], pollutedBase[k], `Expected ${k} preserved`);
  }
  // Scoped codex vars preserved; cross-provider CLAUDE_CONFIG_DIR excluded
  assert.equal(codexEnv.CODEX_HOME, '/tmp/codex-overlay');
  assert.equal(codexEnv.PDD_CODEX_GATEWAY_GRANT, 'grant-xyz');
  assert.equal(codexEnv.PDD_CLOUD_STEP_ISOLATED, '1');
  assert.equal(codexEnv.CLAUDE_CONFIG_DIR, undefined);

  // All forbidden & unallowlisted keys absent
  for (const k of ['GH_TOKEN', 'GITHUB_TOKEN', 'GITHUB_PAT', 'GH_ENTERPRISE_TOKEN', 'GITHUB_ACTIONS', 'PDD_API_TOKEN', 'NPM_TOKEN', 'NODE_AUTH_TOKEN', 'AWS_SECRET_ACCESS_KEY', 'SLACK_BOT_TOKEN', 'DISCORD_WEBHOOK_URL', 'SSH_AUTH_SOCK', 'BASH_ENV', 'LD_PRELOAD', 'DYLD_INSERT_LIBRARIES', 'NODE_OPTIONS', 'PDD_TEST_ENV_LEAK', 'CLAUDECODE', 'CLAUDE_CODE_ENTRYPOINT', 'CLAUDE_CODE_OAUTH_TOKEN', 'CODEX_THREAD_ID', 'CODEX_SANDBOX_NETWORK_DISABLED', 'GEMINI_CLI_SESSION_ID', 'AGY_SESSION_ID', 'HERDR_RUN_ID', 'OPENAI_API_KEY', 'ANTHROPIC_API_KEY', 'GEMINI_API_KEY', 'GOOGLE_API_KEY', 'GOOGLE_APPLICATION_CREDENTIALS', 'XDG_SECRET_TOKEN', 'RANDOM_HOST_SECRET', 'STRIPE_LIVE_KEY', 'NUL_VAR']) {
    assert.equal(codexEnv[k], undefined, `Expected ${k} stripped`);
  }
});

// ---------------------------------------------------------------------------
// S5: Real git worktree create, hooks & safe remove
// ---------------------------------------------------------------------------

test('S5: createIssueWorktree & removeIssueWorktree manage real git worktrees, hooks, rollback, and safety guards', async (t) => {
  const { root, local, worktrees, originSha } = createRepoWithRemote(t);
  const envDumpFile = join(root, 'hook-env.txt');

  // Cuts fresh topic branch strictly at origin/main SHA (ignores local-only commit & dirty file)
  const wt1 = await createIssueWorktree({
    repoRoot: local,
    baseRef: 'main',
    issueNumber: 42,
    worktreeRoot: worktrees,
    env: { ...process.env, GH_TOKEN: 'ghp_1234567890abcdef1234567890abcdef1234', OPENAI_API_KEY: 'sk-secret' },
    hooks: { after_create: `printf "HOME=%s\\nGH=%s\\nOAI=%s\\n" "$HOME" "$GH_TOKEN" "$OPENAI_API_KEY" > "${envDumpFile}"` },
  });
  assert.equal(wt1.baseSha, originSha);
  assert.equal(wt1.branchName, 'pdd/issue-42');
  assert.equal(gitRun(wt1.worktreePath, ['rev-parse', 'HEAD']).trim(), originSha);
  assert.equal(existsSync(join(wt1.worktreePath, 'LOCAL_ONLY.txt')), false);
  assert.equal(existsSync(join(wt1.worktreePath, 'DIRTY.txt')), false);
  assert.equal(wt1.hookResult.exitCode, 0);
  const hookEnvDump = readFileSync(envDumpFile, 'utf8');
  assert.ok(hookEnvDump.includes(`HOME=${process.env.HOME}`));
  assert.ok(hookEnvDump.includes('GH=\n'));
  assert.ok(hookEnvDump.includes('OAI=\n'));

  // priorPrClosedOrMerged: true NEVER reuses pdd/issue-42 -> fresh nonce branch
  const wt2 = await createIssueWorktree({
    repoRoot: local,
    baseRef: 'origin/main',
    issueNumber: 77,
    worktreeRoot: worktrees,
    priorPrClosedOrMerged: true,
    nonceFn: () => 'fresh-1',
  });
  assert.equal(wt2.branchName, 'pdd/issue-77-fresh-1');

  // Existing branch collision on issue 42 cuts fresh nonce branch instead of reusing
  const wt3 = await createIssueWorktree({
    repoRoot: local,
    baseRef: 'main',
    issueNumber: 42,
    worktreeRoot: worktrees,
    nonceFn: () => 'retry-2',
  });
  assert.equal(wt3.branchName, 'pdd/issue-42-retry-2');

  // Failing after_create rolls back worktree + branch and redacts error
  await assert.rejects(() => createIssueWorktree({
    repoRoot: local,
    baseRef: 'main',
    issueNumber: 99,
    worktreeRoot: worktrees,
    hooks: { after_create: 'echo "secret ghp_cccccccccccccccccccccccccccccccccccc" >&2; exit 2' },
  }), err => err.code === 'hook_after_create_failed' && !err.message.includes('ghp_cccc'));
  assert.equal(existsSync(join(worktrees, 'issue-99')), false);
  assert.throws(() => gitRun(local, ['show-ref', '--verify', '--quiet', 'refs/heads/pdd/issue-99']));

  // Unsafe removeIssueWorktree targets are refused fail-closed
  const symlinkTarget = join(worktrees, 'sym-wt1');
  symlinkSync(wt1.worktreePath, symlinkTarget);
  const nonWtDir = join(worktrees, 'random-dir');
  mkdirSync(nonWtDir, { recursive: true });
  const outsideDir = join(root, 'outside');
  mkdirSync(outsideDir, { recursive: true });

  for (const badPath of ['/', local, root, symlinkTarget, nonWtDir, outsideDir]) {
    await assert.rejects(() => removeIssueWorktree({ repoRoot: local, worktreePath: badPath, worktreeRoot: worktrees }), { code: 'unsafe_worktree_path' });
  }
  assert.equal(existsSync(wt1.worktreePath), true, 'symlink refusal must not delete target worktree');

  // Valid removeIssueWorktree runs before_remove hook (even if hook fails, cleanup completes) and prunes
  const beforeMarker = join(root, 'before-remove.txt');
  const rem1 = await removeIssueWorktree({
    repoRoot: local,
    worktreePath: wt1.worktreePath,
    worktreeRoot: worktrees,
    hooks: { before_remove: `echo ran > "${beforeMarker}"; exit 1` },
  });
  assert.equal(rem1.removed, true);
  assert.equal(rem1.pruned, true);
  assert.equal(rem1.hookResult.exitCode, 1);
  assert.equal(readFileSync(beforeMarker, 'utf8').trim(), 'ran');
  assert.equal(existsSync(wt1.worktreePath), false);
  assert.ok(!gitRun(local, ['worktree', 'list', '--porcelain']).includes(realpathSync(worktrees) + '/issue-42\n'));

  // Clean up remaining worktrees
  await removeIssueWorktree({ repoRoot: local, worktreePath: wt2.worktreePath, worktreeRoot: worktrees });
  await removeIssueWorktree({ repoRoot: local, worktreePath: wt3.worktreePath, worktreeRoot: worktrees });
});

// ---------------------------------------------------------------------------
// S6: classifyRunnerFailure deterministic matrix
// ---------------------------------------------------------------------------

test('S6: classifyRunnerFailure classifies cap, outage, and code mechanically with zero prose false positives', () => {
  // Cap precedence
  assert.deepEqual(classifyRunnerFailure({ capExceeded: 'max_turns', timedOut: true, error: { code: 'ECONNREFUSED' } }), { bucket: 'cap', retryable: false, reason: 'max_turns' });
  assert.deepEqual(classifyRunnerFailure({ capExceeded: 'max_cost_usd' }), { bucket: 'cap', retryable: false, reason: 'max_cost_usd' });
  assert.deepEqual(classifyRunnerFailure({ stalled: true, timedOut: true }), { bucket: 'cap', retryable: false, reason: 'stalled' });
  assert.deepEqual(classifyRunnerFailure({ timedOut: true }), { bucket: 'cap', retryable: false, reason: 'timeout' });

  // Mechanical outages
  for (const code of ['ECONNREFUSED', 'ETIMEDOUT', 'ENOTFOUND', 'EAI_AGAIN', 'ENOENT', 'EACCES', 'all_cooling', 'rate_limited']) {
    assert.deepEqual(classifyRunnerFailure({ error: { code } }), { bucket: 'outage', retryable: true, reason: code });
  }
  for (const status of [401, 403, 429, 500, 502, 503, 504]) {
    assert.deepEqual(classifyRunnerFailure({ error: { status } }), { bucket: 'outage', retryable: true, reason: `http_${status}` });
  }
  assert.deepEqual(classifyRunnerFailure({ exitCode: 127 }), { bucket: 'outage', retryable: true, reason: 'exit_127' });
  assert.deepEqual(classifyRunnerFailure({ exitCode: 1, stderr: 'fetch failed: ECONNRESET' }), { bucket: 'outage', retryable: true, reason: 'ECONNRESET' });
  assert.deepEqual(classifyRunnerFailure({ exitCode: 1, stderr: 'HTTP/2 429 Too Many Requests' }), { bucket: 'outage', retryable: true, reason: 'http_429' });
  assert.deepEqual(classifyRunnerFailure({ exitCode: 1, stderr: '{"error":{"type":"rate_limit_exceeded"}}' }), { bucket: 'outage', retryable: true, reason: 'rate_limit_exceeded' });

  // Code failures + zero English-prose false positives
  assert.deepEqual(classifyRunnerFailure({ exitCode: 1, stderr: 'AssertionError: expected server response to be valid' }), { bucket: 'code', retryable: false, reason: 'exit_1' });
  assert.deepEqual(classifyRunnerFailure({ exitCode: 0, error: { code: 'denied' } }), { bucket: 'code', retryable: false, reason: 'denied' });
});

// ---------------------------------------------------------------------------
// S7: runStageInWorktree end-to-end PID custody, watchdogs, caps & finally
// ---------------------------------------------------------------------------

test('S7: runStageInWorktree kills real child + grandchild process group on timeout and stall', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-pg-');

  // 1. Wall-clock timeout kills child + grandchild process group
  const pidFile1 = join(dir, 'gc1.pid');
  const spawnGrandchildScript = "const {spawn}=require('child_process');const fs=require('fs');const gc=spawn(process.execPath,['-e','setInterval(()=>{},1000)'],{stdio:'ignore'});fs.writeFileSync(process.argv[1],String(gc.pid));setInterval(()=>console.log('tick'),40);";
  const timeoutRes = await runStageInWorktree({
    stage: 'SOLVE',
    worktreePath: dir,
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', spawnGrandchildScript, pidFile1], read_only_cmd: [process.execPath, '-e', spawnGrandchildScript, pidFile1], prompt_via: 'stdin', account_pool: 'none' },
    prompt: 'run work',
    limits: { timeoutMs: 300, stallTimeoutMs: 300, graceMs: 100 },
  });
  assert.equal(timeoutRes.ok, false);
  assert.equal(timeoutRes.timedOut, true);
  assert.equal(timeoutRes.failure.bucket, 'cap');
  const gcPid1 = Number(waitForFile(pidFile1, 1000));
  assert.ok(gcPid1 > 0);
  // Give OS brief window to reap signal delivery then verify grandchild is dead (ESRCH)
  await new Promise(r => setTimeout(r, 150));
  assert.equal(isPidAlive(gcPid1), false, `Grandchild PID ${gcPid1} must be killed with process group`);

  // 2. Activity/stall watchdog kills silent child + grandchild before total timeout
  const pidFile2 = join(dir, 'gc2.pid');
  const stallScript = "const {spawn}=require('child_process');const fs=require('fs');const gc=spawn(process.execPath,['-e','setInterval(()=>{},1000)'],{stdio:'ignore'});fs.writeFileSync(process.argv[1],String(gc.pid));console.log('started');setInterval(()=>{},5000);";
  const stallRes = await runStageInWorktree({
    stage: 'SOLVE',
    worktreePath: dir,
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', stallScript, pidFile2], read_only_cmd: [process.execPath, '-e', stallScript, pidFile2], prompt_via: 'stdin', account_pool: 'none' },
    prompt: 'run silent',
    limits: { timeoutMs: 5000, stallTimeoutMs: 250, graceMs: 100 },
  });
  assert.equal(stallRes.ok, false);
  assert.equal(stallRes.stalled, true);
  assert.equal(stallRes.failure.bucket, 'cap');
  assert.equal(stallRes.failure.reason, 'stalled');
  const gcPid2 = Number(waitForFile(pidFile2, 1000));
  assert.ok(gcPid2 > 0);
  await new Promise(r => setTimeout(r, 150));
  assert.equal(isPidAlive(gcPid2), false, `Stalled grandchild PID ${gcPid2} must be killed with process group`);
});

test('S7: runStageInWorktree guards PID reuse, enforces caps, handles all_cooling, and cleans up in finally', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-stage-');

  // 1. PID-reuse guard: when child exits promptly on SIGTERM, SIGKILL is NEVER sent after graceMs
  const signals = [];
  const fakeSpawn = () => {
    const child = new EventEmitter();
    child.pid = 999999;
    child.stdout = new EventEmitter();
    child.stderr = new EventEmitter();
    child.stdin = Object.assign(new EventEmitter(), { end() {} });
    child.kill = () => {};
    return child;
  };
  let activeChild = null;
  const reuseRes = await runStageInWorktree({
    stage: 'REVIEW',
    worktreePath: dir,
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: ['fake'], read_only_cmd: ['fake'], prompt_via: 'stdin', account_pool: 'none' },
    readOnly: true,
    prompt: 'review',
    limits: { timeoutMs: 40, stallTimeoutMs: 40, graceMs: 60 },
    spawnFn: () => { activeChild = fakeSpawn(); return activeChild; },
    killFn: (pid, sig) => {
      signals.push({ pid, sig });
      if (sig === 'SIGTERM') setImmediate(() => { activeChild.emit('exit', null, 'SIGTERM'); activeChild.emit('close', null, 'SIGTERM'); });
    },
  });
  assert.equal(reuseRes.timedOut, true);
  await new Promise(r => setTimeout(r, 120));
  assert.deepEqual(signals, [{ pid: 999999, sig: 'SIGTERM' }], 'SIGKILL must never fire after child already exited');

  // 2. all_cooling returns Bucket-2 outage without spawning any child
  let spawnedOnCooling = false;
  const coolRes = await runStageInWorktree({
    stage: 'SOLVE',
    worktreePath: dir,
    providerName: 'codex',
    providerConfig: BUNDLED_CONFIG.providers.codex,
    prompt: 'solve',
    accountAdapter: {
      acquireProviderAccount: async () => ({ env: null, lease: null, skippedCreditCount: 2, status: 'all_cooling', extraArgs: [] }),
      releaseProviderAccount: async () => ({ released: false }),
    },
    spawnFn: () => { spawnedOnCooling = true; return fakeSpawn(); },
  });
  assert.equal(coolRes.ok, false);
  assert.equal(coolRes.failure.bucket, 'outage');
  assert.equal(coolRes.failure.retryable, true);
  assert.equal(coolRes.skippedCreditCount, 2);
  assert.equal(spawnedOnCooling, false);

  // 3. Streaming max_turns cap + finally lease release + redaction
  const capScript = "console.log(JSON.stringify({type:'result',subtype:'success',is_error:false,num_turns:5,result:'secret ghp_dddddddddddddddddddddddddddddddddddd',total_cost_usd:2}));";
  let releasedCtx = null;
  const capRes = await runStageInWorktree({
    stage: 'SOLVE',
    worktreePath: dir,
    providerName: 'claude',
    providerConfig: { family: 'anthropic', cmd: [process.execPath, '-e', capScript], read_only_cmd: [process.execPath, '-e', capScript], prompt_via: 'stdin', account_pool: 'claude' },
    prompt: 'solve with cap',
    limits: { max_turns: 2, max_cost_usd: 10, timeout_minutes: 1 },
    accountAdapter: {
      acquireProviderAccount: async () => ({
        env: { CLAUDE_CONFIG_DIR: dir, GH_TOKEN: 'ghp_eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee' },
        lease: { source: 'cloud', accountId: 'cl-1', leaseId: 'L1', released: false },
        skippedCreditCount: 1,
        status: 'ok',
        extraArgs: [],
      }),
      releaseProviderAccount: async (lease, opts) => { releasedCtx = { lease, opts }; return { released: true }; },
    },
  });
  assert.equal(capRes.ok, false);
  assert.equal(capRes.capExceeded, 'max_turns');
  assert.equal(capRes.failure.bucket, 'cap');
  assert.equal(capRes.skippedCreditCount, 1);
  assert.ok(releasedCtx && releasedCtx.lease.accountId === 'cl-1');
  assert.ok(!capRes.stdout.includes('ghp_dddd') && !capRes.text.includes('ghp_dddd') && !capRes.parsed.text.includes('ghp_dddd'));

  // 4. max_cost_usd cap + extraArgs forwarding verified via spawnFn
  let forwardedArgs = null;
  const costRes = await runStageInWorktree({
    stage: 'SOLVE',
    worktreePath: dir,
    providerName: 'claude',
    providerConfig: BUNDLED_CONFIG.providers.claude,
    prompt: 'cost test',
    limits: { max_turns: 20, max_cost_usd: 1.5, timeoutMs: 5000 },
    accountAdapter: {
      acquireProviderAccount: async () => ({
        env: { CLAUDE_CONFIG_DIR: dir },
        lease: { source: 'cloud', accountId: 'cl-2', leaseId: 'L2', released: false },
        skippedCreditCount: 0,
        status: 'ok',
        extraArgs: ['--settings', join(dir, 'overlay.json')],
      }),
      releaseProviderAccount: async () => ({ released: true }),
    },
    spawnFn: (_bin, args) => {
      forwardedArgs = args;
      const child = fakeSpawn();
      setImmediate(() => {
        child.stdout.emit('data', `${JSON.stringify({ type: 'result', subtype: 'success', is_error: false, num_turns: 1, result: 'ok', total_cost_usd: 4.25 })}\n`);
        child.emit('exit', 0, null);
        child.emit('close', 0, null);
      });
      return child;
    },
  });
  assert.equal(costRes.ok, false);
  assert.equal(costRes.capExceeded, 'max_cost_usd');
  assert.equal(costRes.failure.bucket, 'cap');
  assert.ok(forwardedArgs.includes('--settings') && forwardedArgs.includes(join(dir, 'overlay.json')));

  // 5. Rate-limited failure passes rateLimited: true + redacted reason to releaseProviderAccount and cleans up {prompt_file}
  const seenRatePrompt = join(dir, 'rate-prompt-path.txt');
  const rateScript = `require('fs').writeFileSync(${JSON.stringify(seenRatePrompt)},process.argv[1]);console.error('HTTP/1.1 429 rate_limit_exceeded token=ghp_ffffffffffffffffffffffffffffffffffff');process.exit(1);`;
  let rateRelease = null;
  const rateRes = await runStageInWorktree({
    stage: 'SOLVE',
    worktreePath: dir,
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', rateScript, '{prompt_file}'], read_only_cmd: [process.execPath, '-e', rateScript, '{prompt_file}'], prompt_via: 'file', account_pool: 'codex' },
    prompt: 'hit rate limit',
    limits: { timeoutMs: 5000 },
    accountAdapter: {
      acquireProviderAccount: async () => ({
        env: { CODEX_HOME: dir },
        lease: { source: 'local', accountId: 'cx-1', released: false },
        skippedCreditCount: 0,
        status: 'ok',
        extraArgs: [],
      }),
      releaseProviderAccount: async (lease, opts) => { rateRelease = { lease, opts }; return { released: true }; },
    },
  });
  assert.equal(rateRes.ok, false);
  assert.equal(rateRes.failure.bucket, 'outage');
  assert.equal(rateRelease.opts.rateLimited, true);
  assert.equal(rateRelease.opts.outcome, 'rate_limited');
  assert.ok(rateRelease.opts.reason && rateRelease.opts.reason.includes('429') && !rateRelease.opts.reason.includes('ghp_ffff'));
  const ratePromptPath = readFileSync(seenRatePrompt, 'utf8').trim();
  assert.equal(existsSync(ratePromptPath), false, 'promptFileToCleanup must be deleted even on rate-limited failure');
});

// ---------------------------------------------------------------------------
// S8: R2 Regressions — signals, stubborn grandchildren, Cloud lease, JSON, env
// ---------------------------------------------------------------------------

test('S8: signal-killed, AbortSignal, maxBytes, and exitCode: null fail closed in providers and runner', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-sig-');

  // parseProviderOutput: explicit null or non-integer exitCode fails closed even with SUCCESS frame
  const nullExit = parseProviderOutput({
    providerName: 'agy',
    stdout: JSON.stringify({ event: 'result', result: { status: 'SUCCESS', response: 'partial' } }),
    exitCode: null,
  });
  assert.equal(nullExit.ok, false);
  assert.equal(nullExit.status, 'error');
  assert.ok(nullExit.error);
  const badExit = parseProviderOutput({ providerName: 'custom', stdout: '{"ok":true}', exitCode: 'bad' });
  assert.equal(badExit.ok, false);
  assert.equal(badExit.status, 'error');
  // undefined exitCode still defaults to 0
  assert.equal(parseProviderOutput({ providerName: 'custom', stdout: '{"ok":true}' }).ok, true);

  // runProvider: SIGKILL -> ok: false, exitCode: null, exitSignal: 'SIGKILL'
  const killCfg = { family: 'custom', cmd: [process.execPath, '-e', "process.kill(process.pid,'SIGKILL')"], read_only_cmd: [process.execPath, '-e', "process.kill(process.pid,'SIGKILL')"], prompt_via: 'stdin', account_pool: 'none' };
  const rpKill = await runProvider({ providerName: 'custom', providerConfig: killCfg, prompt: 'go', cwd: dir, timeoutMs: 5000 });
  assert.equal(rpKill.ok, false);
  assert.equal(rpKill.exitCode, null);
  assert.equal(rpKill.exitSignal, 'SIGKILL');
  assert.ok(rpKill.error && rpKill.error.includes('SIGKILL'));

  // runProvider: AbortSignal -> ok: false, aborted: true
  const ac = new AbortController();
  const sleepCfg = { family: 'custom', cmd: [process.execPath, '-e', 'setInterval(()=>{},1000)'], read_only_cmd: [process.execPath, '-e', 'setInterval(()=>{},1000)'], prompt_via: 'stdin', account_pool: 'none' };
  setTimeout(() => ac.abort(), 60);
  const rpAbort = await runProvider({ providerName: 'custom', providerConfig: sleepCfg, prompt: 'go', cwd: dir, timeoutMs: 5000, graceMs: 80, signal: ac.signal });
  assert.equal(rpAbort.ok, false);
  assert.equal(rpAbort.aborted, true);
  assert.ok(rpAbort.error);

  // runProvider: maxBytes overflow -> ok: false, outputLimitExceeded: true
  const floodCfg = { family: 'custom', cmd: [process.execPath, '-e', "process.stdout.write('x'.repeat(4096))"], read_only_cmd: [process.execPath, '-e', "process.stdout.write('x'.repeat(4096))"], prompt_via: 'stdin', account_pool: 'none' };
  const rpFlood = await runProvider({ providerName: 'custom', providerConfig: floodCfg, prompt: 'go', cwd: dir, timeoutMs: 5000, maxBytes: 1024, graceMs: 80 });
  assert.equal(rpFlood.ok, false);
  assert.equal(rpFlood.outputLimitExceeded, true);
  assert.ok(rpFlood.error);

  // runStageInWorktree: SIGKILL -> ok: false, failure: { bucket: 'code', reason: 'signal_SIGKILL' }
  const stKill = await runStageInWorktree({ stage: 'SOLVE', worktreePath: dir, providerName: 'custom', providerConfig: killCfg, prompt: 'go', limits: { timeoutMs: 5000 } });
  assert.equal(stKill.ok, false);
  assert.equal(stKill.exitCode, null);
  assert.equal(stKill.exitSignal, 'SIGKILL');
  assert.deepEqual(stKill.failure, { bucket: 'code', retryable: false, reason: 'signal_SIGKILL' });
  assert.ok(stKill.error);

  // runStageInWorktree: AbortSignal & maxOutputBytes -> cap bucket
  const ac2 = new AbortController();
  setTimeout(() => ac2.abort(), 60);
  const stAbort = await runStageInWorktree({ stage: 'SOLVE', worktreePath: dir, providerName: 'custom', providerConfig: sleepCfg, prompt: 'go', limits: { timeoutMs: 5000, graceMs: 80 }, signal: ac2.signal });
  assert.equal(stAbort.ok, false);
  assert.equal(stAbort.aborted, true);
  assert.deepEqual(stAbort.failure, { bucket: 'cap', retryable: false, reason: 'aborted' });

  const stFlood = await runStageInWorktree({ stage: 'SOLVE', worktreePath: dir, providerName: 'custom', providerConfig: floodCfg, prompt: 'go', limits: { timeoutMs: 5000, maxOutputBytes: 1024, graceMs: 80 } });
  assert.equal(stFlood.ok, false);
  assert.equal(stFlood.outputLimitExceeded, true);
  assert.deepEqual(stFlood.failure, { bucket: 'cap', retryable: false, reason: 'output_limit_exceeded' });
});

test('S8: process-group supervision kills stubborn SIGTERM-ignoring grandchildren without deadlocking', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-stubborn-');
  const gcCode = "process.on('SIGTERM',()=>{});setInterval(()=>{},1000);";

  // 1. runStageInWorktree wall-clock timeout: direct child exits on SIGTERM, stubborn grandchild inherits stdio
  const pid1 = join(dir, 's1.pid');
  const script1 = "const {spawn}=require('child_process');const fs=require('fs');const gc=spawn(process.execPath,['-e',process.argv[2]],{stdio:'inherit'});fs.writeFileSync(process.argv[1],String(gc.pid));setInterval(()=>console.log('tick'),30);";
  const t1 = Date.now();
  const r1 = await runStageInWorktree({
    stage: 'SOLVE', worktreePath: dir, providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', script1, pid1, gcCode], read_only_cmd: [process.execPath, '-e', script1, pid1, gcCode], prompt_via: 'stdin', account_pool: 'none' },
    prompt: 'x', limits: { timeoutMs: 220, stallTimeoutMs: 220, graceMs: 80 },
  });
  assert.equal(r1.ok, false);
  assert.equal(r1.timedOut, true);
  assert.ok(Date.now() - t1 < 1800, 'must not deadlock when stubborn grandchild holds stdio');
  const gcPid1 = Number(waitForFile(pid1, 500));
  assert.ok(gcPid1 > 0);
  assert.equal(isPidAlive(gcPid1), false, `Stubborn grandchild ${gcPid1} must be dead (ESRCH)`);

  // 2. runStageInWorktree stall watchdog: stubborn grandchild with stdio: 'ignore' must be dead before resolve
  const pid2 = join(dir, 's2.pid');
  const script2 = "const {spawn}=require('child_process');const fs=require('fs');const gc=spawn(process.execPath,['-e',process.argv[2]],{stdio:'ignore'});fs.writeFileSync(process.argv[1],String(gc.pid));console.log('hi');setInterval(()=>{},5000);";
  const r2 = await runStageInWorktree({
    stage: 'SOLVE', worktreePath: dir, providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', script2, pid2, gcCode], read_only_cmd: [process.execPath, '-e', script2, pid2, gcCode], prompt_via: 'stdin', account_pool: 'none' },
    prompt: 'x', limits: { timeoutMs: 5000, stallTimeoutMs: 200, graceMs: 80 },
  });
  assert.equal(r2.ok, false);
  assert.equal(r2.stalled, true);
  const gcPid2 = Number(waitForFile(pid2, 500));
  assert.ok(gcPid2 > 0);
  assert.equal(isPidAlive(gcPid2), false, `Stubborn stdio:ignore grandchild ${gcPid2} must be dead before resolve`);

  // 3. runProvider timeout: stubborn grandchild holding stdio settles cleanly and dies
  const pid3 = join(dir, 's3.pid');
  const script3 = "const {spawn}=require('child_process');const fs=require('fs');const gc=spawn(process.execPath,['-e',process.argv[2]],{stdio:'inherit'});fs.writeFileSync(process.argv[1],String(gc.pid));setInterval(()=>console.log('x'),30);";
  const t3 = Date.now();
  const r3 = await runProvider({
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', script3, pid3, gcCode], read_only_cmd: [process.execPath, '-e', script3, pid3, gcCode], prompt_via: 'stdin' },
    prompt: 'x', cwd: dir, timeoutMs: 220, graceMs: 80,
  });
  assert.equal(r3.ok, false);
  assert.equal(r3.timedOut, true);
  assert.ok(Date.now() - t3 < 1800);
  const gcPid3 = Number(waitForFile(pid3, 500));
  assert.ok(gcPid3 > 0);
  assert.equal(isPidAlive(gcPid3), false, `runProvider stubborn grandchild ${gcPid3} must be dead`);

  // 4. Child exits 0 immediately while grandchild holds inherited stdout open -> bounded by stall/timeout, never hangs
  const pid4 = join(dir, 's4.pid');
  const script4 = "const {spawn}=require('child_process');const fs=require('fs');const gc=spawn(process.execPath,['-e','setInterval(()=>{},1000)'],{stdio:'inherit'});fs.writeFileSync(process.argv[1],String(gc.pid));process.exit(0);";
  const t4 = Date.now();
  const r4 = await runStageInWorktree({
    stage: 'SOLVE', worktreePath: dir, providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', script4, pid4], read_only_cmd: [process.execPath, '-e', script4, pid4], prompt_via: 'stdin', account_pool: 'none' },
    prompt: 'x', limits: { timeoutMs: 220, stallTimeoutMs: 220, graceMs: 60 },
  });
  assert.equal(r4.ok, false);
  assert.ok(Date.now() - t4 < 1500);
  const gcPid4 = Number(waitForFile(pid4, 500));
  assert.ok(gcPid4 > 0);
  assert.equal(isPidAlive(gcPid4), false, `Grandchild ${gcPid4} holding stdio after child exit 0 must be dead`);

  // 5. Compound hooks.after_create timeout kills stubborn grandchild & rolls back without hanging
  const { local, worktrees } = createRepoWithRemote(t);
  const pid5 = join(dir, 's5.pid');
  const stubFile = join(dir, 'stub.cjs');
  writeFileSync(stubFile, `const fs=require('fs');fs.writeFileSync(${JSON.stringify(pid5)},String(process.pid));${gcCode}`, 'utf8');
  const t5 = Date.now();
  await assert.rejects(() => createIssueWorktree({
    repoRoot: local, baseRef: 'main', issueNumber: 123, worktreeRoot: worktrees, hookTimeoutMs: 220,
    hooks: { after_create: `"${process.execPath}" "${stubFile}"; echo done` },
  }), { code: 'hook_after_create_failed' });
  assert.ok(Date.now() - t5 < 2000);
  const gcPid5 = Number(waitForFile(pid5, 500));
  assert.ok(gcPid5 > 0);
  assert.equal(isPidAlive(gcPid5), false, `Compound hook grandchild ${gcPid5} must be dead`);
  assert.equal(existsSync(join(worktrees, 'issue-123')), false);
});

test('S8: Cloud releaseCloudLease runs when reportCloudAccountUsage throws, plus inline pool & updateState', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-r2pool-');
  const overlayDir = join(dir, 'overlay');
  mkdirSync(overlayDir, { recursive: true });
  const released = [];
  const leaseOptsSeen = [];

  const acq = await acquireProviderAccount({
    providerConfig: { account_pool: 'claude' },
    env: { HOME: dir },
    now: 1_750_000_000_000,
    ports: {
      isCloudAccountsActive: () => true,
      leaseCloudAccount: async opts => {
        leaseOptsSeen.push(opts);
        return { state: 'leased', account: { account_id: 'cl-1', provider: 'claude' }, lease: { lease_id: 'L-must-release' } };
      },
      reportCloudAccountUsage: async () => { throw new Error('usage endpoint 500 ghp_111111111111111111111111111111111111'); },
      releaseCloudLease: async id => { released.push(id); },
      prepareCloudStepExecution: () => ({ env: { HOME: dir }, extraArgs: [], overlayDir, cleanup: () => rmSync(overlayDir, { recursive: true, force: true }) }),
    },
  });
  assert.equal(leaseOptsSeen[0].updateState, false);
  const rel = await releaseProviderAccount(acq.lease, { rateLimited: true, reason: 'HTTP 429', now: 1_750_000_001_000 });
  assert.deepEqual(released, ['L-must-release']);
  assert.equal(rel.released, true);
  assert.equal(rel.recordedCooldown, false);
  assert.equal(rel.cleanedOverlay, true);
  assert.equal(existsSync(overlayDir), false);
  assert.ok(rel.error && !rel.error.includes('ghp_1111'));

  // Inline pool entry with codexHome populates CODEX_HOME via FOLDER_KEY
  const codexHome = join(dir, 'inline-codex');
  mkdirSync(codexHome, { recursive: true });
  const inlineRes = await acquireProviderAccount({
    providerConfig: { account_pool: 'codex' },
    env: { HOME: dir },
    pool: { configured: true, logins: [{ id: 'cx-inline', kind: 'codex', codexHome }] },
    now: 1_750_000_000_000,
    ports: { probeLogin: () => ({ ok: true }), readCodexLimits: async () => ({ state: 'ok' }) },
  });
  assert.equal(inlineRes.status, 'ok');
  assert.equal(inlineRes.env.CODEX_HOME, codexHome);
});

test('S8: multi-turn JSON extraction (P1.4/P1.5/P1.6), env -- splice, custom env isolation, redaction & worktree cleanups', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-r2misc-');

  // P1.4: earlier JSON + broken '{' + final nested JSON -> extracts final
  const p14 = parseProviderOutput({
    providerName: 'agy', exitCode: 0,
    stdout: JSON.stringify({ event: 'result', result: { status: 'SUCCESS', response: 'Turn 1: {"verdict":"FAIL","turn":1}\nTurn 2: {broken\nTurn 3: {"verdict":"PASS","turn":3,"nested":{"ok":true}}' } }),
  });
  assert.deepEqual(p14.json, { verdict: 'PASS', turn: 3, nested: { ok: true } });

  // P1.5: earlier fenced JSON + final unfenced JSON -> extracts final unfenced
  const p15 = parseProviderOutput({
    providerName: 'agy', exitCode: 0,
    stdout: JSON.stringify({ event: 'result', result: { status: 'SUCCESS', response: 'Turn 1:\n```json\n{"verdict":"FAIL","turn":1}\n```\nTurn 2: {"verdict":"PASS","turn":2}' } }),
  });
  assert.deepEqual(p15.json, { verdict: 'PASS', turn: 2 });

  // P1.6: broken '{' + real JSON + trailing stray '}' in prose -> extracts real JSON
  const p16 = parseProviderOutput({
    providerName: 'custom', exitCode: 0,
    stdout: 'Draft: {broken\nFinal: {"verdict":"PASS"}\nNote: closing brace } in prose',
  });
  assert.deepEqual(p16.json, { verdict: 'PASS' });

  // P1.2: env -- agy splices --model and --log-file AFTER agy, not before env's --
  const envAgy = buildProviderInvocation({
    providerName: 'agy',
    providerConfig: { family: 'google', cmd: ['env', '-i', 'FOO=1', '--', 'agy', '--mode', 'plan'], read_only_cmd: ['env', '-i', 'FOO=1', '--', 'agy', '--mode', 'plan'], prompt_via: 'stdin' },
    readOnly: true, prompt: 'check', modelOverride: 'gemini-2.5-pro', logFilePath: join(dir, 'agy.log'),
  });
  const agyIdx = envAgy.args.indexOf('agy');
  assert.ok(agyIdx > envAgy.args.indexOf('--'));
  assert.ok(envAgy.args.indexOf('--model') > agyIdx);
  assert.ok(envAgy.args.indexOf('--log-file') > agyIdx);

  // P3.3 + Prototype safety: custom unpooled provider gets ZERO PDD_CODEX_GATEWAY_GRANT or built-in config dirs
  const envProbe = 'console.log(JSON.stringify({g:process.env.PDD_CODEX_GATEWAY_GRANT??null,c:process.env.CODEX_HOME??null,cl:process.env.CLAUDE_CONFIG_DIR??null,gm:process.env.GEMINI_CLI_HOME??null,ag:process.env.ANTIGRAVITY_APP_DATA_DIR??null}))';
  const customEnvRes = await runStageInWorktree({
    stage: 'REVIEW', worktreePath: dir, providerName: 'my-custom-agent', readOnly: true,
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', envProbe], read_only_cmd: [process.execPath, '-e', envProbe], prompt_via: 'stdin', account_pool: 'none' },
    prompt: 'check',
    env: { HOME: process.env.HOME, PATH: process.env.PATH, PDD_CODEX_GATEWAY_GRANT: 'pddg_secret_grant', CODEX_HOME: '/host/.codex', CLAUDE_CONFIG_DIR: '/host/.claude', GEMINI_CLI_HOME: '/host/.gemini', ANTIGRAVITY_APP_DATA_DIR: '/host/.agy' },
  });
  assert.equal(customEnvRes.ok, true);
  assert.deepEqual(customEnvRes.json, { g: null, c: null, cl: null, gm: null, ag: null });

  const ctorEnv = buildChildEnv({ baseEnv: { HOME: '/h' }, providerEnv: { CODEX_HOME: '/c', PDD_CODEX_GATEWAY_GRANT: 'g' }, providerName: 'constructor' });
  assert.equal(ctorEnv.CODEX_HOME, undefined);
  assert.equal(ctorEnv.PDD_CODEX_GATEWAY_GRANT, undefined);
  const omitEnv = buildChildEnv({ baseEnv: { HOME: '/h' }, providerEnv: { CODEX_HOME: '/c', PDD_CODEX_GATEWAY_GRANT: 'g' } });
  assert.equal(omitEnv.PDD_CODEX_GATEWAY_GRANT, undefined);
  assert.equal(omitEnv.CODEX_HOME, '/c');

  // P2: runStageInWorktree redacts secrets inside result.parsed.text as well as result.text
  const leakTextScript = "console.log(JSON.stringify({event:'result',result:{status:'SUCCESS',response:'token ghp_999999999999999999999999999999999999'}}))";
  const leakStage = await runStageInWorktree({
    stage: 'REVIEW', worktreePath: dir, providerName: 'agy', readOnly: true,
    providerConfig: { family: 'google', cmd: [process.execPath, '-e', leakTextScript], read_only_cmd: [process.execPath, '-e', leakTextScript], prompt_via: 'stdin', account_pool: 'none' },
    prompt: 'check',
  });
  assert.equal(leakStage.ok, true);
  assert.ok(!leakStage.text.includes('ghp_9999') && !leakStage.parsed.text.includes('ghp_9999'));

  // P6.2: runProvider registers caller opts.env custom secret and redacts stderr/error
  const opaque = 'opaque_caller_env_secret_987654321';
  const rpSecret = await runProvider({
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, '-e', `console.error('leaked '+${JSON.stringify(opaque)});process.exit(1)`], read_only_cmd: [process.execPath, '-e', 'process.exit(1)'], prompt_via: 'stdin' },
    prompt: 'go', cwd: dir, timeoutMs: 5000,
    env: { HOME: process.env.HOME, PATH: process.env.PATH, MY_CUSTOM_SECRET: opaque },
  });
  assert.equal(rpSecret.ok, false);
  assert.ok(!rpSecret.stderr.includes(opaque) && !rpSecret.error.includes(opaque));

  // P4.4, shell-metachar baseRef, and macOS symlinked-parent missing-worktree prune
  const { root, local, worktrees } = createRepoWithRemote(t);
  await assert.rejects(() => createIssueWorktree({ repoRoot: local, baseRef: 'main;id', issueNumber: 88, worktreeRoot: worktrees }), { code: 'invalid_base_ref' });
  await assert.rejects(() => createIssueWorktree({
    repoRoot: local, baseRef: 'main', issueNumber: 89, worktreeRoot: worktrees, hooks: { after_create: 'echo ok\0bad' },
  }), { code: 'invalid_hook' });
  assert.equal(existsSync(join(worktrees, 'issue-89')), false, 'NUL after_create must leave zero orphan worktree');
  assert.throws(() => gitRun(local, ['show-ref', '--verify', '--quiet', 'refs/heads/pdd/issue-89']));

  const wtGone = await createIssueWorktree({ repoRoot: local, baseRef: 'main', issueNumber: 90, worktreeRoot: worktrees });
  rmSync(wtGone.worktreePath, { recursive: true, force: true });
  const symParent = join(root, 'sym-wt-root');
  symlinkSync(worktrees, symParent);
  const pruned = await removeIssueWorktree({ repoRoot: local, worktreePath: join(symParent, 'issue-90'), worktreeRoot: symParent });
  assert.equal(pruned.removed, true);
  assert.equal(pruned.pruned, true);
});

test('Tier 2 regressions (RC-T2-01..RC-T2-04): RFC HTTP outages, truncated NDJSON, whitespace modelOverride shell:false, and inline opts.accounts pool', async (t) => {
  // RC-T2-01: RFC HTTP status+reason lines classify as outage without false-positiving on numeric test assertions
  for (const [stderr, expectedReason] of [
    ['503 Service Unavailable', 'http_503'],
    ['429 Too Many Requests', 'http_429'],
    ['401 Unauthorized', 'http_401'],
    ['502 Bad Gateway', 'http_502'],
    ['504 Gateway Timeout', 'http_504'],
  ]) {
    const cls = classifyRunnerFailure({ exitCode: 1, stderr });
    assert.deepEqual({ bucket: cls.bucket, retryable: cls.retryable, reason: cls.reason }, { bucket: 'outage', retryable: true, reason: expectedReason });
  }
  assert.equal(classifyRunnerFailure({ exitCode: 1, stderr: 'AssertionError: expected 503 to equal 504' }).bucket, 'code');

  // RC-T2-02: truncated/malformed NDJSON & agy missing result frame fail closed with json: null
  const truncAgy = parseProviderOutput({ providerName: 'agy', stdout: '{"event":"init","conversation_id":"c1"}\n{"event":"step_update",TRUNCATED', exitCode: 0 });
  assert.equal(truncAgy.ok, false);
  assert.equal(truncAgy.json, null);
  assert.equal(truncAgy.status, 'error');

  const noResultAgy = parseProviderOutput({ providerName: 'agy', stdout: '{"event":"init","conversation_id":"c1"}\n{"event":"step_update","step_type":"agent_response","text_delta":"{\\"ok\\":true}"}', exitCode: 0 });
  assert.equal(noResultAgy.ok, false);
  assert.equal(noResultAgy.json, null);

  const singleBrokenAgy = parseProviderOutput({ providerName: 'agy', stdout: '{"event":"init",BROKEN', exitCode: 0 });
  assert.equal(singleBrokenAgy.ok, false);
  assert.equal(singleBrokenAgy.json, null);

  // Complete agy stream with trailing non-JSON diagnostic line still succeeds
  const diagAgy = parseProviderOutput({
    providerName: 'agy',
    stdout: '{"event":"init","conversation_id":"c2"}\n{"event":"result","result":{"status":"SUCCESS","response":"{\\"outcome\\":\\"needs-person\\"}","num_turns":1}}\nTRACE diagnostic line',
    exitCode: 0,
  });
  assert.equal(diagAgy.ok, true);
  assert.deepEqual(diagAgy.json, { outcome: 'needs-person' });

  // RC-T2-03: runtime modelOverride allows whitespace + shell metacharacters safely under shell: false; still rejects leading '-' & control bytes
  const tmpDir = makeTempDir(t, 'pdd-ap-rct203-');
  const pwn = join(tmpDir, 'pwned.txt');
  const echoScript = join(tmpDir, 'echo-argv.mjs');
  writeFileSync(echoScript, 'console.log(JSON.stringify({ argv: process.argv.slice(2) }));\n', 'utf8');
  const hostileModel = `m;touch ${pwn}`;
  const built = buildProviderInvocation({
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, echoScript], read_only_cmd: [process.execPath, echoScript], prompt_via: 'stdin' },
    readOnly: true,
    prompt: 'hello',
    modelOverride: hostileModel,
  });
  assert.ok(built.args.includes(hostileModel));
  const runHostile = await runProvider({
    providerName: 'custom',
    providerConfig: { family: 'custom', cmd: [process.execPath, echoScript], read_only_cmd: [process.execPath, echoScript], prompt_via: 'stdin' },
    readOnly: true,
    prompt: 'hello',
    modelOverride: hostileModel,
    cwd: tmpDir,
    timeoutMs: 5000,
  });
  assert.equal(runHostile.ok, true);
  assert.deepEqual(runHostile.json, { argv: ['--model', hostileModel] });
  assert.equal(existsSync(pwn), false);
  assert.throws(() => buildProviderInvocation({ providerName: 'custom', providerConfig: { family: 'custom', cmd: ['x'], read_only_cmd: ['x'], prompt_via: 'stdin' }, prompt: 'hi', modelOverride: '   ' }), { code: 'invalid_provider_command' });
  assert.throws(() => buildProviderInvocation({ providerName: 'custom', providerConfig: { family: 'custom', cmd: ['x'], read_only_cmd: ['x'], prompt_via: 'stdin' }, prompt: 'hi', modelOverride: '--evil' }), { code: 'invalid_provider_command' });

  // RC-T2-04: inline opts.accounts path enforces credit/reset hard-block, live-clock cooling, malformed cooling fail-closed, disk cooldown persistence, and account_pool: 'none'
  const stateRoot = makeTempDir(t, 'pdd-ap-rct204-');
  const T0 = Date.UTC(2026, 11, 26, 12, 0, 0);
  const creditOnly = await acquireProviderAccount({
    providerConfig: { account_pool: 'codex' },
    accounts: [
      { id: 'c1', provider: 'codex', credits: true, configDir: join(stateRoot, 'c1') },
      { id: 'r1', provider: 'codex', allowReset: true, configDir: join(stateRoot, 'r1') },
      { id: 'r2', provider: 'codex', allow_reset: true, configDir: join(stateRoot, 'r2') },
    ],
    env: { HOME: stateRoot },
    stateRoot,
    now: T0,
  });
  assert.equal(creditOnly.status, 'all_cooling');
  assert.equal(creditOnly.lease, null);
  assert.equal(creditOnly.skippedCreditCount, 3);

  const mixedDir = join(stateRoot, 'std-1');
  const mixedAccounts = [
    { id: 'c1', provider: 'codex', credits: true, configDir: join(stateRoot, 'c1') },
    { id: 'bad-cool', provider: 'codex', cooling: { until: 'not-a-date' }, configDir: join(stateRoot, 'bad') },
    { id: 'cool-1', provider: 'codex', cooling: { until: T0 + 60_000 }, configDir: join(stateRoot, 'cool') },
    { id: 'std-1', provider: 'codex', credits: false, allowReset: false, configDir: mixedDir },
  ];
  const mixedRes = await acquireProviderAccount({
    providerConfig: { account_pool: 'codex' },
    accounts: mixedAccounts,
    env: { HOME: stateRoot },
    stateRoot,
    now: T0,
  });
  assert.equal(mixedRes.status, 'ok');
  assert.equal(mixedRes.skippedCreditCount, 1);
  assert.equal(mixedRes.lease.accountId, 'std-1');
  assert.equal(mixedRes.env.CODEX_HOME, mixedDir);

  // Release with rateLimited: true persists cooldown to login-pool.json; re-acquire at T0 skips std-1 -> all_cooling; at T0 + 60_000 cool-1 recovers
  const relRes = await releaseProviderAccount(mixedRes.lease, { outcome: 'error', rateLimited: true, now: T0 });
  assert.equal(relRes.recordedCooldown, true);
  const reAcq = await acquireProviderAccount({ providerConfig: { account_pool: 'codex' }, accounts: mixedAccounts, env: { HOME: stateRoot }, stateRoot, now: T0 });
  assert.equal(reAcq.status, 'all_cooling');
  const recovered = await acquireProviderAccount({ providerConfig: { account_pool: 'codex' }, accounts: mixedAccounts, env: { HOME: stateRoot }, stateRoot, now: T0 + 60_000 });
  assert.equal(recovered.status, 'ok');
  assert.equal(recovered.lease.accountId, 'cool-1');

  const nonePool = await acquireProviderAccount({ providerConfig: { account_pool: 'none' }, accounts: mixedAccounts, env: { HOME: stateRoot }, stateRoot, now: T0 });
  assert.equal(nonePool.status, 'none');
  assert.equal(nonePool.skippedCreditCount, 0);
});

test('Tier 2 Wave R2 regression (Bug 3): truncated JSON error envelopes fail closed on diagnostic-prefixed agy and single-line claude/codex/gemini while preserving custom multi-line fenced JSON', () => {
  // (a) agy with leading diagnostic line + truncated JSON error frame containing nested {"verdict":"PASS"}
  const agyDiagTrunc = parseProviderOutput({
    providerName: 'agy',
    stdout: 'INFO starting agy session\n{"event":"result","status":"error","error":"boom","nested":{"verdict":"PASS"},"tail":"trun',
    exitCode: 0,
  });
  assert.equal(agyDiagTrunc.ok, false);
  assert.equal(agyDiagTrunc.status, 'error');
  assert.equal(agyDiagTrunc.json, null);

  // (b) claude, codex, and gemini single truncated JSON line containing nested structured_output PASS
  const singleTrunc = '{"type":"result","structured_output":{"verdict":"PASS","must_fix":[]},"is_error":true,"error":"trun';
  for (const prov of ['claude', 'codex', 'gemini']) {
    const res = parseProviderOutput({ providerName: prov, stdout: singleTrunc, exitCode: 0 });
    assert.equal(res.ok, false, `${prov}: single truncated JSON line must fail closed`);
    assert.equal(res.status, 'error', `${prov}: status must be error`);
    assert.equal(res.json, null, `${prov}: json must be null`);
  }

  // (c) plain-text custom provider with prose + multi-line fenced JSON block still succeeds with parsed json
  const customFenced = parseProviderOutput({
    providerName: 'custom',
    stdout: 'Analysis complete.\n```json\n{\n  "verdict": "PASS",\n  "must_fix": []\n}\n```\nDone.',
    exitCode: 0,
  });
  assert.equal(customFenced.ok, true);
  assert.equal(customFenced.status, 'ok');
  assert.deepEqual(customFenced.json, { verdict: 'PASS', must_fix: [] });

  // Multi-line pretty-printed JSON followed by prose on custom provider also still succeeds
  const customPretty = parseProviderOutput({
    providerName: 'custom',
    stdout: '{\n  "verdict": "PASS",\n  "advisory": []\n}\nFinished cleanly.',
    exitCode: 0,
  });
  assert.equal(customPretty.ok, true);
  assert.deepEqual(customPretty.json, { verdict: 'PASS', advisory: [] });
});

test('L4 Round 1 regressions (DEF-021, DEF-026/WATCH-001): auth stderr outage classification and O(N) balanced-brace JSON extraction', () => {
  // DEF-021: authentication required / authentication failed stderr -> retryable outage with snake_case reason
  const authReq = classifyRunnerFailure({
    exitCode: 1,
    stderr: "Error: authentication required. Run 'agy' to log in, then retry.\n",
  });
  assert.deepEqual(authReq, { bucket: 'outage', retryable: true, reason: 'authentication_required' });

  const authFail = classifyRunnerFailure({
    exitCode: 1,
    stderr: 'error: authentication failed or timed out\n',
  });
  assert.deepEqual(authFail, { bucket: 'outage', retryable: true, reason: 'authentication_failed' });

  const authSnake = classifyRunnerFailure({ exitCode: 1, stderr: 'fatal: AUTHENTICATION_FAILED\n' });
  assert.deepEqual(authSnake, { bucket: 'outage', retryable: true, reason: 'authentication_failed' });

  // DEF-026 (WATCH-001): 320+ nested objects in fenced JSON response extracts the outer root object
  const items = Array.from({ length: 325 }, (_, i) => ({ id: i, meta: { ok: true } }));
  const bigObj = { outcome: 'ready', count: 325, items };
  const bigRes = parseProviderOutput({
    providerName: 'agy',
    exitCode: 0,
    stdout: JSON.stringify({
      event: 'result',
      result: { status: 'SUCCESS', response: `Done analyzing.\n\`\`\`json\n${JSON.stringify(bigObj, null, 2)}\n\`\`\`\nAll set.` },
    }),
  });
  assert.equal(bigRes.ok, true);
  assert.deepEqual(bigRes.json, bigObj);

  // Inner triple-backtick code fences inside JSON string (e.g. ISSUE-BEEFER spec_markdown)
  const specObj = {
    outcome: 'ready',
    touched_files: ['src/csv.mjs'],
    spec_markdown: '### Root Cause\nSee `src/csv.mjs:10`.\n\n### Verification\n```bash\nnode --test test/csv.test.mjs\n```\nDone {with braces}.',
    question: null,
  };
  const innerFenceRes = parseProviderOutput({
    providerName: 'agy',
    exitCode: 0,
    stdout: JSON.stringify({
      event: 'result',
      result: { status: 'SUCCESS', response: `Here is the spec:\n\`\`\`json\n${JSON.stringify(specObj, null, 2)}\n\`\`\`` },
    }),
  });
  assert.equal(innerFenceRes.ok, true);
  assert.deepEqual(innerFenceRes.json, specObj);

  // Unmatched prose double quote on the same line before JSON (single-turn and multi-turn)
  const sameLineQuote = parseProviderOutput({
    providerName: 'custom',
    exitCode: 0,
    stdout: 'Note: "unmatched quote before {"verdict":"PASS","must_fix":[]}',
  });
  assert.deepEqual(sameLineQuote.json, { verdict: 'PASS', must_fix: [] });

  const multiTurnQuote = parseProviderOutput({
    providerName: 'custom',
    exitCode: 0,
    stdout: 'Turn 1: {"verdict":"FAIL","turn":1}\nTurn 2: "oops {"verdict":"PASS","turn":2}',
  });
  assert.deepEqual(multiTurnQuote.json, { verdict: 'PASS', turn: 2 });

  // Unmatched prose quote ending with backslash before newline does not leak string state into next line
  const backslashNewline = parseProviderOutput({
    providerName: 'custom',
    exitCode: 0,
    stdout: 'Note: "dangling\\\n{"verdict":"PASS"}',
  });
  assert.deepEqual(backslashNewline.json, { verdict: 'PASS' });

  // 50,000 unclosed {"a": adversarial DoS completes quickly in O(N) with json: null
  const dosStart = Date.now();
  const dosRes = parseProviderOutput({
    providerName: 'custom',
    exitCode: 0,
    stdout: `prefix ${'{"a":'.repeat(50_000)} suffix`,
  });
  assert.equal(dosRes.json, null);
  assert.ok(Date.now() - dosStart < 1000, '50k unclosed brace DoS must stay bounded O(N)');
});

test('L4 Round 2 regressions (CHAL-03, P7.1a): fail-closed truncated outer JSON, same-line quote escaped/multiline recovery, and auth underscore normalization', () => {
  const agy = r => JSON.stringify({ event: 'result', status: 'success', response: r });

  // CHAL-03 P1.5d: truncated multi-line outer JSON must NOT promote nested inner PASS object (custom & agy)
  const truncOuter = '{\n  "verdict": "FAIL",\n  "nested": {"verdict": "PASS", "must_fix": []},\n  "reason": "unclosed';
  assert.equal(parseProviderOutput({ providerName: 'custom', stdout: truncOuter, exitCode: 0 }).json, null);
  assert.equal(parseProviderOutput({ providerName: 'agy', stdout: agy(truncOuter), exitCode: 0 }).json, null);
  // Also fail closed with trailing stray } in prose, array-wrapped inner object, prior Turn 1 JSON, or leading unmatched quote
  assert.equal(parseProviderOutput({ providerName: 'agy', stdout: agy(`${truncOuter}\nNote: stray }`), exitCode: 0 }).json, null);
  assert.equal(parseProviderOutput({ providerName: 'agy', stdout: agy('{\n  "verdict": "FAIL",\n  "items": [\n    {"verdict": "PASS"}\n  ],\n  "tail": "unclosed'), exitCode: 0 }).json, null);
  assert.equal(parseProviderOutput({ providerName: 'agy', stdout: agy(`Turn 1: {"verdict": "PASS"}\n${truncOuter}`), exitCode: 0 }).json, null);
  assert.equal(parseProviderOutput({ providerName: 'agy', stdout: agy(`Note "unclosed: ${truncOuter}`), exitCode: 0 }).json, null);

  // Broken non-JSON prose '{' before standalone JSON still succeeds
  assert.deepEqual(parseProviderOutput({ providerName: 'custom', stdout: '{ oops\n{"ok":true}', exitCode: 0 }).json, { ok: true });
  assert.deepEqual(parseProviderOutput({ providerName: 'custom', stdout: 'prefix { broken\n{"verdict":"PASS"}', exitCode: 0 }).json, { verdict: 'PASS' });

  // CHAL-03 P1.4c/d/e/i: same-line unmatched prose quote before escaped-quote or multi-line JSON
  assert.deepEqual(
    parseProviderOutput({ providerName: 'agy', stdout: agy('Note "unclosed: {"verdict": "PASS", "msg": "say \\"hello\\""}'), exitCode: 0 }).json,
    { verdict: 'PASS', msg: 'say "hello"' },
  );
  assert.deepEqual(
    parseProviderOutput({ providerName: 'agy', stdout: agy('Note "unclosed: {"verdict": "PASS", "quote": "a\\"b"}'), exitCode: 0 }).json,
    { verdict: 'PASS', quote: 'a"b' },
  );
  assert.deepEqual(
    parseProviderOutput({ providerName: 'agy', stdout: agy('Note "unclosed: {\n  "verdict": "PASS",\n  "must_fix": []\n}'), exitCode: 0 }).json,
    { verdict: 'PASS', must_fix: [] },
  );
  assert.deepEqual(
    parseProviderOutput({ providerName: 'agy', stdout: agy('Note "unclosed: {\n  "verdict": "PASS",\n  "nested": {"ok": true}\n}'), exitCode: 0 }).json,
    { verdict: 'PASS', nested: { ok: true } },
  );
  assert.deepEqual(
    parseProviderOutput({
      providerName: 'agy',
      stdout: agy('Turn 1: {"class": "needs-beef", "mode": "bug"}\nTurn 2 "final: {"class": "ready", "mode": "bug", "reason": "fix \\"x\\""}'),
      exitCode: 0,
    }).json,
    { class: 'ready', mode: 'bug', reason: 'fix "x"' },
  );

  // Bounded O(N) performance on 100KB+ quote-prefixed DoS
  const dosStart = Date.now();
  const dosQuoted = parseProviderOutput({ providerName: 'custom', stdout: `"${'{"a":'.repeat(25_000)}}`, exitCode: 0 });
  assert.equal(dosQuoted.json, null);
  assert.ok(Date.now() - dosStart < 500, '100KB+ quote-prefixed DoS must stay bounded O(N)');

  // P7.1a: double underscore / mixed space-underscore auth normalization
  assert.deepEqual(classifyRunnerFailure({ exitCode: 1, stderr: 'fatal: authentication__failed\n' }), { bucket: 'outage', retryable: true, reason: 'authentication_failed' });
  assert.deepEqual(classifyRunnerFailure({ exitCode: 1, stderr: 'error: authentication_ required\n' }), { bucket: 'outage', retryable: true, reason: 'authentication_required' });
});

test('L4 Round 3 regression (DEF-L3A-01): deterministic stall watchdog default ceiling is min(timeoutMs, 10m) and honors explicit limits.stallTimeoutMs', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-l4r3-stall-');
  t.mock.timers.enable({ apis: ['setTimeout'] });
  t.after(() => t.mock.timers.reset());

  const makeMockChild = () => {
    const child = new EventEmitter();
    child.pid = 424242;
    child.stdout = Object.assign(new EventEmitter(), { destroy() {} });
    child.stderr = Object.assign(new EventEmitter(), { destroy() {} });
    child.stdin = Object.assign(new EventEmitter(), { end() {}, destroy() {} });
    child.kill = () => {};
    return child;
  };

  const runSilent = async (limits) => {
    const child = makeMockChild();
    const signals = [];
    const promise = runStageInWorktree({
      stage: 'CLUSTER',
      worktreePath: dir,
      providerName: 'custom',
      providerConfig: { family: 'custom', cmd: ['mock-bin'], read_only_cmd: ['mock-bin'], prompt_via: 'stdin', account_pool: 'none' },
      readOnly: true,
      prompt: 'plan',
      limits,
      accountAdapter: {
        acquireProviderAccount: async () => ({ status: 'none', env: {}, lease: null, skippedCreditCount: 0 }),
        releaseProviderAccount: async () => ({ released: true }),
      },
      spawnFn: () => child,
      killFn: (_pid, sig) => {
        signals.push(sig);
        child.emit('exit', null, sig);
        child.emit('close', null, sig);
      },
    });
    // Flush microtasks so runBoundedProcess arms timers before ticking
    await Promise.resolve();
    await Promise.resolve();
    return { promise, signals };
  };

  // 1. Default timeout_minutes: 30 (omitted stallTimeoutMs): 300_001ms must NOT stall; 600_000ms MUST stall
  const def = await runSilent({ timeout_minutes: 30 });
  t.mock.timers.tick(300_001);
  assert.deepEqual(def.signals, [], '300_001ms of silence must NOT trigger the 10-minute default stall watchdog');
  t.mock.timers.tick(299_999);
  const defRes = await def.promise;
  assert.equal(defRes.ok, false);
  assert.equal(defRes.stalled, true);
  assert.deepEqual(defRes.failure, { bucket: 'cap', retryable: false, reason: 'stalled' });
  assert.equal(defRes.error, 'stage stalled after 600000ms');

  // 2. timeout_minutes: 8 (omitted stallTimeoutMs): default stall clamps to timeoutMs (480_000ms); does NOT stall early at 300s and caps at 480_000ms
  const clamped = await runSilent({ timeout_minutes: 8 });
  t.mock.timers.tick(300_001);
  assert.deepEqual(clamped.signals, [], 'must not stall at old 5m mark under timeout_minutes: 8');
  t.mock.timers.tick(179_998);
  assert.deepEqual(clamped.signals, [], 'must not fire before clamped 480_000ms boundary');
  t.mock.timers.tick(1);
  const clampedRes = await clamped.promise;
  assert.equal(clampedRes.ok, false);
  assert.equal(clampedRes.timedOut, true);
  assert.equal(clampedRes.stalled, false);
  assert.deepEqual(clampedRes.failure, { bucket: 'cap', retryable: false, reason: 'timeout' });
  assert.equal(clampedRes.error, 'stage timed out after 480000ms');

  // 3. Explicit limits.stallTimeoutMs: 250 still stalls at 250ms
  const explicit = await runSilent({ timeout_minutes: 30, stallTimeoutMs: 250 });
  t.mock.timers.tick(249);
  assert.deepEqual(explicit.signals, []);
  t.mock.timers.tick(1);
  const explicitRes = await explicit.promise;
  assert.equal(explicitRes.ok, false);
  assert.equal(explicitRes.stalled, true);
  assert.deepEqual(explicitRes.failure, { bucket: 'cap', retryable: false, reason: 'stalled' });
  assert.equal(explicitRes.error, 'stage stalled after 250ms');
});

test('Tier 5 regressions (WATCH-003d, T5-NEW-03, L4-N1..N3, WATCH-003c, T5-NEW-07): cooling & probeLogin fail-closed, truncated JSON extraction, output redaction, and custom agy aliases', async (t) => {
  const dir = makeTempDir(t, 'pdd-ap-tier5-m3-');
  const now = Date.parse('2026-11-28T16:00:00Z');

  // 1. WATCH-003d: malformed cooling fails closed across inline, local, cloud leaseCloudAccount, and cloud selectCloudPoolLogin
  const badCoolingVariants = [
    { cooling: { until: 'not-a-valid-date' } },
    { cooling: 'forever' },
    { coolingUntil: 'bad-ts' },
  ];
  for (const variant of badCoolingVariants) {
    const inlineRes = await acquireProviderAccount({
      providerConfig: { account_pool: 'codex' },
      accounts: [{ id: 'inl-bad', kind: 'codex', ...variant }],
      env: {},
      stateRoot: dir,
      now,
    });
    assert.equal(inlineRes.status, 'all_cooling');

    const localRes = await acquireProviderAccount({
      providerConfig: { account_pool: 'codex' },
      pool: { logins: [{ id: 'loc-bad', kind: 'codex', ...variant }] },
      env: {},
      stateRoot: dir,
      now,
      ports: { selectPoolLogin: async () => { throw new Error('must not select malformed cooling local entry'); } },
    });
    assert.equal(localRes.status, 'all_cooling');

    const releasedCloudLease = [];
    let leaseRound = 0;
    const cloudLeaseRes = await acquireProviderAccount({
      providerConfig: { account_pool: 'codex' },
      env: {},
      stateRoot: dir,
      now,
      ports: {
        isCloudAccountsActive: () => true,
        leaseCloudAccount: async ({ skipAccountIds }) => {
          leaseRound += 1;
          if (leaseRound === 1) return { state: 'leased', account: { account_id: 'cl-bad', ...variant }, lease: { lease_id: 'lease-bad-1' } };
          assert.deepEqual(skipAccountIds, ['cl-bad']);
          return { state: 'all_cooling', wake_at: null };
        },
        releaseCloudLease: async id => { releasedCloudLease.push(id); },
        prepareCloudStepExecution: () => { throw new Error('must not prepare step for malformed cooling cloud account'); },
      },
    });
    assert.equal(cloudLeaseRes.status, 'all_cooling');
    assert.deepEqual(releasedCloudLease, ['lease-bad-1']);

    const releasedSelLease = [];
    const cloudSelRes = await acquireProviderAccount({
      providerConfig: { account_pool: 'codex' },
      env: {},
      stateRoot: dir,
      now,
      ports: {
        isCloudAccountsActive: () => true,
        selectCloudPoolLogin: async () => ({
          state: 'ready',
          account: { account_id: 'sel-bad', ...variant },
          lease: { lease_id: 'lease-sel-bad' },
          prepareStep: () => { throw new Error('must not prepare step for malformed cooling selectCloudPoolLogin'); },
        }),
        releaseCloudLease: async id => { releasedSelLease.push(id); },
      },
    });
    assert.equal(cloudSelRes.status, 'all_cooling');
    assert.deepEqual(releasedSelLease, ['lease-sel-bad']);
  }

  // selectCloudPoolLogin also skips active future cooling (until > now) and releases its Cloud lease
  const activeReleased = [];
  const cloudSelActive = await acquireProviderAccount({
    providerConfig: { account_pool: 'codex' },
    env: {},
    stateRoot: dir,
    now,
    ports: {
      isCloudAccountsActive: () => true,
      selectCloudPoolLogin: async () => ({
        state: 'ready',
        account: { account_id: 'sel-cool', cooling: { until: now + 60_000 } },
        lease: { lease_id: 'lease-sel-cool' },
      }),
      releaseCloudLease: async id => { activeReleased.push(id); },
    },
  });
  assert.equal(cloudSelActive.status, 'all_cooling');
  assert.equal(cloudSelActive.resetAt, now + 60_000);
  assert.deepEqual(activeReleased, ['lease-sel-cool']);

  // 2. T5-NEW-03: inline ports.probeLogin fails closed unless returning true or own { ok: true }
  for (const probeResult of [false, null, undefined, {}, { ok: false }, Object.create({ ok: true })]) {
    const r = await acquireProviderAccount({
      providerConfig: { account_pool: 'codex' },
      accounts: [{ id: 'c-probe', kind: 'codex' }],
      env: {},
      stateRoot: dir,
      now,
      ports: { probeLogin: async () => probeResult },
    });
    assert.equal(r.status, 'all_cooling', `expected all_cooling for probeLogin=${JSON.stringify(probeResult)}`);
  }
  for (const okResult of [true, { ok: true }]) {
    const r = await acquireProviderAccount({
      providerConfig: { account_pool: 'codex' },
      accounts: [{ id: 'c-probe-ok', kind: 'codex' }],
      env: {},
      stateRoot: dir,
      now,
      ports: { probeLogin: async () => okResult },
    });
    assert.equal(r.status, 'ok');
    assert.equal(r.lease.accountId, 'c-probe-ok');
  }

  // 3. L4-N1..N3: extractLastJsonObject never promotes stale/nested PASS when later/fenced FAIL JSON is truncated
  const agyRes = r => JSON.stringify({ event: 'result', status: 'success', response: r });
  // N1: Turn-1 PASS + quote-poisoned truncated Turn-2 object
  assert.equal(
    parseProviderOutput({
      providerName: 'agy',
      stdout: agyRes('Turn 1: {"verdict":"PASS","must_fix":[]}\nTurn 2 "oops {"verdict":"FAIL","nested":{"ok":true}'),
      exitCode: 0,
    }).json,
    null,
  );
  // N2: quote-poisoned line with earlier {} or {"a":1} before unclosed outer containing nested PASS
  assert.equal(
    parseProviderOutput({
      providerName: 'agy',
      stdout: agyRes('Note "oops {} {"verdict":"FAIL",\n"nested":{"verdict":"PASS","must_fix":[]}'),
      exitCode: 0,
    }).json,
    null,
  );
  assert.equal(
    parseProviderOutput({
      providerName: 'agy',
      stdout: agyRes('Note "oops {"a":1} {"verdict":"FAIL",\n"nested":{"verdict":"PASS","must_fix":[]}'),
      exitCode: 0,
    }).json,
    null,
  );
  // N3-plain & N3-fence: trailing unclosed JSON object after lastClose
  assert.equal(
    parseProviderOutput({
      providerName: 'agy',
      stdout: agyRes('{"verdict":"PASS","must_fix":[]}\n{"verdict":"FAIL","must_fix":['),
      exitCode: 0,
    }).json,
    null,
  );
  assert.equal(
    parseProviderOutput({
      providerName: 'agy',
      stdout: agyRes('Example: {"verdict":"PASS"}\n```json\n{\n  "verdict": "FAIL",\n  "must_fix": ['),
      exitCode: 0,
    }).json,
    null,
  );
  // Trailing prose/braces controls still extract valid PASS cleanly
  for (const ctrl of [
    '{"verdict":"PASS","must_fix":[]}\nDone! Everything looks good.',
    '{"verdict":"PASS","must_fix":[]}\nNote: {see docs}',
    '{"verdict":"PASS","must_fix":[]}\nNote: never emit {"k": "v" mid-line prose',
  ]) {
    assert.deepEqual(
      parseProviderOutput({ providerName: 'agy', stdout: agyRes(ctrl), exitCode: 0 }).json,
      { verdict: 'PASS', must_fix: [] },
    );
  }

  // 4. WATCH-003c: parseProviderOutput redacts deniedActions & runStageInWorktree redacts json/parsed.json while preserving numeric *_tokens
  const ghSecret = `ghp_${'q'.repeat(36)}`;
  const slackHook = ['https://hooks.slack.com', 'services', 'T11111111', 'B22222222', 'secretwebhookvalue9999'].join('/');
  const deniedFrame = JSON.stringify({
    event: 'result',
    status: 'success',
    response: JSON.stringify({ summary: `leaked ${ghSecret} and ${slackHook}`, input_tokens: 420, verdict: 'PASS' }),
    denied_actions: [{ tool: 'shell', command: `curl ${slackHook} -H "Authorization: token ${ghSecret}"` }],
  });
  const directParsed = parseProviderOutput({ providerName: 'agy', stdout: deniedFrame, exitCode: 0 });
  assert.equal(directParsed.ok, false);
  assert.equal(JSON.stringify(directParsed.deniedActions).includes(ghSecret), false);
  assert.equal(JSON.stringify(directParsed.deniedActions).includes(slackHook), false);

  const makeFakeChild = (outText, errText = '', code = 0) => {
    const child = new EventEmitter();
    child.pid = 515151;
    child.stdout = Object.assign(new EventEmitter(), { destroy() {} });
    child.stderr = Object.assign(new EventEmitter(), { destroy() {} });
    child.stdin = Object.assign(new EventEmitter(), {
      end() {
        queueMicrotask(() => {
          if (outText) child.stdout.emit('data', outText);
          if (errText) child.stderr.emit('data', errText);
          child.emit('exit', code, null);
          child.emit('close', code, null);
        });
      },
      destroy() {},
    });
    child.kill = () => {};
    return child;
  };
  const stageJsonFrame = JSON.stringify({
    event: 'result',
    status: 'success',
    response: JSON.stringify({ summary: `tok=${ghSecret} hook=${slackHook}`, input_tokens: 512, total_tokens: 900, verdict: 'PASS' }),
  });
  const stageRes = await runStageInWorktree({
    stage: 'REVIEW',
    worktreePath: dir,
    providerName: 'agy',
    providerConfig: { family: 'google', cmd: ['agy', '--output-format', 'stream-json'], read_only_cmd: ['agy', '--mode', 'plan', '--sandbox'], prompt_via: 'stdin', account_pool: 'none' },
    readOnly: true,
    prompt: 'review',
    env: { ...process.env, GH_TOKEN: ghSecret },
    spawnFn: () => makeFakeChild(stageJsonFrame),
  });
  assert.equal(stageRes.ok, true);
  assert.equal(JSON.stringify(stageRes.json).includes(ghSecret), false);
  assert.equal(JSON.stringify(stageRes.json).includes(slackHook), false);
  assert.equal(JSON.stringify(stageRes.parsed.json).includes(ghSecret), false);
  assert.equal(JSON.stringify(stageRes.parsed.json).includes(slackHook), false);
  assert.equal(stageRes.json.input_tokens, 512);
  assert.equal(stageRes.json.total_tokens, 900);
  assert.equal(stageRes.json.verdict, 'PASS');

  // 5. T5-NEW-07: custom-named provider wrapping agy binary enforces plan_mode_ignored and missing-result truncation fail-closed
  const aliasCfg = {
    family: 'google',
    cmd: ['/usr/bin/env', 'FOO=1', 'agy', '--output-format', 'stream-json'],
    read_only_cmd: ['/usr/bin/env', 'FOO=1', 'agy', '--output-format', 'stream-json', '--mode', 'plan', '--sandbox'],
    prompt_via: 'stdin',
    account_pool: 'none',
  };
  const truncAgyStream = '{"event":"init","conversation_id":"c-alias"}\n{"event":"step_update","step_type":"agent_response","text_delta":"{\\"verdict\\":\\"PASS\\"}"}\n';
  const okAgyStream = JSON.stringify({ event: 'result', status: 'success', response: '{"verdict":"PASS"}' });

  const aliasPlanRun = await runProvider({
    providerName: 'my-agy',
    providerConfig: aliasCfg,
    readOnly: true,
    prompt: 'review',
    cwd: dir,
    spawnFn: () => makeFakeChild(okAgyStream, 'Warning: --mode plan has no effect in this configuration\n', 0),
  });
  assert.equal(aliasPlanRun.ok, false);
  assert.equal(aliasPlanRun.status, 'plan_mode_ignored');

  const aliasTruncRun = await runProvider({
    providerName: 'my-agy',
    providerConfig: aliasCfg,
    readOnly: true,
    prompt: 'review',
    cwd: dir,
    spawnFn: () => makeFakeChild(truncAgyStream, '', 0),
  });
  assert.equal(aliasTruncRun.ok, false);
  assert.equal(aliasTruncRun.status, 'error');
  assert.equal(aliasTruncRun.json, null);

  const aliasStagePlan = await runStageInWorktree({
    stage: 'REVIEW',
    worktreePath: dir,
    providerName: 'my-agy',
    providerConfig: aliasCfg,
    readOnly: true,
    prompt: 'review',
    spawnFn: () => makeFakeChild(okAgyStream, 'Warning: --mode plan has no effect\n', 0),
  });
  assert.equal(aliasStagePlan.ok, false);
  assert.equal(aliasStagePlan.parsed.status, 'plan_mode_ignored');

  const directAliasFrame = parseProviderOutput({
    providerName: 'my-agy',
    stdout: truncAgyStream,
    stderr: 'Warning: --mode plan has no effect',
    exitCode: 0,
  });
  assert.equal(directAliasFrame.ok, false);
  assert.equal(directAliasFrame.status, 'plan_mode_ignored');
  assert.equal(directAliasFrame.json, null);
});

test('Autopilot uses the local agy pool even when Cloud agy is enrolled', async t => {
  const home = mkdtempSync(join(tmpdir(), 'pdd-autopilot-agy-'));
  t.after(() => rmSync(home, { recursive: true, force: true }));
  const config = join(home, '.config', 'pdd');
  mkdirSync(config, { recursive: true });
  writeFileSync(join(config, 'pool.json'), JSON.stringify({
    logins: [{ id: 'local-agy', kind: 'agy', appDataDir: home }],
  }));
  const result = await acquireProviderAccount({
    providerConfig: { account_pool: 'agy' },
    env: { HOME: home },
    cwd: home,
    ports: {
      isCloudAccountsActive: () => true,
      leaseCloudAccount: () => assert.fail('Autopilot must not lease Cloud agy'),
      probeLogin: () => ({ ok: true }),
    },
  });
  assert.equal(result.lease?.source, 'local');
  assert.equal(result.lease?.accountId, 'local-agy');
});
