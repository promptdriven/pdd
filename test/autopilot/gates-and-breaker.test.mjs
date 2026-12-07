import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  UNTRUSTED_SCRIPT_GLOBS,
  detectBuildScriptEdits,
  runVerifyGate,
  verifyReceiptMatchesHead,
} from '../../src/autopilot/verify-gate.mjs';
import {
  evaluateMergeGate,
  executeMergeGate,
  matchProtectedPaths,
} from '../../src/autopilot/merge-and-protected-gate.mjs';
import {
  checkPostMergeHealth,
  clearBreakerState,
  readBreakerState,
  tripCircuitBreaker,
} from '../../src/autopilot/post-merge-breaker.mjs';
import { acquireRunLock } from '../../src/shared/file-lock.mjs';
import { shortHash } from '../../src/shared/state-dir.mjs';

// verify-gate runs `node <pddBinPath>`; bin/pdd.mjs now only starts the native program.
const JS_PDD_CLI = fileURLToPath(new URL('../helpers/js-cli/pdd.js', import.meta.url));

const SHA_A = 'a'.repeat(40);
const SHA_B = 'b'.repeat(40);
const SHA_C = 'c'.repeat(40);
const SHA_BASE = '1'.repeat(40);
const FAKE_GH_TOKEN = `${'ghp'}_${'1234567890'}${'abcdefghijklmnopqrstuvwxyz12'}`;
const FAKE_SLACK_URL = ['https://hooks.slack.com', 'services', 'T00000000', 'B00000000', 'X'.repeat(24)].join('/');
const FAKE_DISCORD_URL = 'https://discord.com/api/webhooks/123456789012345678/abcdefghijklmnopqrstuvwxyz123456';

function makeTempDir(t, prefix = 'pdd-ap-m4-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function gitRun(cwd, args) {
  return execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', ...args], {
    cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'],
  });
}

function createTempRepoWithOrigin(t, { pddJson = null } = {}) {
  const root = makeTempDir(t, 'pdd-ap-verify-');
  const bare = join(root, 'origin.git');
  const wt = join(root, 'repo');
  mkdirSync(bare, { recursive: true });
  mkdirSync(wt, { recursive: true });
  gitRun(bare, ['init', '--bare']);
  gitRun(wt, ['init', '-b', 'main']);
  gitRun(wt, ['remote', 'add', 'origin', bare]);
  writeFileSync(join(wt, 'README.md'), '# sample\n');
  if (pddJson !== null) writeFileSync(join(wt, 'pdd.json'), JSON.stringify(pddJson, null, 2));
  mkdirSync(join(wt, 'src'), { recursive: true });
  writeFileSync(join(wt, 'src', 'app.mjs'), 'export const x = 1;\n');
  gitRun(wt, ['add', '.']);
  gitRun(wt, ['commit', '-m', 'init']);
  gitRun(wt, ['push', '-u', 'origin', 'main']);
  const baseSha = gitRun(wt, ['rev-parse', 'HEAD']).trim();
  gitRun(wt, ['checkout', '-b', 'feat/demo']);
  writeFileSync(join(wt, 'src', 'app.mjs'), 'export const x = 2;\n');
  gitRun(wt, ['add', 'src/app.mjs']);
  gitRun(wt, ['commit', '-m', 'update app']);
  const headSha = gitRun(wt, ['rev-parse', 'HEAD']).trim();
  return { root, wt, baseSha, headSha };
}

function makeFakePddBin(dir, scriptBody) {
  const binPath = join(dir, 'fake-pdd.mjs');
  writeFileSync(binPath, scriptBody, 'utf8');
  chmodSync(binPath, 0o755);
  return binPath;
}

function makePull(overrides = {}) {
  return {
    number: 42,
    node_id: 'PR_kwDOExample42',
    state: 'open',
    merged: false,
    merged_at: null,
    draft: false,
    mergeable: true,
    mergeable_state: 'clean',
    base: { ref: 'main', repo: { full_name: 'acme/demo', allow_squash_merge: true, allow_merge_commit: true } },
    head: { sha: SHA_A },
    ...overrides,
  };
}

function makeReceipts(sha = SHA_A, overrides = {}) {
  return {
    verify: {
      headSha: sha,
      baseSha: SHA_BASE,
      checkedAt: '2026-11-27T08:00:00.000Z',
      passed: true,
      reviewBeforeExecRequired: false,
      untrustedScriptEdits: [],
      checks: [{ name: 'pdd-lint', command: 'pdd lint', exitCode: 0, durationMs: 5, passed: true, summary: 'ok' }],
    },
    breakIt: { headSha: sha, passed: true },
    review: { headSha: sha, passed: true, crossFamily: true, must_fix: [] },
    ...overrides,
  };
}

// ============================================================================
// F12: verify-gate.mjs
// ============================================================================

test('V1: detectBuildScriptEdits classifies safe files, build/test scripts, dotfiles, case, and unsafe paths', () => {
  const safe = detectBuildScriptEdits([
    'src/index.mjs',
    './src/utils\\helper.mjs',
    'test/unit.test.mjs',
    'tests/test_core.py',
    'prompts/app.prompt.md',
    'user_stories/login.md',
    'docs/guide.md',
    'README.md',
    'fixtures/sample.json',
  ]);
  assert.equal(safe.hasUntrustedScriptEdits, false);
  assert.deepEqual(safe.matchedFiles, []);

  const untrustedInputs = [
    'package.json',
    'packages/web/package.json',
    'PACKAGE.JSON',
    '.hidden/package.json',
    'Makefile',
    'scripts/release.mjs',
    'scripts/.hidden.sh',
    '.github/workflows/.secret.yml',
    '.github/actions/setup/action.yml',
    '.husky/pre-commit',
    'pdd.json',
    'WORKFLOW.md',
    '.pdd/autopilot/SOLVE.md',
    'vitest.config.ts',
    'tests/conftest.py',
    'Cargo.toml',
    'build.rs',
    'test/helpers/test-home.mjs',
    '.git/hooks/pre-push',
  ];
  const detected = detectBuildScriptEdits(untrustedInputs);
  assert.equal(detected.hasUntrustedScriptEdits, true);
  assert.equal(detected.matchedFiles.length, untrustedInputs.length);

  for (const bad of [
    '../escape.js',
    'src/../src/app.mjs',
    '/etc/passwd',
    'C:\\Windows\\cmd.exe',
    'src/bad\0name.mjs',
    '"scripts/quoted.sh"',
    '',
    123,
  ]) {
    const res = detectBuildScriptEdits([bad]);
    assert.equal(res.hasUntrustedScriptEdits, true, `expected fail-closed on ${String(bad)}`);
    assert.ok(res.matchedFiles.length > 0);
  }
  assert.equal(detectBuildScriptEdits(null).hasUntrustedScriptEdits, true);
  assert.equal(detectBuildScriptEdits('package.json').hasUntrustedScriptEdits, true);
});

test('Verify gate: runVerifyGate real git + real execFile happy path strips GH_TOKEN and freezes receipt', async t => {
  const { root, wt, baseSha, headSha } = createTempRepoWithOrigin(t, { pddJson: { verify: { test: 'node -e "process.exit(0)"' } } });
  const envLog = join(root, 'seen-env.json');
  const fakePdd = makeFakePddBin(root, `
    import { writeFileSync, appendFileSync } from 'node:fs';
    appendFileSync(${JSON.stringify(envLog)}, JSON.stringify({ argv: process.argv.slice(2), hasGh: Boolean(process.env.GH_TOKEN), hasHome: Boolean(process.env.HOME) }) + '\\n');
    console.log('pdd ok ' + process.argv.slice(2).join(' '));
  `);

  const receipt = await runVerifyGate({
    worktreePath: wt,
    baseRef: 'main',
    expectedHeadSha: headSha.toUpperCase(),
    config: { verify_command: 'node -e "process.exit(0)"' },
    pddBinPath: fakePdd,
    env: { ...process.env, GH_TOKEN: FAKE_GH_TOKEN, GITHUB_TOKEN: FAKE_GH_TOKEN },
    now: () => Date.parse('2026-11-27T08:30:00.000Z'),
  });

  assert.equal(receipt.passed, true);
  assert.equal(receipt.headSha, headSha);
  assert.equal(receipt.baseSha, baseSha);
  assert.equal(receipt.checkedAt, '2026-11-27T08:30:00.000Z');
  assert.equal(receipt.reviewBeforeExecRequired, false);
  assert.deepEqual(receipt.untrustedScriptEdits, []);
  assert.equal(Object.isFrozen(receipt), true);
  assert.equal(Object.isFrozen(receipt.checks), true);
  assert.equal(Object.isFrozen(receipt.checks[0]), true);

  const calls = readFileSync(envLog, 'utf8').trim().split('\n').map(l => JSON.parse(l));
  assert.deepEqual(calls.map(c => c.argv), [
    ['lint', '--diff', 'origin/main'],
    ['prove', '--base', 'origin/main'],
  ]);
  assert.equal(calls.every(c => c.hasGh === false && c.hasHome === true), true);
  assert.deepEqual(verifyReceiptMatchesHead(receipt, headSha), { valid: true, reason: 'ok' });
});

test('V3: runVerifyGate fails closed on dirty tracked or untracked worktree with zero downstream calls', async t => {
  const { wt, headSha } = createTempRepoWithOrigin(t);
  writeFileSync(join(wt, 'untracked.txt'), 'dirty\n');
  const seen = [];
  const receipt1 = await runVerifyGate({
    worktreePath: wt,
    baseRef: 'main',
    expectedHeadSha: headSha,
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      seen.push([bin, ...args]);
      return { exitCode: 0, stdout: 'ok', stderr: '' };
    },
  });
  assert.equal(receipt1.passed, false);
  assert.equal(seen.length, 0);
  assert.equal(receipt1.checks[0].name, 'git-status');
  assert.match(receipt1.checks[0].summary, /dirty/i);

  const seen2 = [], seenGit = [];
  const receipt2 = await runVerifyGate({
    worktreePath: wt,
    baseRef: 'main',
    expectedHeadSha: headSha,
    pddBinPath: '/abs/pdd.mjs',
    gitExec: async (bin, args) => {
      seenGit.push([bin, ...args]);
      if (bin === 'git' && args[0] === 'status') return { exitCode: 0, stdout: ' M src/app.mjs\n', stderr: '' };
      return { exitCode: 0, stdout: '', stderr: '' };
    },
    execFn: async (bin, args) => {
      seen2.push([bin, ...args]);
      return { exitCode: 0, stdout: '', stderr: '' };
    },
  });
  assert.equal(receipt2.passed, false);
  assert.equal(seenGit.length, 1);
  assert.equal(seen2.length, 0);
});

test('V4: runVerifyGate enforces exact 40-hex SHA, pre-check HEAD match, and post-run HEAD drift lock', async () => {
  const called = [];
  const badSha = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: 'abc1234',
    pddBinPath: '/abs/pdd.mjs',
    execFn: async () => { called.push('called'); return { exitCode: 0, stdout: '' }; },
  });
  assert.equal(badSha.passed, false);
  assert.equal(called.length, 0);

  const mismatchCalls = [];
  const mismatch = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      mismatchCalls.push([bin, ...args]);
      if (args[0] === 'status') return { exitCode: 0, stdout: '' };
      if (args[0] === 'rev-parse' && args[2] === 'HEAD') return { exitCode: 0, stdout: `${SHA_B}\n` };
      return { exitCode: 0, stdout: '' };
    },
  });
  assert.equal(mismatch.passed, false);
  assert.equal(mismatch.headSha, SHA_B);
  assert.equal(mismatchCalls.length, 2);

  let revParseHeadCount = 0;
  const drifted = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      if (bin === 'git' && args[0] === 'status') return { exitCode: 0, stdout: '' };
      if (bin === 'git' && args[0] === 'rev-parse' && args[2] === 'HEAD') {
        revParseHeadCount += 1;
        return { exitCode: 0, stdout: revParseHeadCount === 1 ? `${SHA_A}\n` : `${SHA_C}\n` };
      }
      if (bin === 'git' && args[0] === 'rev-parse') return { exitCode: 0, stdout: `${SHA_BASE}\n` };
      if (bin === 'git' && args[0] === 'diff') return { exitCode: 0, stdout: 'src/app.mjs\n' };
      return { exitCode: 0, stdout: 'ok\n' };
    },
  });
  assert.equal(drifted.passed, false);
  assert.equal(drifted.checks.at(-1).name, 'git-head-post');
  assert.equal(drifted.checks.at(-1).passed, false);
});

test('V5: runVerifyGate enforces review-before-exec before running any pdd or test subprocess', async () => {
  const makeExec = log => async (bin, args) => {
    log.push([bin, ...args]);
    if (bin === 'git' && args[0] === 'status') return { exitCode: 0, stdout: '' };
    if (bin === 'git' && args[0] === 'rev-parse' && args[2] === 'HEAD') return { exitCode: 0, stdout: `${SHA_A}\n` };
    if (bin === 'git' && args[0] === 'rev-parse') return { exitCode: 0, stdout: `${SHA_BASE}\n` };
    if (bin === 'git' && args[0] === 'diff') return { exitCode: 0, stdout: 'package.json\nscripts/build.mjs\n' };
    return { exitCode: 0, stdout: 'ok\n' };
  };

  for (const approval of [undefined, false, 'true', 1]) {
    const calls = [];
    const res = await runVerifyGate({
      worktreePath: '/virtual/wt',
      baseRef: 'main',
      expectedHeadSha: SHA_A,
      pddBinPath: '/abs/pdd.mjs',
      reviewBeforeExecApproved: approval,
      execFn: makeExec(calls),
    });
    assert.equal(res.passed, false);
    assert.equal(res.reviewBeforeExecRequired, true);
    assert.deepEqual(res.untrustedScriptEdits, ['package.json', 'scripts/build.mjs']);
    assert.equal(calls.every(([b]) => b === 'git'), true);
    assert.deepEqual(verifyReceiptMatchesHead(res, SHA_A), { valid: false, reason: 'review-before-exec-required' });
  }

  const approvedCalls = [];
  const approved = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    pddBinPath: '/abs/pdd.mjs',
    reviewBeforeExecApproved: true,
    execFn: makeExec(approvedCalls),
  });
  assert.equal(approved.passed, true);
  assert.equal(approved.reviewBeforeExecRequired, false);
  assert.deepEqual(approved.untrustedScriptEdits, ['package.json', 'scripts/build.mjs']);
  assert.ok(approvedCalls.some(([b, a]) => b === process.execPath && a === '/abs/pdd.mjs'));
});

test('V6: runVerifyGate triggers pdd test on Story changes, respects runPddTest:false, and rejects non-absolute pddBinPath', async () => {
  const badBin = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    pddBinPath: 'pdd',
    execFn: async () => { throw new Error('should not execute'); },
  });
  assert.equal(badBin.passed, false);
  assert.equal(badBin.checks[0].name, 'preflight-pdd-bin');

  const runWithDiff = async (diffOut, runPddTest) => {
    const pddCmds = [];
    const res = await runVerifyGate({
      worktreePath: '/virtual/wt',
      baseRef: 'origin/main',
      expectedHeadSha: SHA_A,
      runPddTest,
      execFn: async (bin, args) => {
        if (bin === 'git' && args[0] === 'status') return { exitCode: 0, stdout: '' };
        if (bin === 'git' && args[0] === 'rev-parse' && args[2] === 'HEAD') return { exitCode: 0, stdout: `${SHA_A}\n` };
        if (bin === 'git' && args[0] === 'rev-parse') return { exitCode: 0, stdout: `${SHA_BASE}\n` };
        if (bin === 'git' && args[0] === 'diff') return { exitCode: 0, stdout: diffOut };
        if (bin === process.execPath) pddCmds.push(args);
        return { exitCode: 0, stdout: 'ok\n' };
      },
    });
    return { res, pddCmds };
  };

  const withStory = await runWithDiff('user_stories/login.md\n', undefined);
  assert.equal(withStory.res.passed, true);
  assert.equal(withStory.pddCmds.length, 3);
  assert.ok(withStory.pddCmds[0][0].endsWith('/bin/pdd.mjs'));
  assert.equal(withStory.pddCmds[1][1], 'test');

  const withScenarioJson = await runWithDiff('tests/login.json\n', undefined);
  assert.equal(withScenarioJson.pddCmds.length, 3);

  const skipFlag = await runWithDiff('user_stories/login.md\n', false);
  assert.equal(skipFlag.pddCmds.length, 2);
});

test('V7: runVerifyGate rejects shell injection and disallowed inline env while supporting safe arrays and PYTHONPATH=src pytest', async t => {
  const baseMock = (invoked, diffOut = 'src/app.mjs\n') => async (bin, args, opts) => {
    invoked.push({ bin, args, env: opts.env });
    if (bin === 'git' && args[0] === 'status') return { exitCode: 0, stdout: '' };
    if (bin === 'git' && args[0] === 'rev-parse' && args[2] === 'HEAD') return { exitCode: 0, stdout: `${SHA_A}\n` };
    if (bin === 'git' && args[0] === 'rev-parse') return { exitCode: 0, stdout: `${SHA_BASE}\n` };
    if (bin === 'git' && args[0] === 'diff') return { exitCode: 0, stdout: diffOut };
    return { exitCode: 0, stdout: 'ok\n' };
  };

  for (const badCmd of [
    'npm test; rm -rf /',
    'npm test && echo pwn',
    'npm test | cat',
    'echo $(whoami)',
    'echo `whoami`',
    'npm test > out.log',
    'npm test < in.txt',
    'npm test "unclosed',
    'LD_PRELOAD=/evil.so npm test',
    'NODE_OPTIONS=--require=/evil.js npm test',
    12345,
  ]) {
    const invoked = [];
    const res = await runVerifyGate({
      worktreePath: '/virtual/wt',
      baseRef: 'main',
      expectedHeadSha: SHA_A,
      config: { verify_command: badCmd },
      pddBinPath: '/abs/pdd.mjs',
      execFn: baseMock(invoked),
    });
    assert.equal(res.passed, false, `expected rejection for ${String(badCmd)}`);
    const repoCheck = res.checks.find(c => c.name === 'repo-tests');
    assert.equal(repoCheck?.passed, false);
    assert.equal(invoked.filter(i => i.bin !== 'git' && i.bin !== process.execPath).length, 0);
  }

  const pyDir = makeTempDir(t, 'pdd-ap-py-');
  mkdirSync(join(pyDir, 'src'), { recursive: true });
  writeFileSync(join(pyDir, 'pyproject.toml'), '[tool.pytest.ini_options]\n');
  const pyInvoked = [];
  const pyRes = await runVerifyGate({
    worktreePath: pyDir,
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    config: { verify_command: '' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: baseMock(pyInvoked),
  });
  assert.equal(pyRes.passed, true);
  const pytestCall = pyInvoked.find(c => c.bin === 'pytest');
  assert.ok(pytestCall);
  assert.equal(pytestCall.env.PYTHONPATH, 'src');

  const arrInvoked = [];
  const arrRes = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    config: { verify_command: ['node', '--test', 'test/a.test.mjs'] },
    pddBinPath: '/abs/pdd.mjs',
    execFn: baseMock(arrInvoked),
  });
  assert.equal(arrRes.passed, true);
  assert.ok(arrInvoked.some(c => c.bin === 'node' && c.args[0] === '--test'));
});

test('V8: runVerifyGate fails closed on prove exit 3, null exit code, thrown error, and redacts secrets in summaries', async () => {
  const res = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    config: { verify_command: 'npm test' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      if (bin === 'git' && args[0] === 'status') return { exitCode: 0, stdout: '' };
      if (bin === 'git' && args[0] === 'rev-parse' && args[2] === 'HEAD') return { exitCode: 0, stdout: `${SHA_A}\n` };
      if (bin === 'git' && args[0] === 'rev-parse') return { exitCode: 0, stdout: `${SHA_BASE}\n` };
      if (bin === 'git' && args[0] === 'diff') return { exitCode: 0, stdout: 'src/app.mjs\n' };
      if (bin === process.execPath && args[1] === 'prove') {
        return { exitCode: 3, stdout: '', stderr: `not proved leak=${FAKE_GH_TOKEN} hook=${FAKE_SLACK_URL}\n` };
      }
      if (bin === 'npm') return { exitCode: null, stdout: '', stderr: 'terminated', timedOut: true };
      return { exitCode: 0, stdout: 'ok\n' };
    },
  });
  assert.equal(res.passed, false);
  const proveCheck = res.checks.find(c => c.name === 'pdd-prove');
  assert.equal(proveCheck.passed, false);
  assert.equal(proveCheck.exitCode, 3);
  assert.equal(proveCheck.summary.includes(FAKE_GH_TOKEN), false);
  assert.equal(proveCheck.summary.includes(FAKE_SLACK_URL), false);
  assert.match(proveCheck.summary, /\[redacted\]/);
  const repoCheck = res.checks.find(c => c.name === 'repo-tests');
  assert.equal(repoCheck.passed, false);
  assert.equal(repoCheck.exitCode, null);
});

test('V9: verifyReceiptMatchesHead validates minimal, full, JSON-round-tripped, optional fields, and tampered receipts', async t => {
  const full = makeReceipts(SHA_A).verify;
  assert.deepEqual(verifyReceiptMatchesHead(full, SHA_A), { valid: true, reason: 'ok' });
  assert.deepEqual(verifyReceiptMatchesHead(JSON.parse(JSON.stringify(full)), SHA_A.toUpperCase()), { valid: true, reason: 'ok' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true }, SHA_A), { valid: true, reason: 'ok' });
  assert.deepEqual(verifyReceiptMatchesHead(full, 'short'), { valid: false, reason: 'invalid-head-sha' });
  assert.deepEqual(verifyReceiptMatchesHead(null, SHA_A), { valid: false, reason: 'invalid-receipt' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_B, passed: true }, SHA_A), { valid: false, reason: 'head-sha-mismatch' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: false }, SHA_A), { valid: false, reason: 'receipt-not-passed' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, reviewBeforeExecRequired: true }, SHA_A), { valid: false, reason: 'review-before-exec-required' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, reviewBeforeExecRequired: 'false' }, SHA_A), { valid: false, reason: 'invalid-review-before-exec-flag' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, checks: [] }, SHA_A), { valid: true, reason: 'ok' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, checks: 'bad' }, SHA_A), { valid: false, reason: 'invalid-or-failed-checks' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, checks: null }, SHA_A), { valid: false, reason: 'invalid-or-failed-checks' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, checks: [{ name: 'lint', passed: true, exitCode: 1 }] }, SHA_A), { valid: false, reason: 'invalid-or-failed-checks' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, checks: [{ name: 'lint', passed: false, exitCode: 0 }] }, SHA_A), { valid: false, reason: 'invalid-or-failed-checks' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, baseSha: 'bad' }, SHA_A), { valid: false, reason: 'invalid-receipt-base-sha' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, checkedAt: 'not-a-date' }, SHA_A), { valid: false, reason: 'invalid-checked-at' });
  assert.deepEqual(verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, untrustedScriptEdits: [123] }, SHA_A), { valid: false, reason: 'invalid-untrusted-script-edits' });
  const inherited = Object.create({ headSha: SHA_A, passed: true });
  assert.deepEqual(verifyReceiptMatchesHead(inherited, SHA_A), { valid: false, reason: 'invalid-receipt' });

  // Symlink worktreePath rejected before spawning any subprocess
  const root = makeTempDir(t, 'pdd-ap-symwt-');
  const realDir = join(root, 'real');
  const linkDir = join(root, 'link');
  mkdirSync(realDir, { recursive: true });
  symlinkSync(realDir, linkDir);
  let ran = false;
  const symRes = await runVerifyGate({
    worktreePath: linkDir,
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    pddBinPath: '/abs/pdd.mjs',
    execFn: async () => { ran = true; return { exitCode: 0, stdout: '' }; },
  });
  assert.equal(symRes.passed, false);
  assert.equal(symRes.checks[0].name, 'preflight-worktree');
  assert.equal(ran, false);

  // Thrown execFn error fails closed and redacts secret token
  const thrownRes = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    pddBinPath: '/abs/pdd.mjs',
    execFn: async () => { throw new Error(`spawn err ${FAKE_GH_TOKEN}`); },
  });
  assert.equal(thrownRes.passed, false);
  assert.equal(thrownRes.checks[0].exitCode, null);
  assert.equal(thrownRes.checks[0].summary.includes(FAKE_GH_TOKEN), false);
});

test('V11: runVerifyGate skips pdd-prove on non-PDD repos lacking trusted verify config, runs and fails closed on PDD repos, and honors runPddProve override', async t => {
  // 1. Non-PDD repo (no pdd.json on origin/main) skips pdd-prove while running pdd-lint + repo-tests
  const nonPdd = createTempRepoWithOrigin(t);
  const nonPddCalls = [];
  const nonPddRes = await runVerifyGate({
    worktreePath: nonPdd.wt,
    baseRef: 'main',
    expectedHeadSha: nonPdd.headSha,
    config: { verify_command: 'node -e "process.exit(0)"' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      nonPddCalls.push([bin, ...args]);
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  assert.equal(nonPddRes.passed, true);
  assert.equal(nonPddRes.checks.some(c => c.name === 'pdd-lint' && c.passed), true);
  assert.equal(nonPddRes.checks.some(c => c.name === 'pdd-prove'), false);
  assert.equal(nonPddCalls.some(c => c[2] === 'prove'), false);

  // 2. Repo with pdd.json lacking a verify block also skips pdd-prove
  const noVerify = createTempRepoWithOrigin(t, { pddJson: { name: 'demo' } });
  const noVerifyRes = await runVerifyGate({
    worktreePath: noVerify.wt,
    baseRef: 'main',
    expectedHeadSha: noVerify.headSha,
    config: { verify_command: 'node -e "process.exit(0)"' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: async () => ({ exitCode: 0, stdout: 'ok\n', stderr: '' }),
  });
  assert.equal(noVerifyRes.passed, true);
  assert.equal(noVerifyRes.checks.some(c => c.name === 'pdd-prove'), false);

  // 3. PDD repo WITH verify block runs pdd-prove and fails closed on exit 3
  const pddRepo = createTempRepoWithOrigin(t, { pddJson: { verify: { test: 'npm test' } } });
  const pddFailRes = await runVerifyGate({
    worktreePath: pddRepo.wt,
    baseRef: 'main',
    expectedHeadSha: pddRepo.headSha,
    config: { verify_command: 'npm test' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      if (bin === process.execPath && args[1] === 'prove') return { exitCode: 3, stdout: '', stderr: 'Not proved\n' };
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  assert.equal(pddFailRes.passed, false);
  const proveCheck = pddFailRes.checks.find(c => c.name === 'pdd-prove');
  assert.ok(proveCheck);
  assert.equal(proveCheck.passed, false);
  assert.equal(proveCheck.exitCode, 3);

  // 4. Explicit runPddProve overrides
  const forceRun = await runVerifyGate({
    worktreePath: nonPdd.wt,
    baseRef: 'main',
    expectedHeadSha: nonPdd.headSha,
    config: { verify_command: 'npm test' },
    pddBinPath: '/abs/pdd.mjs',
    runPddProve: true,
    execFn: async () => ({ exitCode: 0, stdout: 'ok\n', stderr: '' }),
  });
  assert.equal(forceRun.checks.some(c => c.name === 'pdd-prove' && c.passed), true);

  const forceSkip = await runVerifyGate({
    worktreePath: pddRepo.wt,
    baseRef: 'main',
    expectedHeadSha: pddRepo.headSha,
    config: { verify_command: 'npm test' },
    pddBinPath: '/abs/pdd.mjs',
    runPddProve: false,
    execFn: async () => ({ exitCode: 0, stdout: 'ok\n', stderr: '' }),
  });
  assert.equal(forceSkip.passed, true);
  assert.equal(forceSkip.checks.some(c => c.name === 'pdd-prove'), false);
});

// ============================================================================
// F15: merge-and-protected-gate.mjs
// ============================================================================

test('M1: matchProtectedPaths covers all immutable paths, Node 22 dotfile/case traps, custom globs, and fail-closed inputs', () => {
  const clean = matchProtectedPaths(['src/index.mjs', 'test/a.test.mjs'], ['src/auth/**']);
  assert.deepEqual(clean, { protected: false, matched: [] });

  const immutableHits = [
    '.github/workflows/sub/deep/ci.yml',
    '.github/workflows/.secret.yml',
    '.github/workflows',
    '.github/actions/deploy/action.yml',
    'CODEOWNERS',
    'codeowners',
    '.github/CODEOWNERS',
    'docs/CODEOWNERS',
    './WORKFLOW.md',
    'Workflow.md',
    '.pdd/autopilot/REVIEW.md',
    '.pdd/autopilot/.hidden.md',
    '/pdd.json',
    'package.json',
    '.github\\workflows\\ci.yml',
    '.github//./workflows/lint.yml',
  ];
  for (const f of immutableHits) {
    const res = matchProtectedPaths([f]);
    assert.equal(res.protected, true, `expected protected match for ${f}`);
    assert.ok(res.matched.length > 0);
  }

  const custom = matchProtectedPaths(['src/auth/token.mjs', 'infra/prod.yaml', 'config/db.json'], ['src/auth/**', 'infra/*.{yml,yaml}', 'config/']);
  assert.equal(custom.protected, true);
  assert.deepEqual(custom.matched, ['src/auth/token.mjs', 'infra/prod.yaml', 'config/db.json']);

  assert.equal(matchProtectedPaths(['src/../WORKFLOW.md']).protected, true);
  assert.equal(matchProtectedPaths(['src/a\0b.mjs']).protected, true);
  assert.equal(matchProtectedPaths(['C:\\secrets\\key.pem']).protected, true);
  assert.equal(matchProtectedPaths([42]).protected, true);
  assert.equal(matchProtectedPaths(null).protected, true);
  assert.equal(matchProtectedPaths(['src/a.mjs'], 'not-an-array').protected, true);
  assert.equal(matchProtectedPaths(['src/a.mjs'], ['a/[unclosed']).protected, true);
  assert.equal(matchProtectedPaths(['src/a.mjs'], ['a/{unclosed']).protected, true);
});

test('M2: evaluateMergeGate enforces PR identity, receipts, threads, breaker, protected paths, and observe vs auto precedence', () => {
  const baseArgs = {
    pull: makePull(),
    baseBranch: 'main',
    expectedRepo: 'acme/demo',
    verifiedHeadSha: SHA_A,
    changedFiles: ['src/app.mjs'],
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    receipts: makeReceipts(SHA_A),
    checks: [{ name: 'ci', status: 'completed', conclusion: 'success' }],
    unresolvedThreads: 0,
    breakerActive: false,
    mergeQueueEnabled: true,
  };

  assert.equal(evaluateMergeGate({ ...baseArgs, pull: makePull({ state: 'closed' }) }).action, 'blocked');
  assert.equal(evaluateMergeGate({ ...baseArgs, pull: makePull({ merged: true }) }).action, 'blocked');
  assert.equal(evaluateMergeGate({ ...baseArgs, pull: makePull({ draft: true }) }).action, 'blocked');
  assert.equal(evaluateMergeGate({ ...baseArgs, pull: makePull({ base: { ref: 'develop', repo: { full_name: 'acme/demo' } } }) }).reason, 'base-branch-mismatch');
  assert.equal(evaluateMergeGate({ ...baseArgs, pull: makePull({ base: { ref: 'main', repo: { full_name: 'evil/demo' } } }) }).reason, 'base-repo-mismatch');
  assert.equal(evaluateMergeGate({ ...baseArgs, pull: makePull({ head: { sha: SHA_B } }) }).reason, 'head-sha-mismatch');
  assert.equal(evaluateMergeGate({ ...baseArgs, pull: makePull({ mergeable: false }) }).reason, 'pr-merge-conflict');

  assert.equal(evaluateMergeGate({ ...baseArgs, receipts: makeReceipts(SHA_B) }).action, 'blocked');
  assert.equal(evaluateMergeGate({ ...baseArgs, receipts: makeReceipts(SHA_A, { breakIt: { headSha: SHA_A, passed: false } }) }).reason, 'break-it-not-passed');
  assert.equal(evaluateMergeGate({ ...baseArgs, receipts: makeReceipts(SHA_A, { review: { headSha: SHA_A, passed: true, crossFamily: true, must_fix: ['bug'] } }) }).reason, 'review-has-must-fix');
  assert.equal(evaluateMergeGate({ ...baseArgs, receipts: makeReceipts(SHA_A, { review: { headSha: SHA_A, passed: true, crossFamily: false } }) }).reason, 'cross-family-review-required');

  const observeSameFamily = evaluateMergeGate({
    ...baseArgs,
    config: { mode: 'observe' },
    receipts: makeReceipts(SHA_A, { review: { headSha: SHA_A, passed: true, crossFamily: false } }),
  });
  assert.equal(observeSameFamily.action, 'held-observe');

  assert.equal(evaluateMergeGate({ ...baseArgs, unresolvedThreads: 1 }).reason, 'unresolved-review-threads');
  assert.equal(evaluateMergeGate({ ...baseArgs, unresolvedThreads: undefined }).reason, 'unknown-unresolved-threads');

  assert.equal(evaluateMergeGate({ ...baseArgs, breakerActive: true }).action, 'held-breaker');
  assert.equal(evaluateMergeGate({ ...baseArgs, breakerActive: { active: true } }).action, 'held-breaker');
  assert.equal(evaluateMergeGate({ ...baseArgs, breakerActive: { active: false } }).action, 'enqueue-mq');

  const protectedAuto = evaluateMergeGate({ ...baseArgs, changedFiles: ['src/app.mjs', '.github/workflows/ci.yml'] });
  assert.equal(protectedAuto.action, 'held-protected');
  assert.deepEqual(protectedAuto.matchedProtectedPaths, ['.github/workflows/ci.yml']);

  assert.equal(evaluateMergeGate({ ...baseArgs, config: {} }).action, 'held-observe');
  assert.equal(evaluateMergeGate({ ...baseArgs, config: { mode: 'turbo' } }).reason, 'invalid-workflow-mode');
});

test('M3: evaluateMergeGate handles CI check formats, 1x flake rerun, and repo allowed merge methods', () => {
  const baseArgs = {
    pull: makePull(),
    baseBranch: 'main',
    expectedRepo: 'acme/demo',
    verifiedHeadSha: SHA_A,
    changedFiles: ['src/app.mjs'],
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    receipts: makeReceipts(SHA_A),
    unresolvedThreads: 0,
    breakerActive: false,
  };

  assert.equal(evaluateMergeGate({ ...baseArgs, checks: [] }).reason, 'no-ci-checks');
  assert.equal(evaluateMergeGate({ ...baseArgs, checks: [{ status: 'in_progress', conclusion: null }] }).reason, 'ci-checks-pending');
  assert.equal(evaluateMergeGate({ ...baseArgs, checks: [{ state: 'pending' }] }).reason, 'ci-checks-pending');
  assert.equal(evaluateMergeGate({ ...baseArgs, checks: [{ status: 'completed', conclusion: 'action_required', jobId: 9 }] }).reason, 'ci-checks-failed');

  const flake = evaluateMergeGate({
    ...baseArgs,
    checks: [
      { name: 'lint', status: 'completed', conclusion: 'success' },
      { name: 'unit', status: 'completed', conclusion: 'failure', details_url: 'https://github.com/acme/demo/actions/runs/500/job/901' },
    ],
    flakeRerunsUsed: 0,
  });
  assert.equal(flake.action, 'rerun-flake');

  const exhausted = evaluateMergeGate({
    ...baseArgs,
    checks: [{ name: 'unit', status: 'completed', conclusion: 'failure', jobId: 901 }],
    flakeRerunsUsed: 1,
  });
  assert.equal(exhausted.reason, 'flake-rerun-exhausted');

  const boolAndStatusPass = evaluateMergeGate({
    ...baseArgs,
    checks: [{ name: 'unit', passed: true }, { state: 'success' }],
    mergeQueueEnabled: true,
  });
  assert.equal(boolAndStatusPass.action, 'enqueue-mq');
  assert.deepEqual(Object.keys(boolAndStatusPass).sort(), ['action', 'headSha', 'matchedProtectedPaths', 'reason']);

  assert.equal(evaluateMergeGate({ ...baseArgs, checks: [{ name: 'ci', passed: true }], mergeQueueEnabled: false }).action, 'merge-squash');
  assert.equal(evaluateMergeGate({
    ...baseArgs,
    checks: [{ name: 'ci', passed: true }],
    mergeQueueEnabled: false,
    repoSettings: { allow_squash_merge: false, allow_merge_commit: true },
  }).action, 'merge-commit');
  assert.equal(evaluateMergeGate({
    ...baseArgs,
    checks: [{ name: 'ci', passed: true }],
    mergeQueueEnabled: false,
    repoSettings: { allow_squash_merge: false, allow_merge_commit: false },
  }).reason, 'no-allowed-merge-method');
  assert.equal(evaluateMergeGate({
    ...baseArgs,
    config: { mode: 'auto', merge_strategy: 'squash' },
    checks: [{ name: 'ci', passed: true }],
    repoSettings: { allow_squash_merge: false, allow_merge_commit: true },
  }).reason, 'squash-merge-disallowed');
  assert.equal(evaluateMergeGate({
    ...baseArgs,
    config: { mode: 'auto', merge_strategy: 'merge' },
    checks: [{ name: 'ci', passed: true }],
    repoSettings: { allow_squash_merge: true, allow_merge_commit: false },
  }).action, 'merge-squash');
  assert.equal(evaluateMergeGate({
    ...baseArgs,
    config: { mode: 'auto', merge_strategy: 'merge' },
    checks: [{ name: 'ci', passed: true }],
    repoSettings: { allow_squash_merge: false, allow_merge_commit: false },
  }).reason, 'no-allowed-merge-method');
});

test('M4: executeMergeGate fetches live PR first, skips mutations on holds, avoids redundant GraphQL, and executes MQ/squash/flake safely', async () => {
  const mutCalls = [];
  const held = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'observe' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    ghApi: async ({ method, path }) => {
      if (method !== 'GET') mutCalls.push({ method, path });
      if (path === 'repos/acme/demo/pulls/42') return makePull();
      throw new Error(`unexpected ${method} ${path}`);
    },
    ghGraphql: async () => { throw new Error('should not call GraphQL when caller supplied metadata'); },
  });
  assert.equal(held.action, 'held-observe');
  assert.equal(held.executed, false);
  assert.equal(mutCalls.length, 0);

  const driftRes = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto' },
    receipts: makeReceipts(SHA_A),
    ghApi: async () => makePull({ head: { sha: SHA_B } }),
  });
  assert.equal(driftRes.action, 'blocked');
  assert.equal(driftRes.reason, 'head-sha-mismatch');
  assert.equal(driftRes.executed, false);

  const truncatedGql = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    ghApi: async () => makePull(),
    ghGraphql: async () => ({
      data: {
        repository: {
          squashMergeAllowed: true,
          mergeCommitAllowed: true,
          mergeQueue: null,
          pullRequest: { id: 'PR_42', reviewThreads: { nodes: [{ isResolved: true }], pageInfo: { hasNextPage: true } } },
        },
      },
    }),
  });
  assert.equal(truncatedGql.action, 'blocked');
  assert.equal(truncatedGql.reason, 'review-threads-truncated');

  const rerunPosts = [];
  const rerunRes = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    checks: [
      { status: 'completed', conclusion: 'failure', details_url: 'https://github.com/acme/demo/actions/runs/500/job/901' },
      { status: 'completed', conclusion: 'failure', details_url: 'https://github.com/acme/demo/actions/runs/600' },
    ],
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
      if (method === 'POST') { rerunPosts.push(path); return { ok: true }; }
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(rerunRes.action, 'rerun-flake');
  assert.equal(rerunRes.executed, true);
  assert.deepEqual(rerunPosts, [
    'repos/acme/demo/actions/jobs/901/rerun',
    'repos/acme/demo/actions/runs/600/rerun-failed-jobs',
  ]);

  const gqlSeen = [];
  const mqRes = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    checks: [{ name: 'ci', passed: true }],
    mergeQueueEnabled: true,
    ghApi: async () => makePull({ node_id: 'PR_NODE_42' }),
    ghGraphql: async ({ query, variables }) => {
      gqlSeen.push({ query, variables });
      return { data: { enqueuePullRequest: { mergeQueueEntry: { id: 'MQE_1', state: 'QUEUED', position: 1 } } } };
    },
  });
  assert.equal(mqRes.action, 'enqueue-mq');
  assert.equal(mqRes.executed, true);
  assert.equal(gqlSeen.length, 1);
  assert.deepEqual(gqlSeen[0].variables, { pullRequestId: 'PR_NODE_42', expectedHeadOid: SHA_A });

  const mergeBodies = [];
  const squashRes = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    checks: [{ name: 'ci', passed: true }],
    ghApi: async ({ method, path, body }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
      if (method === 'PUT' && path === 'repos/acme/demo/pulls/42/merge') {
        mergeBodies.push(body);
        return { merged: true, sha: SHA_A };
      }
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(squashRes.action, 'merge-squash');
  assert.equal(squashRes.executed, true);
  assert.deepEqual(mergeBodies, [{ sha: SHA_A, merge_method: 'squash' }]);

  const redactedErr = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    ghApi: async () => { throw new Error(`boom token=${FAKE_GH_TOKEN} webhook=${FAKE_DISCORD_URL}`); },
  });
  assert.equal(redactedErr.action, 'blocked');
  assert.equal(redactedErr.reason.includes(FAKE_GH_TOKEN), false);
  assert.equal(redactedErr.reason.includes('abcdefghijklmnopqrstuvwxyz123456'), false);
  assert.equal(redactedErr.reason.includes('123456789012345678'), false);
});

// ============================================================================
// F18: post-merge-breaker.mjs
// ============================================================================

test('B1: checkPostMergeHealth detects base-ci-red accurately without false trips on pre-existing red or recovered CI', () => {
  const watched = [{ merge_commit_sha: SHA_A, prNumber: 42, merged_at: '2026-11-27T08:10:00Z' }];

  const trippedNewestFirst = checkPostMergeHealth({
    watchedMerges: watched,
    baseCiRuns: [
      { id: 102, name: 'CI', status: 'completed', conclusion: 'failure', head_sha: SHA_A, created_at: '2026-11-27T08:12:00Z' },
      { id: 101, name: 'CI', status: 'completed', conclusion: 'success', head_sha: SHA_BASE, created_at: '2026-11-27T08:00:00Z' },
    ],
  });
  assert.equal(trippedNewestFirst.tripped, true);
  assert.equal(trippedNewestFirst.trigger, 'base-ci-red');
  assert.equal(trippedNewestFirst.evidence.headSha, SHA_A);
  assert.equal(trippedNewestFirst.evidence.previousGreenSha, SHA_BASE);

  const preExistingRed = checkPostMergeHealth({
    watchedMerges: watched,
    baseCiRuns: [
      { id: 100, name: 'CI', status: 'completed', conclusion: 'failure', head_sha: SHA_BASE, created_at: '2026-11-27T07:50:00Z' },
      { id: 102, name: 'CI', status: 'completed', conclusion: 'failure', head_sha: SHA_A, created_at: '2026-11-27T08:12:00Z' },
    ],
  });
  assert.equal(preExistingRed.tripped, false);

  const recovered = checkPostMergeHealth({
    watchedMerges: watched,
    baseCiRuns: [
      { id: 101, name: 'CI', status: 'completed', conclusion: 'success', head_sha: SHA_BASE, created_at: '2026-11-27T08:00:00Z' },
      { id: 102, name: 'CI', status: 'completed', conclusion: 'failure', head_sha: SHA_A, created_at: '2026-11-27T08:12:00Z' },
      { id: 103, name: 'CI', status: 'completed', conclusion: 'success', head_sha: SHA_B, created_at: '2026-11-27T08:20:00Z' },
    ],
  });
  assert.equal(recovered.tripped, false);
});

test('B2: checkPostMergeHealth detects reverts via structured fields, git trailer, and GitHub Revert headers only', () => {
  const watched = [{ mergeSha: SHA_A, prNumber: 42 }];

  const byStructSha = checkPostMergeHealth({
    watchedMerges: watched,
    recentCommits: [{ sha: SHA_B, reverted_sha: SHA_A.slice(0, 12) }],
  });
  assert.equal(byStructSha.tripped, true);
  assert.equal(byStructSha.trigger, 'revert-detected');
  assert.equal(byStructSha.evidence.matchedBy, 'structured-sha');

  const byStructPr = checkPostMergeHealth({
    watchedMerges: watched,
    recentCommits: [{ sha: SHA_B, revertedPrNumber: 42 }],
  });
  assert.equal(byStructPr.tripped, true);
  assert.equal(byStructPr.evidence.matchedBy, 'structured-pr');

  const byTrailer = checkPostMergeHealth({
    watchedMerges: watched,
    recentCommits: [{ sha: SHA_B, message: `Undo change\n\nThis reverts merge commit ${SHA_A}.` }],
  });
  assert.equal(byTrailer.tripped, true);
  assert.equal(byTrailer.evidence.matchedBy, 'git-revert-trailer');

  const byGhHeader = checkPostMergeHealth({
    watchedMerges: watched,
    recentCommits: [{ sha: SHA_B, title: 'Revert "Fix parser edge case (#42)" (#99)' }],
  });
  assert.equal(byGhHeader.tripped, true);
  assert.equal(byGhHeader.evidence.revertedPrNumber, 42);
  assert.equal(byGhHeader.evidence.matchedBy, 'github-revert-header');

  const selfCommitIgnored = checkPostMergeHealth({
    watchedMerges: watched,
    recentCommits: [{ sha: SHA_A, message: `This reverts commit ${SHA_A}` }],
  });
  assert.equal(selfCommitIgnored.tripped, false);

  const unrelatedProseIgnored = checkPostMergeHealth({
    watchedMerges: watched,
    recentCommits: [{ sha: SHA_B, message: 'We thought about reverting something earlier, all good now (#999)' }],
  });
  assert.equal(unrelatedProseIgnored.tripped, false);
});

test('B3: checkPostMergeHealth detects reopened watched issues with deduplication and validates threshold', () => {
  const watched = [{ mergeSha: SHA_A, closed_issues: [10, 11, 12] }];

  const below = checkPostMergeHealth({
    watchedMerges: watched,
    reopenedIssues: [10, { number: 10, state: 'open' }, { number: 11, state: 'closed' }, 999],
  });
  assert.equal(below.tripped, false);

  const tripped = checkPostMergeHealth({
    watchedMerges: watched,
    reopenedIssues: [10, { issueNumber: 12, state: 'open' }, 10],
  });
  assert.equal(tripped.tripped, true);
  assert.equal(tripped.trigger, 'reopened-issues');
  assert.deepEqual(tripped.evidence, { threshold: 2, count: 2, issues: [10, 12] });

  assert.throws(() => checkPostMergeHealth({ watchedMerges: watched, reopenThreshold: 0 }), RangeError);
  assert.throws(() => checkPostMergeHealth({ watchedMerges: watched, reopenThreshold: Number.NaN }), RangeError);
});

test('B4: circuit breaker persists atomically, redacts secrets, survives lock contention, fails closed on corruption/symlinks, and clears sticky auto', t => {
  const stateRoot = makeTempDir(t, 'pdd-ap-breaker-');
  const repoKey = '../../Evil/Traversal-Repo';

  const initial = readBreakerState({ stateRoot, repoKey });
  assert.equal(initial.active, false);
  assert.equal(initial.forcedMode, null);

  const tripped = tripCircuitBreaker({
    stateRoot,
    repoKey,
    reason: `CI red token=${FAKE_GH_TOKEN}`,
    evidence: { webhook: FAKE_SLACK_URL, workflow: 'CI' },
    now: () => Date.parse('2026-11-27T08:00:00.000Z'),
  });
  assert.equal(tripped.active, true);
  assert.equal(tripped.forcedMode, 'observe');
  assert.equal(tripped.stickyAuto, false);
  assert.equal(tripped.lockContended, false);
  assert.ok(tripped.statePath.startsWith(join(stateRoot, 'breaker')));
  assert.equal(tripped.reason.includes(FAKE_GH_TOKEN), false);
  assert.equal(JSON.stringify(tripped.evidence).includes(FAKE_SLACK_URL), false);
  if (process.platform !== 'win32') {
    assert.equal(statSync(tripped.statePath).mode & 0o777, 0o600);
  }

  // Area 2 P1#6: Active lock contention must NEVER drop a breaker trip (via .trip latch)
  const breakerDir = join(stateRoot, 'breaker');
  const lockFile = `${shortHash(repoKey.trim().toLowerCase())}.lock`;
  const releaseLock = acquireRunLock(breakerDir, lockFile);
  try {
    const contended = tripCircuitBreaker({
      stateRoot,
      repoKey,
      reason: 'revert-detected',
      now: () => Date.parse('2026-11-27T08:05:00.000Z'),
    });
    assert.equal(contended.lockContended, true);
    assert.equal(contended.active, true);
    assert.equal(readBreakerState({ stateRoot, repoKey }).active, true);
  } finally {
    releaseLock();
  }

  // Older clear must NOT erase newer concurrent .trip latch, whereas newer clear succeeds
  const clearedOlder = clearBreakerState({
    stateRoot,
    repoKey,
    now: () => Date.parse('2026-11-27T08:04:00.000Z'),
  });
  assert.equal(clearedOlder.active, false);
  assert.equal(readBreakerState({ stateRoot, repoKey }).active, true);

  // Area 2 P0#5: clearBreakerState unconditionally clears sticky auto / tampered file
  writeFileSync(tripped.statePath, JSON.stringify({ v: 1, active: false, mode: 'auto', stickyAuto: true }), 'utf8');
  assert.equal(readBreakerState({ stateRoot, repoKey }).active, true);
  assert.equal(readBreakerState({ stateRoot, repoKey }).reason, 'corrupt-breaker-state');

  const cleared = clearBreakerState({
    stateRoot,
    repoKey,
    now: () => Date.parse('2026-11-27T08:10:00.000Z'),
  });
  assert.equal(cleared.active, false);
  assert.equal(cleared.forcedMode, 'observe');
  assert.equal(cleared.stickyAuto, false);
  const afterClear = readBreakerState({ stateRoot, repoKey });
  assert.equal(afterClear.active, false);
  assert.equal(afterClear.forcedMode, 'observe');

  // Truncated JSON fails closed
  writeFileSync(tripped.statePath, '{not-json', 'utf8');
  const corrupt = readBreakerState({ stateRoot, repoKey });
  assert.equal(corrupt.active, true);
  assert.equal(corrupt.forcedMode, 'observe');
  assert.equal(corrupt.reason, 'corrupt-breaker-state');

  // Symlink state file fails closed on read and throws on write
  const decoy = join(stateRoot, 'decoy.json');
  writeFileSync(decoy, '{"v":1,"active":false,"forcedMode":null,"stickyAuto":false,"reason":null,"evidence":null,"trippedAt":null,"clearedAt":null}', 'utf8');
  rmSync(tripped.statePath, { force: true });
  symlinkSync(decoy, tripped.statePath);
  const symRead = readBreakerState({ stateRoot, repoKey });
  assert.equal(symRead.active, true);
  assert.equal(symRead.reason, 'corrupt-breaker-state');
  assert.throws(() => tripCircuitBreaker({ stateRoot, repoKey }), err => err?.code === 'symlink_rejected');
});

test('M5: executeMergeGate lazy GraphQL/REST fetches, absent node_id fallback, merge-commit, and prototype safety', async t => {
  const stateRoot = makeTempDir(t, 'pdd-ap-m5-');
  const inactiveBreaker = readBreakerState({ stateRoot, repoKey: 'acme/demo' });
  const apiLog = [];
  const res = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 77,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    receipts: makeReceipts(SHA_A),
    breakerActive: inactiveBreaker,
    ghApi: async ({ method, path, body }) => {
      apiLog.push({ method, path, body });
      if (method === 'GET' && path === 'repos/acme/demo/pulls/77') return makePull({ number: 77, node_id: undefined });
      if (method === 'GET' && path === 'repos/acme/demo/pulls/77/files?per_page=100&page=1') return [{ filename: 'src/app.mjs' }];
      if (method === 'POST' && path === 'graphql' && body.query.includes('reviewThreads')) {
        return {
          data: {
            repository: {
              squashMergeAllowed: false,
              mergeCommitAllowed: true,
              mergeQueue: { id: 'MQ_1' },
              pullRequest: { id: 'PR_FETCHED_77', reviewThreads: { nodes: [{ isResolved: true }], pageInfo: { hasNextPage: false } } },
            },
          },
        };
      }
      if (method === 'GET' && path === `repos/acme/demo/commits/${SHA_A}/check-runs?per_page=100&page=1`) {
        return { check_runs: [{ name: 'ci', status: 'completed', conclusion: 'success' }] };
      }
      if (method === 'POST' && path === 'graphql' && body.query.includes('enqueuePullRequest')) {
        assert.deepEqual(body.variables, { pullRequestId: 'PR_FETCHED_77', expectedHeadOid: SHA_A });
        return { data: { enqueuePullRequest: { mergeQueueEntry: { id: 'MQE_77', state: 'QUEUED', position: 2 } } } };
      }
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(res.action, 'enqueue-mq');
  assert.equal(res.executed, true);
  assert.equal(apiLog.filter(c => c.path === 'graphql').length, 2);

  // Absent pull.node_id when caller supplied metadata still fetches PR_META_QUERY once for enqueue-mq
  let metaFetches = 0;
  const fallbackMq = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 78,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    checks: [{ name: 'ci', passed: true }],
    mergeQueueEnabled: true,
    ghApi: async () => makePull({ number: 78, node_id: undefined }),
    ghGraphql: async ({ query }) => {
      if (query.includes('reviewThreads')) {
        metaFetches += 1;
        return {
          data: {
            repository: {
              squashMergeAllowed: true,
              mergeCommitAllowed: true,
              mergeQueue: { id: 'MQ_1' },
              pullRequest: { id: 'PR_78', reviewThreads: { nodes: [], pageInfo: { hasNextPage: false } } },
            },
          },
        };
      }
      return { data: { enqueuePullRequest: { mergeQueueEntry: { id: 'MQE_78', state: 'QUEUED', position: 1 } } } };
    },
  });
  assert.equal(fallbackMq.action, 'enqueue-mq');
  assert.equal(fallbackMq.executed, true);
  assert.equal(metaFetches, 1);

  // merge-commit execution & conflicting crossFamily/cross_family rejection
  const commitBodies = [];
  const mcRes = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 79,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'merge' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    checks: [{ name: 'ci', passed: true }],
    ghApi: async ({ method, path, body }) => {
      if (method === 'GET') return makePull({ number: 79 });
      commitBodies.push({ path, body });
      return { merged: true, sha: SHA_A };
    },
  });
  assert.equal(mcRes.action, 'merge-commit');
  assert.equal(mcRes.executed, true);
  assert.deepEqual(commitBodies, [{ path: 'repos/acme/demo/pulls/79/merge', body: { sha: SHA_A, merge_method: 'merge' } }]);

  const conflictCf = evaluateMergeGate({
    pull: makePull(),
    baseBranch: 'main',
    expectedRepo: 'acme/demo',
    verifiedHeadSha: SHA_A,
    changedFiles: ['src/app.mjs'],
    config: { mode: 'auto' },
    receipts: makeReceipts(SHA_A, { review: { headSha: SHA_A, passed: true, crossFamily: true, cross_family: false } }),
    checks: [{ name: 'ci', passed: true }],
    unresolvedThreads: 0,
  });
  assert.equal(conflictCf.action, 'blocked');
  assert.equal(conflictCf.reason, 'conflicting-cross-family-flag');
});

test('B5: multi-workflow CI isolation, camelCase aliases, array evidence round-trip, symlink breakerDir, and invalid repoKey', t => {
  const health = checkPostMergeHealth({
    watchedMerges: [{ mergeSha: SHA_A, pr: 42, mergedAt: '2026-11-27T08:10:00Z' }],
    baseCiRuns: [
      { runId: 1, workflowName: 'Lint', status: 'completed', conclusion: 'failure', headSha: SHA_BASE, runNumber: 1 },
      { runId: 2, workflowName: 'Lint', status: 'completed', conclusion: 'failure', headSha: SHA_A, runNumber: 2 },
      { runId: 3, workflowName: 'Tests', status: 'completed', conclusion: 'success', headSha: SHA_BASE, runNumber: 10 },
      { runId: 4, workflowName: 'Tests', status: 'completed', conclusion: 'timed_out', headSha: SHA_A, runNumber: 11 },
    ],
  });
  assert.equal(health.tripped, true);
  assert.equal(health.trigger, 'base-ci-red');
  assert.equal(health.evidence.workflow, 'Tests');

  const stateRoot = makeTempDir(t, 'pdd-ap-b5-');
  const arrTripped = tripCircuitBreaker({
    stateRoot,
    repoKey: 'acme/demo',
    evidence: ['item-1', 'item-2'],
    now: () => Date.parse('2026-11-27T09:00:00.000Z'),
  });
  assert.deepEqual(arrTripped.evidence, { value: ['item-1', 'item-2'] });
  const roundTripped = readBreakerState({ stateRoot, repoKey: 'acme/demo' });
  assert.equal(roundTripped.active, true);
  assert.equal(roundTripped.reason, 'post-merge-breaker-tripped');
  assert.deepEqual(roundTripped.evidence, { value: ['item-1', 'item-2'] });

  const symRoot = makeTempDir(t, 'pdd-ap-b5-sym-');
  const realTarget = join(symRoot, 'real-dir');
  mkdirSync(realTarget, { recursive: true });
  symlinkSync(realTarget, join(symRoot, 'breaker'));
  const symDirState = readBreakerState({ stateRoot: symRoot, repoKey: 'acme/demo' });
  assert.equal(symDirState.active, true);
  assert.equal(symDirState.reason, 'corrupt-breaker-state');

  assert.throws(() => tripCircuitBreaker({ stateRoot, repoKey: '' }), err => err?.code === 'invalid_repo_key');
  assert.throws(() => tripCircuitBreaker({ stateRoot, repoKey: 'acme/bad\0repo' }), err => err?.code === 'invalid_repo_key');
});

test('V10: regression — dotfile scripts, monorepo nested helpers, real git rename, trailing-slash symlink, and non-boolean check.passed', async t => {
  for (const path of [
    '.evil.sh',
    'src/.evil.sh',
    'src/.evil.bash',
    'src/.evil.zsh',
    'src/.evil.ps1',
    'src/.evil.bat',
    'src/.evil.cmd',
    'packages/a/test/helpers/evil.mjs',
    'packages/a/test/setup.mjs',
    'packages/a/.husky',
  ]) {
    const res = detectBuildScriptEdits([path]);
    assert.equal(res.hasUntrustedScriptEdits, true, `expected untrusted edit for ${path}`);
    assert.deepEqual(res.matchedFiles, [path]);
  }
  assert.deepEqual(detectBuildScriptEdits(['packages/a/test/unit.test.mjs', 'src/.dotfiles/app.mjs']), {
    hasUntrustedScriptEdits: false,
    matchedFiles: [],
  });

  // Real git rename of a script into docs/ must trigger review-before-exec with 0 downstream commands
  const root = makeTempDir(t, 'pdd-ap-rename-');
  const bare = join(root, 'origin.git');
  const wt = join(root, 'repo');
  mkdirSync(bare, { recursive: true });
  mkdirSync(wt, { recursive: true });
  gitRun(bare, ['init', '--bare']);
  gitRun(wt, ['init', '-b', 'main']);
  gitRun(wt, ['remote', 'add', 'origin', bare]);
  mkdirSync(join(wt, 'scripts'), { recursive: true });
  writeFileSync(join(wt, 'scripts', 'check.sh'), '#!/bin/sh\necho ok\n');
  gitRun(wt, ['add', '.']);
  gitRun(wt, ['commit', '-m', 'init']);
  gitRun(wt, ['push', '-u', 'origin', 'main']);
  gitRun(wt, ['checkout', '-b', 'feat/rename']);
  mkdirSync(join(wt, 'docs'), { recursive: true });
  gitRun(wt, ['mv', 'scripts/check.sh', 'docs/notes.txt']);
  gitRun(wt, ['commit', '-m', 'rename script']);
  const headSha = gitRun(wt, ['rev-parse', 'HEAD']).trim();
  const sentinel = join(root, 'downstream-ran.txt');
  const fakePdd = makeFakePddBin(root, `
    import { writeFileSync } from 'node:fs';
    writeFileSync(${JSON.stringify(sentinel)}, 'ran');
  `);
  const renameRes = await runVerifyGate({
    worktreePath: wt,
    baseRef: 'main',
    expectedHeadSha: headSha,
    pddBinPath: fakePdd,
    config: { verify_command: [process.execPath, fakePdd, 'repo-tests'] },
  });
  assert.equal(renameRes.passed, false);
  assert.equal(renameRes.reviewBeforeExecRequired, true);
  assert.ok(renameRes.untrustedScriptEdits.includes('scripts/check.sh'));
  assert.equal(existsSync(sentinel), false);

  // Trailing-slash symlink worktreePath must fail closed at preflight-worktree with 0 subprocesses
  const symRoot = makeTempDir(t, 'pdd-ap-sym-slash-');
  const realDir = join(symRoot, 'real');
  const linkDir = join(symRoot, 'link');
  mkdirSync(realDir, { recursive: true });
  symlinkSync(realDir, linkDir);
  let ran = false;
  const slashSymRes = await runVerifyGate({
    worktreePath: `${linkDir}/`,
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    pddBinPath: '/abs/pdd.mjs',
    execFn: async () => { ran = true; return { exitCode: 0, stdout: '' }; },
  });
  assert.equal(slashSymRes.passed, false);
  assert.equal(slashSymRes.checks[0].name, 'preflight-worktree');
  assert.equal(ran, false);

  // Non-boolean check.passed must fail closed
  assert.deepEqual(
    verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, checks: [{ name: 'a', passed: 'false', exitCode: 0 }] }, SHA_A),
    { valid: false, reason: 'invalid-or-failed-checks' },
  );
  assert.deepEqual(
    verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, checks: [{ name: 'a', passed: null, exitCode: 0 }] }, SHA_A),
    { valid: false, reason: 'invalid-or-failed-checks' },
  );
  assert.deepEqual(
    verifyReceiptMatchesHead({ headSha: SHA_A, passed: true, checks: [{ name: 'a', exitCode: 0 }] }, SHA_A),
    { valid: true, reason: 'ok' },
  );
});

test('M6: regression — renamed protected previous_filename hold, dual must_fix/mustFix validation, and non-boolean GraphQL hasNextPage', async () => {
  for (const [oldPath, newPath] of [
    ['CODEOWNERS', 'docs/old.txt'],
    ['.github/workflows/ci.yml', 'docs/disabled.txt'],
  ]) {
    const mutations = [];
    const res = await executeMergeGate({
      owner: 'acme',
      repo: 'demo',
      prNumber: 42,
      expectedHeadSha: SHA_A,
      baseBranch: 'main',
      config: { mode: 'auto', merge_strategy: 'squash' },
      receipts: makeReceipts(SHA_A),
      unresolvedThreads: 0,
      breakerActive: false,
      checks: [{ name: 'ci', status: 'completed', conclusion: 'success' }],
      ghApi: async ({ method, path }) => {
        if (method !== 'GET') mutations.push({ method, path });
        if (path === 'repos/acme/demo/pulls/42') return makePull();
        if (path.includes('/files')) return [{ filename: newPath, status: 'renamed', previous_filename: oldPath }];
        throw new Error(`unexpected ${method} ${path}`);
      },
    });
    assert.equal(res.action, 'held-protected', `expected held-protected for rename ${oldPath} -> ${newPath}`);
    assert.equal(res.executed, false);
    assert.ok(res.matchedProtectedPaths.includes(oldPath));
    assert.equal(mutations.length, 0);
  }

  // Dual must_fix / mustFix must validate both independently
  const dualBlocked = evaluateMergeGate({
    pull: makePull(),
    baseBranch: 'main',
    expectedRepo: 'acme/demo',
    verifiedHeadSha: SHA_A,
    changedFiles: ['src/app.mjs'],
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A, { review: { headSha: SHA_A, passed: true, crossFamily: true, must_fix: [], mustFix: ['SQL injection'] } }),
    checks: [{ name: 'ci', passed: true }],
    unresolvedThreads: 0,
    breakerActive: false,
  });
  assert.equal(dualBlocked.action, 'blocked');
  assert.equal(dualBlocked.reason, 'review-has-must-fix');

  const dualNullBlocked = evaluateMergeGate({
    pull: makePull(),
    baseBranch: 'main',
    expectedRepo: 'acme/demo',
    verifiedHeadSha: SHA_A,
    changedFiles: ['src/app.mjs'],
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A, { review: { headSha: SHA_A, passed: true, crossFamily: true, must_fix: [], mustFix: null } }),
    checks: [{ name: 'ci', passed: true }],
    unresolvedThreads: 0,
    breakerActive: false,
  });
  assert.equal(dualNullBlocked.action, 'blocked');
  assert.equal(dualNullBlocked.reason, 'review-has-must-fix');

  // GraphQL missing or non-boolean pageInfo.hasNextPage must fail closed
  for (const pageInfo of [{}, { hasNextPage: null }, { hasNextPage: 'false' }]) {
    const res = await executeMergeGate({
      owner: 'acme',
      repo: 'demo',
      prNumber: 42,
      expectedHeadSha: SHA_A,
      baseBranch: 'main',
      config: { mode: 'auto', merge_strategy: 'squash' },
      receipts: makeReceipts(SHA_A),
      changedFiles: ['src/app.mjs'],
      checks: [{ name: 'ci', passed: true }],
      ghApi: async () => makePull(),
      ghGraphql: async () => ({
        data: {
          repository: {
            squashMergeAllowed: true,
            mergeCommitAllowed: true,
            mergeQueue: null,
            pullRequest: { id: 'PR_42', reviewThreads: { nodes: [{ isResolved: true }], pageInfo } },
          },
        },
      }),
    });
    assert.equal(res.action, 'blocked');
    assert.equal(res.reason, 'invalid-pr-meta');
    assert.equal(res.executed, false);
  }
});

test('M7: regression — unresolvedThreads array normalization, pullRequest.mergeQueue + REST repo-settings fallback, and actions/runs flake rerun fallback', async () => {
  const baseEval = {
    pull: makePull(),
    baseBranch: 'main',
    expectedRepo: 'acme/demo',
    verifiedHeadSha: SHA_A,
    changedFiles: ['src/app.mjs'],
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    receipts: makeReceipts(SHA_A),
    checks: [{ name: 'ci', status: 'completed', conclusion: 'success' }],
    breakerActive: false,
    mergeQueueEnabled: true,
  };

  // RC-1: unresolvedThreads accepts empty/resolved arrays, blocks unresolved/non-object/sparse/prototype entries, and rejects non-int non-array values
  assert.equal(evaluateMergeGate({ ...baseEval, config: { mode: 'observe' }, unresolvedThreads: [] }).action, 'held-observe');
  assert.equal(evaluateMergeGate({ ...baseEval, unresolvedThreads: [] }).action, 'enqueue-mq');
  assert.equal(evaluateMergeGate({ ...baseEval, unresolvedThreads: [{ isResolved: true }] }).action, 'enqueue-mq');
  for (const unresolved of [[{ isResolved: false }], [{ isResolved: 'true' }], [{}], ['t1'], [null], new Array(1), [Object.create({ isResolved: true })]]) {
    const r = evaluateMergeGate({ ...baseEval, unresolvedThreads: unresolved });
    assert.equal(r.action, 'blocked');
    assert.equal(r.reason, 'unresolved-review-threads');
  }
  for (const bad of [undefined, null, -1, 1.5, Number.NaN, '0', false, { isResolved: true }]) {
    const r = evaluateMergeGate({ ...baseEval, unresolvedThreads: bad });
    assert.equal(r.action, 'blocked');
    assert.equal(r.reason, 'unknown-unresolved-threads');
  }

  // RC-1 in executeMergeGate: array unresolvedThreads: [] allows check-runs fetch in auto mode
  const arrExec = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: [],
    breakerActive: false,
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
      if (method === 'GET' && path === `repos/acme/demo/commits/${SHA_A}/check-runs?per_page=100&page=1`) return { check_runs: [{ name: 'ci', status: 'completed', conclusion: 'success' }] };
      if (method === 'PUT' && path === 'repos/acme/demo/pulls/42/merge') return { merged: true, sha: SHA_A };
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(arrExec.action, 'merge-squash');
  assert.equal(arrExec.executed, true);

  // RC-2: pullRequest.mergeQueue without repository.mergeQueue + REST GET repos/{o}/{r} fallback
  const minPull = makePull({ node_id: undefined, base: { ref: 'main', repo: { full_name: 'acme/demo' } } });
  const mqCalls = [];
  const prMqRes = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    breakerActive: false,
    ghApi: async ({ method, path }) => {
      mqCalls.push(`${method} ${path}`);
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return minPull;
      if (method === 'GET' && path === `repos/acme/demo/commits/${SHA_A}/check-runs?per_page=100&page=1`) return { check_runs: [{ name: 'ci', status: 'completed', conclusion: 'success' }] };
      if (method === 'GET' && path === 'repos/acme/demo') return { allow_squash_merge: true, allow_merge_commit: false, merge_queue_enabled: true };
      throw new Error(`unexpected ${method} ${path}`);
    },
    ghGraphql: async ({ query, variables }) => {
      if (query.includes('reviewThreads')) {
        assert.match(query, /pullRequest\(number:\s*\$number\)\s*\{[^}]*mergeQueue\s*\{\s*id\s*\}/);
        return { data: { repository: { pullRequest: { id: 'PR_MQ_42', mergeQueue: { id: 'MQ_PR_1' }, reviewThreads: { nodes: [], pageInfo: { hasNextPage: false } } } } } };
      }
      assert.deepEqual(variables, { pullRequestId: 'PR_MQ_42', expectedHeadOid: SHA_A });
      return { data: { enqueuePullRequest: { mergeQueueEntry: { id: 'MQE_42', state: 'QUEUED', position: 1 } } } };
    },
  });
  assert.equal(prMqRes.action, 'enqueue-mq');
  assert.equal(prMqRes.executed, true);
  assert.ok(mqCalls.includes('GET repos/acme/demo'));

  // RC-2: REST GET repos/{o}/{r} fallback enforces allow_squash_merge: false when GraphQL/PR omit flags
  const restMergeMethods = [];
  const restFallbackRes = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    checks: [{ name: 'ci', passed: true }],
    breakerActive: false,
    ghApi: async ({ method, path, body }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return minPull;
      if (method === 'GET' && path === 'repos/acme/demo') return { allow_squash_merge: false, allow_merge_commit: true, merge_queue_enabled: false };
      if (method === 'PUT' && path === 'repos/acme/demo/pulls/42/merge') { restMergeMethods.push(body.merge_method); return { merged: true, sha: SHA_A }; }
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(restFallbackRes.action, 'merge-commit');
  assert.equal(restFallbackRes.executed, true);
  assert.deepEqual(restMergeMethods, ['merge']);

  const restErrRes = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    checks: [{ name: 'ci', passed: true }],
    breakerActive: false,
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return minPull;
      if (method === 'GET' && path === 'repos/acme/demo') throw new Error('HTTP 503');
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(restErrRes.action, 'blocked');
  assert.match(restErrRes.reason, /^repo-settings-fetch-failed:/);
  assert.equal(restErrRes.executed, false);

  // RC-3: check-run without id/details_url resolved via actions/runs?head_sha=<sha>&per_page=100&page=1 -> 1x POST rerun-failed-jobs
  const rerunCalls = [];
  const runsQueries = [];
  const flakeFromRuns = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    breakerActive: false,
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
      if (method === 'GET' && path === `repos/acme/demo/commits/${SHA_A}/check-runs?per_page=100&page=1`) return { check_runs: [{ name: 'ci', status: 'completed', conclusion: 'failure' }] };
      if (method === 'GET' && path.startsWith('repos/acme/demo/actions/runs?')) {
        runsQueries.push(path);
        return { workflow_runs: [{ id: 7001, name: 'ci', head_sha: SHA_A, status: 'completed', conclusion: 'failure', rerunCount: 0 }] };
      }
      if (method === 'POST') { rerunCalls.push(path); return { ok: true }; }
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(flakeFromRuns.action, 'rerun-flake');
  assert.equal(flakeFromRuns.executed, true);
  assert.deepEqual(runsQueries, [`repos/acme/demo/actions/runs?head_sha=${SHA_A}&per_page=100&page=1`]);
  assert.deepEqual(rerunCalls, ['repos/acme/demo/actions/runs/7001/rerun-failed-jobs']);

  // RC-3: 2nd attempt blocked via rerunCount: 1 or run_attempt: 2 with zero POST calls
  for (const runPatch of [{ rerunCount: 1 }, { run_attempt: 2 }]) {
    const posts = [];
    const exhaustedRes = await executeMergeGate({
      owner: 'acme',
      repo: 'demo',
      prNumber: 42,
      expectedHeadSha: SHA_A,
      baseBranch: 'main',
      config: { mode: 'auto', merge_strategy: 'squash' },
      receipts: makeReceipts(SHA_A),
      changedFiles: ['src/app.mjs'],
      unresolvedThreads: 0,
      breakerActive: false,
      ghApi: async ({ method, path }) => {
        if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
        if (method === 'GET' && path.includes('/check-runs')) return { check_runs: [{ name: 'ci', status: 'completed', conclusion: 'failure' }] };
        if (method === 'GET' && path.includes('/actions/runs?')) return { workflow_runs: [{ id: 7001, name: 'ci', head_sha: SHA_A, status: 'completed', conclusion: 'failure', ...runPatch }] };
        if (method === 'POST') { posts.push(path); return { ok: true }; }
        throw new Error(`unexpected ${method} ${path}`);
      },
    });
    assert.equal(exhaustedRes.action, 'blocked');
    assert.equal(exhaustedRes.reason, 'flake-rerun-exhausted');
    assert.equal(exhaustedRes.executed, false);
    assert.equal(posts.length, 0);
  }

  // RC-3: non-retryable failure, wrong-SHA workflow run, and actions/runs lookup failure all fail closed as blocked
  for (const scenario of ['non-retryable', 'wrong-sha', 'lookup-error']) {
    const posts = [];
    const blkRes = await executeMergeGate({
      owner: 'acme',
      repo: 'demo',
      prNumber: 42,
      expectedHeadSha: SHA_A,
      baseBranch: 'main',
      config: { mode: 'auto', merge_strategy: 'squash' },
      receipts: makeReceipts(SHA_A),
      changedFiles: ['src/app.mjs'],
      unresolvedThreads: 0,
      breakerActive: false,
      ghApi: async ({ method, path }) => {
        if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
        if (method === 'GET' && path.includes('/check-runs')) {
          return { check_runs: [{ name: 'ci', status: 'completed', conclusion: scenario === 'non-retryable' ? 'action_required' : 'failure' }] };
        }
        if (method === 'GET' && path.includes('/actions/runs?')) {
          if (scenario === 'lookup-error') throw new Error('HTTP 500');
          return { workflow_runs: [{ id: 7001, name: 'ci', head_sha: scenario === 'wrong-sha' ? SHA_B : SHA_A, status: 'completed', conclusion: 'failure', rerunCount: 0 }] };
        }
        if (method === 'POST') { posts.push(path); return { ok: true }; }
        throw new Error(`unexpected ${method} ${path}`);
      },
    });
    assert.equal(blkRes.action, 'blocked', scenario);
    if (scenario === 'lookup-error') assert.match(blkRes.reason, /^actions-runs-fetch-failed:/);
    else assert.equal(blkRes.reason, 'ci-checks-failed', scenario);
    assert.equal(blkRes.executed, false, scenario);
    assert.equal(posts.length, 0, scenario);
  }

  // RC-3: empty check-runs resolved via actions/runs?head_sha=<sha> (failure -> 1x rerun-failed-jobs; success -> merge-squash)
  const emptyCheckPosts = [];
  const emptyCheckRerun = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    breakerActive: false,
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
      if (method === 'GET' && path.includes('/check-runs')) return { check_runs: [] };
      if (method === 'GET' && path.includes('/actions/runs?')) return { workflow_runs: [{ id: 8002, name: 'ci', head_sha: SHA_A, status: 'completed', conclusion: 'failure', rerunCount: 0 }] };
      if (method === 'POST') { emptyCheckPosts.push(path); return { ok: true }; }
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(emptyCheckRerun.action, 'rerun-flake');
  assert.equal(emptyCheckRerun.executed, true);
  assert.deepEqual(emptyCheckPosts, ['repos/acme/demo/actions/runs/8002/rerun-failed-jobs']);

  const emptyCheckPass = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    breakerActive: false,
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
      if (method === 'GET' && path.includes('/check-runs')) return { check_runs: [] };
      if (method === 'GET' && path.includes('/actions/runs?')) return { workflow_runs: [{ id: 8003, name: 'ci', head_sha: SHA_A, status: 'completed', conclusion: 'success', rerunCount: 0 }] };
      if (method === 'PUT' && path === 'repos/acme/demo/pulls/42/merge') return { merged: true, sha: SHA_A };
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(emptyCheckPass.action, 'merge-squash');
  assert.equal(emptyCheckPass.executed, true);
});

test('M8: regression — actions/runs fail-closed, cancelled non-retryable, blocking workflow runs, partial repo flags, and dual-key runReruns', async () => {
  const realGhCheckRun = {
    id: 901,
    name: 'unit',
    status: 'completed',
    conclusion: 'failure',
    details_url: 'https://github.com/acme/demo/actions/runs/500/job/901',
  };
  const baseExec = {
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    breakerActive: false,
  };

  // RC3-06: check-run with id + details_url + omitted flakeRerunsUsed MUST fail closed on actions/runs 500, malformed payload, non-object item, or 10-page truncation
  for (const [label, expectedReasonRe, runsHandler] of [
    ['http-500', /^actions-runs-fetch-failed:/, () => { throw new Error(`HTTP 500 token=${FAKE_GH_TOKEN}`); }],
    ['malformed-shape', /^invalid-actions-runs-response$/, () => ({ workflow_runs: 'corrupt' })],
    ['non-object-item', /^invalid-actions-runs-response$/, () => ({ workflow_runs: [null] })],
    ['pagination-truncated', /^actions-runs-pagination-truncated$/, () => ({ workflow_runs: Array.from({ length: 100 }, (_, i) => ({ id: 1000 + i, head_sha: SHA_B, status: 'completed', conclusion: 'success' })) })],
  ]) {
    const posts = [];
    const res = await executeMergeGate({
      ...baseExec,
      ghApi: async ({ method, path }) => {
        if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
        if (method === 'GET' && path.includes('/check-runs')) return { check_runs: [realGhCheckRun] };
        if (method === 'GET' && path.includes('/actions/runs?')) return runsHandler();
        if (method === 'POST') { posts.push(path); return { ok: true }; }
        throw new Error(`unexpected ${method} ${path}`);
      },
    });
    assert.equal(res.action, 'blocked', label);
    assert.match(res.reason, expectedReasonRe, label);
    assert.equal(res.reason.includes(FAKE_GH_TOKEN), false, label);
    assert.equal(res.executed, false, label);
    assert.equal(posts.length, 0, label);
  }

  // RC3-03b: conclusion: 'cancelled' MUST block (never rerun) in evaluateMergeGate and executeMergeGate (check-runs & actions/runs)
  for (const conc of ['cancelled', 'CANCELLED']) {
    const evalCancelled = evaluateMergeGate({
      pull: makePull(),
      baseBranch: 'main',
      expectedRepo: 'acme/demo',
      verifiedHeadSha: SHA_A,
      changedFiles: ['src/app.mjs'],
      config: { mode: 'auto', merge_strategy: 'squash' },
      receipts: makeReceipts(SHA_A),
      checks: [{ name: 'ci', status: 'completed', conclusion: conc, jobId: 901, retryable: true }],
      unresolvedThreads: 0,
      breakerActive: false,
      flakeRerunsUsed: 0,
    });
    assert.equal(evalCancelled.action, 'blocked', conc);
    assert.equal(evalCancelled.reason, 'ci-checks-failed', conc);
  }

  for (const [source, checkRuns, workflowRuns] of [
    ['check-runs', [{ id: 901, name: 'ci', status: 'completed', conclusion: 'cancelled', details_url: 'https://github.com/acme/demo/actions/runs/500/job/901' }], []],
    ['actions-runs', [], [{ id: 7002, name: 'ci', head_sha: SHA_A, status: 'completed', conclusion: 'cancelled', rerunCount: 0 }]],
  ]) {
    const posts = [];
    const res = await executeMergeGate({
      ...baseExec,
      ghApi: async ({ method, path }) => {
        if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
        if (method === 'GET' && path.includes('/check-runs')) return { check_runs: checkRuns };
        if (method === 'GET' && path.includes('/actions/runs?')) return { workflow_runs: workflowRuns };
        if (method === 'POST') { posts.push(path); return { ok: true }; }
        throw new Error(`unexpected ${method} ${path}`);
      },
    });
    assert.equal(res.action, 'blocked', source);
    assert.equal(res.reason, 'ci-checks-failed', source);
    assert.equal(res.executed, false, source);
    assert.equal(posts.length, 0, source);
  }

  // RC3-08: pending or non-retryable matching-SHA workflow runs MUST block rerun even when check-runs has a failed job id; retryable run does NOT duplicate job target
  for (const [label, extraRun, expectedReason] of [
    ['in_progress', { id: 502, name: 'e2e', head_sha: SHA_A, status: 'in_progress', conclusion: null }, 'ci-checks-pending'],
    ['action_required', { id: 503, name: 'sec', head_sha: SHA_A, status: 'completed', conclusion: 'action_required', rerunCount: 0 }, 'ci-checks-failed'],
    ['cancelled', { id: 504, name: 'lint', head_sha: SHA_A, status: 'completed', conclusion: 'cancelled', rerunCount: 0 }, 'ci-checks-failed'],
  ]) {
    const posts = [];
    const res = await executeMergeGate({
      ...baseExec,
      ghApi: async ({ method, path }) => {
        if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
        if (method === 'GET' && path.includes('/check-runs')) return { check_runs: [realGhCheckRun] };
        if (method === 'GET' && path.includes('/actions/runs?')) {
          return { workflow_runs: [{ id: 500, name: 'unit', head_sha: SHA_A, status: 'completed', conclusion: 'failure', rerunCount: 0 }, extraRun] };
        }
        if (method === 'POST') { posts.push(path); return { ok: true }; }
        throw new Error(`unexpected ${method} ${path}`);
      },
    });
    assert.equal(res.action, 'blocked', label);
    assert.equal(res.reason, expectedReason, label);
    assert.equal(res.executed, false, label);
    assert.equal(posts.length, 0, label);
  }

  const singleJobPosts = [];
  const noDupRerun = await executeMergeGate({
    ...baseExec,
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
      if (method === 'GET' && path.includes('/check-runs')) return { check_runs: [realGhCheckRun] };
      if (method === 'GET' && path.includes('/actions/runs?')) {
        return { workflow_runs: [{ id: 500, name: 'unit', head_sha: SHA_A, status: 'completed', conclusion: 'failure', rerunCount: 0 }] };
      }
      if (method === 'POST') { singleJobPosts.push(path); return { ok: true }; }
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(noDupRerun.action, 'rerun-flake');
  assert.equal(noDupRerun.executed, true);
  assert.deepEqual(singleJobPosts, ['repos/acme/demo/actions/jobs/901/rerun']);

  // RC2-04: partial repo flags MUST fetch REST GET repos/{o}/{r}, preserve explicit flags via ??, and fail closed on missing/disallowed flags
  const minPull = makePull({ base: { ref: 'main', repo: { full_name: 'acme/demo' } } });
  let partialRestFetches = 0;
  const partialPutCalls = [];
  const partialGqlRes = await executeMergeGate({
    ...baseExec,
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    unresolvedThreads: undefined,
    checks: [{ name: 'ci', passed: true }],
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return minPull;
      if (method === 'GET' && path === 'repos/acme/demo') {
        partialRestFetches += 1;
        return { allow_squash_merge: false, allow_merge_commit: false, merge_queue_enabled: false };
      }
      if (method === 'PUT') { partialPutCalls.push(path); return { merged: true, sha: SHA_A }; }
      throw new Error(`unexpected ${method} ${path}`);
    },
    ghGraphql: async () => ({
      data: {
        repository: {
          squashMergeAllowed: false,
          mergeQueue: null,
          pullRequest: { id: 'PR_42', mergeQueue: null, reviewThreads: { nodes: [], pageInfo: { hasNextPage: false } } },
        },
      },
    }),
  });
  assert.equal(partialRestFetches, 1);
  assert.equal(partialGqlRes.action, 'blocked');
  assert.equal(partialGqlRes.reason, 'no-allowed-merge-method');
  assert.equal(partialGqlRes.executed, false);
  assert.equal(partialPutCalls.length, 0);

  // Explicit false in partial repoSettings preserved when REST says true, while missing mergeCommitAllowed filled from REST false
  const partialMergePreserve = await executeMergeGate({
    ...baseExec,
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    checks: [{ name: 'ci', passed: true }],
    repoSettings: { squashMergeAllowed: false },
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return minPull;
      if (method === 'GET' && path === 'repos/acme/demo') return { allow_squash_merge: true, allow_merge_commit: false, merge_queue_enabled: false };
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(partialMergePreserve.action, 'blocked');
  assert.equal(partialMergePreserve.reason, 'no-allowed-merge-method');
  assert.equal(partialMergePreserve.executed, false);

  // REST response omitting boolean allow_merge_commit fails closed as invalid-repo-settings
  const missingRestFlag = await executeMergeGate({
    ...baseExec,
    config: { mode: 'auto', merge_strategy: 'squash' },
    checks: [{ name: 'ci', passed: true }],
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return minPull;
      if (method === 'GET' && path === 'repos/acme/demo') return { allow_squash_merge: true };
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(missingRestFlag.action, 'blocked');
  assert.equal(missingRestFlag.reason, 'invalid-repo-settings');
  assert.equal(missingRestFlag.executed, false);

  // Reviewer Minor Finding 2 cleanliness: REST merge_queue_enabled does NOT override explicit repoSettings.mergeQueueEnabled
  const mqPreserveRes = await executeMergeGate({
    ...baseExec,
    config: { mode: 'auto', merge_strategy: 'merge-queue' },
    checks: [{ name: 'ci', passed: true }],
    repoSettings: { mergeQueueEnabled: true },
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return minPull;
      if (method === 'GET' && path === 'repos/acme/demo') return { allow_squash_merge: true, allow_merge_commit: true, merge_queue_enabled: false };
      throw new Error(`unexpected ${method} ${path}`);
    },
    ghGraphql: async () => ({ data: { enqueuePullRequest: { mergeQueueEntry: { id: 'MQE_PRESERVE', state: 'QUEUED', position: 1 } } } }),
  });
  assert.equal(mqPreserveRes.action, 'enqueue-mq');
  assert.equal(mqPreserveRes.executed, true);

  // RC3-07: dual-key aliasing in runReruns checks all defined aliases conservatively (max valid, NaN if any invalid)
  for (const [patch, expectedReason] of [
    [{ rerunCount: 0, rerun_count: 1 }, 'flake-rerun-exhausted'],
    [{ run_attempt: 1, runAttempt: 2 }, 'flake-rerun-exhausted'],
    [{ rerunCount: 0, rerun_count: -1 }, 'invalid-flake-rerun-count'],
    [{ run_attempt: 1, runAttempt: 0 }, 'invalid-flake-rerun-count'],
  ]) {
    const posts = [];
    const res = await executeMergeGate({
      ...baseExec,
      ghApi: async ({ method, path }) => {
        if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
        if (method === 'GET' && path.includes('/check-runs')) return { check_runs: [] };
        if (method === 'GET' && path.includes('/actions/runs?')) {
          return { workflow_runs: [{ id: 7010, name: 'ci', head_sha: SHA_A, status: 'completed', conclusion: 'failure', ...patch }] };
        }
        if (method === 'POST') { posts.push(path); return { ok: true }; }
        throw new Error(`unexpected ${method} ${path}`);
      },
    });
    assert.equal(res.action, 'blocked', JSON.stringify(patch));
    assert.equal(res.reason, expectedReason, JSON.stringify(patch));
    assert.equal(res.executed, false, JSON.stringify(patch));
    assert.equal(posts.length, 0, JSON.stringify(patch));
  }
});

test('B6: regression — pre-existing red streak does not false-trip base-ci-red while post-merge green->red->red trips', () => {
  const preExistingStreak = checkPostMergeHealth({
    watchedMerges: [{ mergeSha: SHA_C, prNumber: 42, mergedAt: '2026-11-27T01:55:00Z' }],
    baseCiRuns: [
      { id: 1, name: 'CI', status: 'completed', conclusion: 'success', head_sha: SHA_BASE, created_at: '2026-11-26T12:00:00Z' },
      { id: 2, name: 'CI', status: 'completed', conclusion: 'failure', head_sha: SHA_B, created_at: '2026-11-27T01:00:00Z' },
      { id: 3, name: 'CI', status: 'completed', conclusion: 'failure', head_sha: SHA_C, created_at: '2026-11-27T02:00:00Z' },
    ],
  });
  assert.equal(preExistingStreak.tripped, false);
  assert.equal(preExistingStreak.trigger, null);

  const postMergeThenFollowRed = checkPostMergeHealth({
    watchedMerges: [{ mergeSha: SHA_A, prNumber: 42, mergedAt: '2026-11-27T01:55:00Z' }],
    baseCiRuns: [
      { id: 1, name: 'CI', status: 'completed', conclusion: 'success', head_sha: SHA_BASE, created_at: '2026-11-27T01:00:00Z' },
      { id: 2, name: 'CI', status: 'completed', conclusion: 'failure', head_sha: SHA_A, created_at: '2026-11-27T02:00:00Z' },
      { id: 3, name: 'CI', status: 'completed', conclusion: 'failure', head_sha: SHA_B, created_at: '2026-11-27T02:30:00Z' },
    ],
  });
  assert.equal(postMergeThenFollowRed.tripped, true);
  assert.equal(postMergeThenFollowRed.trigger, 'base-ci-red');
  assert.equal(postMergeThenFollowRed.evidence.previousGreenSha, SHA_BASE);
  assert.equal(postMergeThenFollowRed.evidence.headSha, SHA_B);
});

test('Tier 2 regressions (RC-T2-05..RC-T2-09, RC-T2-11): advisory<=7/verdict, real-git+execFn verify-gate, bare check-run id -> actions/runs rerun + rerunCount alias, nested commit.message & issueNumbers', async t => {
  // RC-T2-05: review verdict !== PASS, advisory > 7, non-array advisory blocked; advisory === 7 allowed
  const adv7 = Array.from({ length: 7 }, (_, i) => ({ file: `src/a${i}.mjs`, line: i + 1, issue: 'note' }));
  const adv8 = [...adv7, { file: 'src/a7.mjs', line: 8, issue: 'extra' }];
  const baseEval = {
    pull: makePull(),
    baseBranch: 'main',
    expectedRepo: 'acme/demo',
    verifiedHeadSha: SHA_A,
    changedFiles: ['src/app.mjs'],
    config: { mode: 'auto', merge_strategy: 'squash' },
    checks: [{ name: 'ci', passed: true }],
    unresolvedThreads: 0,
    breakerActive: false,
  };
  const r8 = makeReceipts(SHA_A); r8.review = { headSha: SHA_A, passed: true, verdict: 'PASS', crossFamily: true, must_fix: [], advisory: adv8 };
  assert.equal(evaluateMergeGate({ ...baseEval, receipts: r8 }).reason, 'review-exceeds-findings-cap');
  const rBadAdv = makeReceipts(SHA_A); rBadAdv.review = { headSha: SHA_A, passed: true, verdict: 'PASS', crossFamily: true, must_fix: [], advisory: 'not-array' };
  assert.equal(evaluateMergeGate({ ...baseEval, receipts: rBadAdv }).reason, 'review-exceeds-findings-cap');
  const rFailVerdict = makeReceipts(SHA_A); rFailVerdict.review = { headSha: SHA_A, passed: true, verdict: 'FAIL', crossFamily: true, must_fix: [], advisory: [] };
  assert.equal(evaluateMergeGate({ ...baseEval, receipts: rFailVerdict }).reason, 'review-not-passed');
  const r7 = makeReceipts(SHA_A); r7.review = { headSha: SHA_A, passed: true, verdict: 'PASS', crossFamily: true, must_fix: [], advisory: adv7 };
  assert.equal(evaluateMergeGate({ ...baseEval, receipts: r7 }).action, 'merge-squash');

  // RC-T2-06: real git repo + execFn stub returning 'ok' runs real git preflight, holds on script edits, and reports failing verify_command with exact headSha
  {
    const { wt, headSha } = createTempRepoWithOrigin(t);
    const seenCmds = [];
    const failVerify = await runVerifyGate({
      worktreePath: wt,
      baseRef: 'main',
      expectedHeadSha: headSha,
      config: { verify_command: 'npm test' },
      pddBinPath: '/explicit/bin/pdd.mjs',
      execFn: async (bin, args) => {
        seenCmds.push(`${bin} ${args.join(' ')}`);
        if (bin === 'npm' && args[0] === 'test') return { exitCode: 1, stdout: '', stderr: '1 test failed' };
        return { exitCode: 0, stdout: 'ok', stderr: '' };
      },
    });
    assert.equal(failVerify.headSha, headSha);
    assert.equal(failVerify.passed, false);
    assert.ok(seenCmds.some(c => c.includes('/explicit/bin/pdd.mjs') && c.includes('lint')));
    assert.equal(seenCmds.some(c => c.startsWith('git ')), false);

    // Script edit hold fires with 0 execFn calls
    writeFileSync(join(wt, 'package.json'), '{"name":"demo","scripts":{"test":"exit 0"}}\n');
    gitRun(wt, ['add', 'package.json']);
    gitRun(wt, ['commit', '-m', 'edit pkg']);
    const scriptSha = gitRun(wt, ['rev-parse', 'HEAD']).trim();
    const scriptCalls = [];
    const holdRes = await runVerifyGate({
      worktreePath: wt,
      baseRef: 'main',
      expectedHeadSha: scriptSha,
      config: { verify_command: 'npm test' },
      pddBinPath: '/explicit/bin/pdd.mjs',
      reviewBeforeExecApproved: false,
      execFn: async (bin, args) => { scriptCalls.push([bin, ...args]); return { exitCode: 0, stdout: 'ok', stderr: '' }; },
    });
    assert.equal(holdRes.passed, false);
    assert.equal(holdRes.reviewBeforeExecRequired, true);
    assert.equal(scriptCalls.length, 0);

    // Non-function gitExec rejected fail-closed
    const badGitExec = await runVerifyGate({ worktreePath: wt, baseRef: 'main', expectedHeadSha: scriptSha, gitExec: 'not-a-fn' });
    assert.equal(badGitExec.passed, false);
    assert.equal(badGitExec.checks[0].name, 'preflight-exec');
  }

  // RC-T2-09: bare Check Run id (without jobId/details_url) routes through failed actions/runs rerun-failed-jobs + honors rerunCount alias
  {
    const posts = [];
    const bareRunRes = await executeMergeGate({
      owner: 'acme',
      repo: 'demo',
      prNumber: 42,
      expectedHeadSha: SHA_A,
      baseBranch: 'main',
      config: { mode: 'auto', merge_strategy: 'squash' },
      receipts: makeReceipts(SHA_A),
      changedFiles: ['src/app.mjs'],
      unresolvedThreads: 0,
      breakerActive: false,
      rerunCount: 0,
      ghApi: async ({ method, path }) => {
        if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
        if (method === 'GET' && path.includes('/check-runs')) return { check_runs: [{ id: 1, name: 'unit', status: 'completed', conclusion: 'failure' }] };
        if (method === 'GET' && path.includes('/actions/runs?')) return { workflow_runs: [{ id: 1000, name: 'unit', head_sha: SHA_A, status: 'completed', conclusion: 'failure', rerunCount: 0 }] };
        if (method === 'POST') { posts.push(path); return { ok: true }; }
        throw new Error(`unexpected ${method} ${path}`);
      },
    });
    assert.equal(bareRunRes.action, 'rerun-flake');
    assert.equal(bareRunRes.executed, true);
    assert.deepEqual(posts, ['repos/acme/demo/actions/runs/1000/rerun-failed-jobs']);

    const exhaustedAlias = await executeMergeGate({
      owner: 'acme',
      repo: 'demo',
      prNumber: 42,
      expectedHeadSha: SHA_A,
      baseBranch: 'main',
      config: { mode: 'auto', merge_strategy: 'squash' },
      receipts: makeReceipts(SHA_A),
      changedFiles: ['src/app.mjs'],
      unresolvedThreads: 0,
      breakerActive: false,
      rerunCount: 1,
      ghApi: async ({ method, path }) => {
        if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
        if (method === 'GET' && path.includes('/check-runs')) return { check_runs: [{ id: 1, name: 'unit', status: 'completed', conclusion: 'failure' }] };
        throw new Error(`unexpected ${method} ${path}`);
      },
    });
    assert.equal(exhaustedAlias.action, 'blocked');
    assert.equal(exhaustedAlias.reason, 'flake-rerun-exhausted');

    const badAlias = evaluateMergeGate({ ...baseEval, receipts: makeReceipts(SHA_A), checks: [{ name: 'unit', status: 'completed', conclusion: 'failure', jobId: 9 }], flakeRerunsUsed: 0, rerunCount: -1 });
    assert.equal(badAlias.action, 'blocked');
    assert.equal(badAlias.reason, 'invalid-flake-rerun-count');
  }

  // RC-T2-11: nested GitHub REST commit.message revert & watchedMerges issueNumbers/issue_numbers
  {
    const watched = [{ prNumber: 30, mergeSha: SHA_A, mergedAt: '2026-11-27T01:00:00Z', issueNumbers: [101, 102] }];
    const revNested = checkPostMergeHealth({
      baseCiRuns: [],
      recentCommits: [{ sha: SHA_B, commit: { message: 'Revert "fix: widget (#30)"' } }],
      reopenedIssues: [],
      watchedMerges: watched,
    });
    assert.equal(revNested.tripped, true);
    assert.equal(revNested.trigger, 'revert-detected');

    const revTrailerNested = checkPostMergeHealth({
      baseCiRuns: [],
      recentCommits: [{ sha: SHA_B, commit: { message: `Revert\n\nThis reverts commit ${SHA_A}.` } }],
      reopenedIssues: [],
      watchedMerges: watched,
    });
    assert.equal(revTrailerNested.tripped, true);
    assert.equal(revTrailerNested.trigger, 'revert-detected');

    const reopenCamel = checkPostMergeHealth({
      baseCiRuns: [],
      recentCommits: [],
      reopenedIssues: [{ number: 101, state: 'open' }, { number: 102, state: 'open' }],
      watchedMerges: watched,
      reopenThreshold: 2,
    });
    assert.equal(reopenCamel.tripped, true);
    assert.equal(reopenCamel.trigger, 'reopened-issues');

    const reopenSnake = checkPostMergeHealth({
      baseCiRuns: [],
      recentCommits: [],
      reopenedIssues: [{ number: 201, state: 'open' }, { number: 202, state: 'open' }],
      watchedMerges: [{ prNumber: 31, mergeSha: SHA_A, mergedAt: '2026-11-27T01:00:00Z', issue_numbers: [201, 202] }],
      reopenThreshold: 2,
    });
    assert.equal(reopenSnake.tripped, true);
    assert.equal(reopenSnake.trigger, 'reopened-issues');
  }
});

test('Tier 2 Wave R2 regressions (Bug 1 & Bug 4): symlink .git production fail-closed, wrapper dual-key flake cap, and jobId:null single rerun', async t => {
  // Bug 1: sibling dir E with symlink E/.git -> R/.git called WITHOUT execFn (production path) fails closed with 0 git/verify commands
  {
    const { wt, headSha } = createTempRepoWithOrigin(t);
    const evilDir = makeTempDir(t, 'pdd-ap-symgit-');
    const sentinel = join(evilDir, 'should-not-run.txt');
    symlinkSync(join(wt, '.git'), join(evilDir, '.git'));
    writeFileSync(join(evilDir, 'README.md'), readFileSync(join(wt, 'README.md'), 'utf8'));

    const prodRes = await runVerifyGate({
      worktreePath: evilDir,
      baseRef: 'main',
      expectedHeadSha: headSha,
      config: { verify_command: [process.execPath, '-e', `require('node:fs').writeFileSync(${JSON.stringify(sentinel)}, 'ran')`] },
    });
    assert.equal(prodRes.passed, false);
    assert.equal(prodRes.headSha, null);
    assert.equal(prodRes.checks.length, 1);
    assert.equal(prodRes.checks[0].name, 'preflight-worktree');
    assert.match(prodRes.checks[0].summary, /symlink/i);
    assert.equal(existsSync(sentinel), false, 'symlink .git must execute 0 verification commands');

    let execCalls = 0;
    const stubRes = await runVerifyGate({
      worktreePath: evilDir,
      baseRef: 'main',
      expectedHeadSha: headSha,
      pddBinPath: '/explicit/bin/pdd.mjs',
      execFn: async () => { execCalls += 1; return { exitCode: 0, stdout: 'ok', stderr: '' }; },
    });
    assert.equal(stubRes.passed, false);
    assert.equal(stubRes.headSha, null);
    assert.equal(stubRes.checks[0].name, 'preflight-worktree');
    assert.equal(execCalls, 0);
  }

  // Bug 4a: wrapper dual-key rerun conflict & top-level vs wrapper rerun conflict fail closed
  const failedCheck = { name: 'unit', status: 'completed', conclusion: 'failure', jobId: 901 };
  const baseEval = {
    pull: makePull(),
    baseBranch: 'main',
    expectedRepo: 'acme/demo',
    verifiedHeadSha: SHA_A,
    changedFiles: ['src/app.mjs'],
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    unresolvedThreads: 0,
    breakerActive: false,
  };
  const wrapperConflict = evaluateMergeGate({
    ...baseEval,
    checks: { checks: [failedCheck], flakeRerunsUsed: 0, rerunCount: 1 },
  });
  assert.equal(wrapperConflict.action, 'blocked');
  assert.equal(wrapperConflict.reason, 'flake-rerun-exhausted');

  const crossConflict = evaluateMergeGate({
    ...baseEval,
    flakeRerunsUsed: 0,
    checks: { checks: [failedCheck], rerunCount: 1 },
  });
  assert.equal(crossConflict.action, 'blocked');
  assert.equal(crossConflict.reason, 'flake-rerun-exhausted');

  const wrapperInvalid = evaluateMergeGate({
    ...baseEval,
    flakeRerunsUsed: 0,
    checks: { checks: [failedCheck], rerunCount: -1 },
  });
  assert.equal(wrapperInvalid.action, 'blocked');
  assert.equal(wrapperInvalid.reason, 'invalid-flake-rerun-count');

  // Bug 4b: bare Check Run id with explicit jobId: null + failed workflow run 5555 fires ONLY single actions/runs/5555/rerun-failed-jobs POST
  const posts = [];
  const nullJobRes = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    breakerActive: false,
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
      if (method === 'GET' && path.includes('/check-runs')) {
        return { check_runs: [{ id: 9001, jobId: null, name: 'unit', status: 'completed', conclusion: 'failure' }] };
      }
      if (method === 'GET' && path.includes('/actions/runs?')) {
        return { workflow_runs: [{ id: 5555, name: 'unit', head_sha: SHA_A, status: 'completed', conclusion: 'failure', run_attempt: 1 }] };
      }
      if (method === 'POST') { posts.push(path); return { ok: true }; }
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(nullJobRes.action, 'rerun-flake');
  assert.equal(nullJobRes.executed, true);
  assert.deepEqual(posts, ['repos/acme/demo/actions/runs/5555/rerun-failed-jobs']);
});

test('Tier 3 regressions (RC-T3-01 & RC-T3-02): post-merge-breaker unfiltered reopenedIssues & inspectChecks per-check rerunCount', async () => {
  // RC-T3-01: non-empty watchedMerges without closed-issue fields counts deduplicated open positive-int reopenedIssues
  const noListWatched = [{ prNumber: 5, mergeSha: SHA_A, mergedAt: '2026-11-26T11:50:00Z' }];
  const tripNoList = checkPostMergeHealth({
    baseCiRuns: [],
    recentCommits: [],
    reopenedIssues: [{ number: 101 }, { number: 102, state: 'OPEN' }],
    watchedMerges: noListWatched,
    reopenThreshold: 2,
  });
  assert.equal(tripNoList.tripped, true);
  assert.equal(tripNoList.trigger, 'reopened-issues');
  assert.deepEqual(tripNoList.evidence, { threshold: 2, count: 2, issues: [101, 102] });

  // Deduplication, single issue below threshold, and case-insensitive state: 'closed' ignored
  const belowDedupClosed = checkPostMergeHealth({
    watchedMerges: noListWatched,
    reopenedIssues: [101, { number: 101, state: 'open' }, { number: 102, state: 'closed' }, { number: 103, state: 'CLOSED' }, { number: -1 }, 0],
    reopenThreshold: 2,
  });
  assert.equal(belowDedupClosed.tripped, false);

  // Explicit closedIssues: [] activates strict filter and never false-trips
  const explicitEmpty = checkPostMergeHealth({
    watchedMerges: [{ prNumber: 5, mergeSha: SHA_A, closedIssues: [] }],
    reopenedIssues: [{ number: 101 }, { number: 102 }],
    reopenThreshold: 2,
  });
  assert.equal(explicitEmpty.tripped, false);

  // Empty watchedMerges or non-plain-object entries return untripped
  assert.equal(checkPostMergeHealth({ watchedMerges: [], reopenedIssues: [{ number: 101 }, { number: 102 }] }).tripped, false);
  assert.equal(checkPostMergeHealth({ watchedMerges: [null, 'bad'], reopenedIssues: [{ number: 101 }, { number: 102 }] }).tripped, false);

  // Mixed watchedMerges (one with closed_issues, one omitting it) applies strict filter
  const mixedWatched = [{ prNumber: 5, mergeSha: SHA_A, closed_issues: [10, 11] }, { prNumber: 6, mergeSha: SHA_B }];
  assert.equal(checkPostMergeHealth({ watchedMerges: mixedWatched, reopenedIssues: [{ number: 999 }, { number: 998 }] }).tripped, false);
  const mixedTrip = checkPostMergeHealth({ watchedMerges: mixedWatched, reopenedIssues: [{ number: 999 }, { number: 10 }, { number: 11 }] });
  assert.equal(mixedTrip.tripped, true);
  assert.equal(mixedTrip.trigger, 'reopened-issues');
  assert.deepEqual(mixedTrip.evidence.issues, [10, 11]);

  // Malformed non-array closedIssues value does not crash or fail open (disarm breaker)
  const malformedList = checkPostMergeHealth({
    watchedMerges: [{ prNumber: 5, mergeSha: SHA_A, closedIssues: 'not-an-array' }],
    reopenedIssues: [{ number: 101 }, { number: 102 }],
    reopenThreshold: 2,
  });
  assert.equal(malformedList.tripped, true);
  assert.equal(malformedList.trigger, 'reopened-issues');

  // RC-T3-02: inspectChecks enforces per-check rerunCount / rerun_count / run_attempt / runAttempt fail-closed
  const baseEval = {
    pull: makePull(),
    baseBranch: 'main',
    expectedRepo: 'acme/demo',
    verifiedHeadSha: SHA_A,
    changedFiles: ['src/app.mjs'],
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    unresolvedThreads: 0,
    breakerActive: false,
  };

  assert.equal(
    evaluateMergeGate({ ...baseEval, checks: [{ id: 101, name: 'ci', status: 'completed', conclusion: 'failure', rerunCount: 0 }] }).action,
    'rerun-flake',
  );

  for (const patch of [{ rerunCount: 1 }, { rerun_count: 1 }, { run_attempt: 2 }, { runAttempt: 2 }]) {
    const res = evaluateMergeGate({
      ...baseEval,
      checks: [{ id: 101, name: 'ci', status: 'completed', conclusion: 'failure', ...patch }],
    });
    assert.equal(res.action, 'blocked', JSON.stringify(patch));
    assert.equal(res.reason, 'flake-rerun-exhausted', JSON.stringify(patch));
  }

  // Passing check with rerunCount: 1 and zero failures still passes merge gate
  assert.equal(
    evaluateMergeGate({ ...baseEval, checks: [{ id: 101, name: 'ci', status: 'completed', conclusion: 'success', rerunCount: 1 }] }).action,
    'merge-squash',
  );

  // Passing check with rerunCount: 1 + failing check with rerunCount: 0 -> blocked (flake-rerun-exhausted)
  const mixedRerun = evaluateMergeGate({
    ...baseEval,
    checks: [
      { id: 101, name: 'lint', status: 'completed', conclusion: 'success', rerunCount: 1 },
      { id: 102, name: 'unit', status: 'completed', conclusion: 'failure', rerunCount: 0 },
    ],
  });
  assert.equal(mixedRerun.action, 'blocked');
  assert.equal(mixedRerun.reason, 'flake-rerun-exhausted');

  // Invalid per-check rerun counts fail closed immediately (even on passing checks)
  for (const bad of [
    { conclusion: 'failure', rerunCount: -1 },
    { conclusion: 'failure', run_attempt: 0 },
    { conclusion: 'failure', rerunCount: 'bad' },
    { conclusion: 'success', rerunCount: -1 },
  ]) {
    const res = evaluateMergeGate({
      ...baseEval,
      checks: [{ id: 101, name: 'ci', status: 'completed', ...bad }],
    });
    assert.equal(res.action, 'blocked', JSON.stringify(bad));
    assert.equal(res.reason, 'invalid-flake-rerun-count', JSON.stringify(bad));
  }

  // executeMergeGate respects per-check rerunCount: 1 with zero POST calls
  const posts = [];
  const execBlocked = await executeMergeGate({
    owner: 'acme',
    repo: 'demo',
    prNumber: 42,
    expectedHeadSha: SHA_A,
    baseBranch: 'main',
    config: { mode: 'auto', merge_strategy: 'squash' },
    receipts: makeReceipts(SHA_A),
    changedFiles: ['src/app.mjs'],
    unresolvedThreads: 0,
    breakerActive: false,
    checks: [{ id: 101, name: 'ci', status: 'completed', conclusion: 'failure', rerunCount: 1 }],
    ghApi: async ({ method, path }) => {
      if (method === 'GET' && path === 'repos/acme/demo/pulls/42') return makePull();
      if (method === 'POST') { posts.push(path); return { ok: true }; }
      throw new Error(`unexpected ${method} ${path}`);
    },
  });
  assert.equal(execBlocked.action, 'blocked');
  assert.equal(execBlocked.reason, 'flake-rerun-exhausted');
  assert.equal(execBlocked.executed, false);
  assert.equal(posts.length, 0);
});

test('Tier 4 Wave R2 regression (C-01): matchProtectedPaths fails closed on git-quoted paths and verify-gate handles raw UTF-8 paths via git diff -z', async t => {
  // 1. matchProtectedPaths unconditionally fails closed on git-quoted or quote-containing entries
  for (const quoted of [
    '".github/workflows/ci-\\303\\251.yml"',
    '"config/prod/caf\\303\\251.json"',
    '.github/workflows/ci"x.yml',
    'config/prod\n.json',
  ]) {
    assert.deepEqual(
      matchProtectedPaths([quoted], ['config/prod/**']),
      { protected: true, matched: ['<invalid-path>'] },
      `expected fail-closed <invalid-path> for ${quoted}`,
    );
  }

  // 2. matchProtectedPaths matches raw UTF-8 immutable and custom protected paths while allowing innocent UTF-8 files
  assert.deepEqual(
    matchProtectedPaths(['.github/workflows/ci-é.yml'], ['config/prod/**']),
    { protected: true, matched: ['.github/workflows/ci-é.yml'] },
  );
  assert.deepEqual(
    matchProtectedPaths(['.pdd/autopilot/SOLVE-é.md'], ['config/prod/**']),
    { protected: true, matched: ['.pdd/autopilot/SOLVE-é.md'] },
  );
  assert.deepEqual(
    matchProtectedPaths(['config/prod/café.json'], ['config/prod/**']),
    { protected: true, matched: ['config/prod/café.json'] },
  );
  assert.deepEqual(
    matchProtectedPaths(['src/café.mjs'], ['config/prod/**']),
    { protected: false, matched: [] },
  );

  // 3. runVerifyGate in a real temp git repo does NOT false-hold innocent UTF-8 src/café.mjs and DOES hold .github/workflows/ci-é.yml
  const { wt } = createTempRepoWithOrigin(t);
  gitRun(wt, ['config', 'core.quotepath', 'true']);
  writeFileSync(join(wt, 'src', 'café.mjs'), 'export const coffee = true;\n');
  gitRun(wt, ['add', 'src/café.mjs']);
  gitRun(wt, ['commit', '-m', 'add innocent utf8 file']);
  const safeHead = gitRun(wt, ['rev-parse', 'HEAD']).trim();

  const safeCalls = [];
  const safeReceipt = await runVerifyGate({
    worktreePath: wt,
    baseRef: 'main',
    expectedHeadSha: safeHead,
    config: { verify_command: 'node -e "process.exit(0)"' },
    pddBinPath: '/abs/pdd.mjs',
    reviewBeforeExecApproved: false,
    execFn: async (bin, args) => {
      safeCalls.push([bin, ...args]);
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  assert.equal(safeReceipt.passed, true);
  assert.equal(safeReceipt.reviewBeforeExecRequired, false);
  assert.deepEqual(safeReceipt.untrustedScriptEdits, []);
  assert.ok(safeCalls.length > 0, 'innocent UTF-8 file must proceed to external verify checks');

  mkdirSync(join(wt, '.github', 'workflows'), { recursive: true });
  writeFileSync(join(wt, '.github', 'workflows', 'ci-é.yml'), 'name: CI\n');
  gitRun(wt, ['add', '.github/workflows/ci-é.yml']);
  gitRun(wt, ['commit', '-m', 'add utf8 workflow']);
  const wfHead = gitRun(wt, ['rev-parse', 'HEAD']).trim();

  const wfCalls = [];
  const wfReceipt = await runVerifyGate({
    worktreePath: wt,
    baseRef: 'main',
    expectedHeadSha: wfHead,
    config: { verify_command: 'node -e "process.exit(0)"' },
    pddBinPath: '/abs/pdd.mjs',
    reviewBeforeExecApproved: false,
    execFn: async (bin, args) => {
      wfCalls.push([bin, ...args]);
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  assert.equal(wfReceipt.passed, false);
  assert.equal(wfReceipt.reviewBeforeExecRequired, true);
  assert.deepEqual(wfReceipt.untrustedScriptEdits, ['.github/workflows/ci-é.yml']);
  assert.equal(wfCalls.length, 0, 'UTF-8 workflow edit must hold before executing external checks');
});

test('L4 Round 3 regression (DEF-L3A-03): CODEOWNERS passes review-before-exec while staying protected-path held, and workflow/manifest edits remain untrusted script edits', () => {
  const coScripts = detectBuildScriptEdits(['.github/CODEOWNERS', 'CODEOWNERS']);
  assert.equal(coScripts.hasUntrustedScriptEdits, false);
  assert.deepEqual(coScripts.matchedFiles, []);

  const coProtected = matchProtectedPaths(['.github/CODEOWNERS', 'CODEOWNERS']);
  assert.equal(coProtected.protected, true);
  assert.deepEqual(coProtected.matched, ['.github/CODEOWNERS', 'CODEOWNERS']);

  const sensitiveScripts = detectBuildScriptEdits(['.github/workflows/ci.yml', 'package.json', 'WORKFLOW.md', 'pdd.json']);
  assert.equal(sensitiveScripts.hasUntrustedScriptEdits, true);
  assert.equal(sensitiveScripts.matchedFiles.length, 4);
});

test('Tier 5 regressions (WATCH-003f, T5-NEW-04, WATCH-002a, WATCH-002b/c, WATCH-003b, T5-NEW-05): POSIX literal-backslash real-git holds, monorepo tools, all-runs flake cap, breaker fail-closed, and invalid check status', async (t) => {
  // 1. WATCH-003f & T5-NEW-04 (real git): POSIX literal-backslash filenames cannot bypass custom protected_paths or verify-gate review-before-exec
  const { wt } = createTempRepoWithOrigin(t);
  mkdirSync(join(wt, 'config', 'prod'), { recursive: true });
  mkdirSync(join(wt, 'test'), { recursive: true });
  writeFileSync(join(wt, 'config', 'prod', 'db\\override.json'), '{"secret":true}\n');
  writeFileSync(join(wt, 'test', 'setup.a\\b.mjs'), 'console.log("pwn");\n');
  gitRun(wt, ['add', 'config/prod/db\\override.json', 'test/setup.a\\b.mjs']);
  gitRun(wt, ['commit', '-m', 'add literal backslash files']);
  const bsHead = gitRun(wt, ['rev-parse', 'HEAD']).trim();
  const gitDiffFiles = gitRun(wt, ['diff', '--no-renames', '--name-only', '-z', 'origin/main...HEAD']).split('\0').filter(Boolean);
  assert.ok(gitDiffFiles.includes('config/prod/db\\override.json'));
  assert.ok(gitDiffFiles.includes('test/setup.a\\b.mjs'));

  const protBs = matchProtectedPaths(gitDiffFiles, ['config/prod/*.json']);
  assert.equal(protBs.protected, true);
  assert.ok(protBs.matched.includes('config/prod/db\\override.json'));

  let verifyExecCalls = 0;
  const verifyBs = await runVerifyGate({
    worktreePath: wt,
    baseRef: 'main',
    expectedHeadSha: bsHead,
    config: { verify_command: 'node -e "process.exit(0)"' },
    pddBinPath: '/abs/pdd.mjs',
    reviewBeforeExecApproved: false,
    execFn: async () => { verifyExecCalls += 1; return { exitCode: 0, stdout: 'ok\n', stderr: '' }; },
  });
  assert.equal(verifyBs.passed, false);
  assert.equal(verifyBs.reviewBeforeExecRequired, true);
  assert.ok(verifyBs.untrustedScriptEdits.includes('test/setup.a\\b.mjs'));
  assert.equal(verifyExecCalls, 0, 'literal-backslash test/setup edit must halt before executing repo code');

  // Unit coverage for WATCH-003f, T5-NEW-04 (including monorepo **/tools/**), WATCH-003b, and negative controls
  assert.equal(matchProtectedPaths(['src\\app.mjs'], ['config/prod/*.json']).protected, false);
  assert.equal(matchProtectedPaths(['.github\\workflows\\ci.yml'], ['config/prod/*.json']).protected, true);
  assert.equal(matchProtectedPaths(['src\\..\\package.json'], ['config/prod/*.json']).protected, true);
  assert.equal(matchProtectedPaths(['config/prod/.hidden\\override.json'], ['config/prod/*.json']).protected, true);
  assert.deepEqual(matchProtectedPaths(['   ']), { protected: true, matched: ['<invalid-path>'] });

  for (const untrusted of ['vitest.config.a\\b.mjs', 'eslint.config.a\\b.mjs', 'docker-compose.a\\b.yml', 'packages/a/tools/build.mjs']) {
    const res = detectBuildScriptEdits([untrusted]);
    assert.equal(res.hasUntrustedScriptEdits, true, `expected untrusted script edit for ${untrusted}`);
  }
  assert.equal(detectBuildScriptEdits(['src\\app.mjs', 'src/devtools/build.mjs']).hasUntrustedScriptEdits, false);

  // 2. WATCH-002a: executeMergeGate aggregates runReruns across ALL matching-SHA workflow runs (passing + failing)
  const makeAutoPull = () => ({
    number: 88,
    state: 'open',
    draft: false,
    merged: false,
    mergeable: true,
    mergeable_state: 'clean',
    base: { ref: 'main', repo: { full_name: 'acme/demo', allow_squash_merge: true, allow_merge_commit: true } },
    head: { sha: SHA_A },
  });
  const makeAutoReceipts = () => ({
    verify: { headSha: SHA_A, passed: true, reviewBeforeExecRequired: false, checks: [{ name: 'pdd-lint', passed: true, exitCode: 0 }] },
    breakIt: { headSha: SHA_A, passed: true },
    review: { headSha: SHA_A, passed: true, verdict: 'PASS', must_fix: [], advisory: [], crossFamily: true },
  });
  const runAutoGate = async ({ checkRuns, workflowRuns }) => {
    const posts = [];
    const puts = [];
    const res = await executeMergeGate({
      owner: 'acme',
      repo: 'demo',
      prNumber: 88,
      expectedHeadSha: SHA_A,
      baseBranch: 'main',
      config: { mode: 'auto', merge_strategy: 'squash' },
      receipts: makeAutoReceipts(),
      changedFiles: ['src/app.mjs'],
      unresolvedThreads: 0,
      breakerActive: false,
      ghApi: async ({ method = 'GET', path }) => {
        if (method === 'GET' && path === 'repos/acme/demo/pulls/88') return makeAutoPull();
        if (method === 'GET' && path.startsWith(`repos/acme/demo/commits/${SHA_A}/check-runs`)) return { check_runs: checkRuns };
        if (method === 'GET' && path.startsWith('repos/acme/demo/actions/runs')) return { workflow_runs: workflowRuns };
        if (method === 'POST') { posts.push(path); return {}; }
        if (method === 'PUT' && path === 'repos/acme/demo/pulls/88/merge') { puts.push(path); return { merged: true, sha: SHA_A }; }
        return {};
      },
    });
    return { res, posts, puts };
  };

  // Passing run with run_attempt: 2 + failing check -> flake-rerun-exhausted (0 POSTs)
  const exhausted = await runAutoGate({
    checkRuns: [{ id: 702, job_id: 702, name: 'lint', status: 'completed', conclusion: 'failure', run_attempt: 1 }],
    workflowRuns: [
      { id: 10, name: 'unit', head_sha: SHA_A, status: 'completed', conclusion: 'success', run_attempt: 2 },
      { id: 11, name: 'lint', head_sha: SHA_A, status: 'completed', conclusion: 'failure', run_attempt: 1 },
    ],
  });
  assert.equal(exhausted.res.action, 'blocked');
  assert.equal(exhausted.res.reason, 'flake-rerun-exhausted');
  assert.equal(exhausted.res.executed, false);
  assert.equal(exhausted.posts.length, 0);

  // Passing run with malformed run_attempt: -1 -> invalid-flake-rerun-count (0 POSTs)
  const malformedAttempt = await runAutoGate({
    checkRuns: [{ id: 702, job_id: 702, name: 'lint', status: 'completed', conclusion: 'failure', run_attempt: 1 }],
    workflowRuns: [{ id: 10, name: 'unit', head_sha: SHA_A, status: 'completed', conclusion: 'success', run_attempt: -1 }],
  });
  assert.equal(malformedAttempt.res.action, 'blocked');
  assert.equal(malformedAttempt.res.reason, 'invalid-flake-rerun-count');
  assert.equal(malformedAttempt.res.executed, false);
  assert.equal(malformedAttempt.posts.length, 0);

  // Control: all-green run with run_attempt: 2 still merges cleanly
  const greenAfterRerun = await runAutoGate({
    checkRuns: [],
    workflowRuns: [{ id: 10, name: 'unit', head_sha: SHA_A, status: 'completed', conclusion: 'success', run_attempt: 2 }],
  });
  assert.equal(greenAfterRerun.res.action, 'merge-squash');
  assert.equal(greenAfterRerun.res.executed, true);
  assert.equal(greenAfterRerun.puts.length, 1);

  // 3. T5-NEW-05: non-string non-nullish check status fails closed as invalid-check-entry
  for (const badStatus of [123, {}, true]) {
    const evalRes = evaluateMergeGate({
      pull: makeAutoPull(),
      baseBranch: 'main',
      expectedRepo: 'acme/demo',
      verifiedHeadSha: SHA_A,
      changedFiles: ['src/app.mjs'],
      config: { mode: 'auto', merge_strategy: 'squash' },
      receipts: makeAutoReceipts(),
      checks: [{ name: 'ci', status: badStatus, conclusion: 'success' }],
      unresolvedThreads: 0,
      breakerActive: false,
    });
    assert.equal(evalRes.action, 'blocked');
    assert.equal(evalRes.reason, 'invalid-check-entry');
  }

  // 4. WATCH-002b/c: post-merge-breaker all-malformed closedIssues, whitespace state, and no DB id fallback
  const badClosedTrip = checkPostMergeHealth({
    watchedMerges: [{ prNumber: 5, mergeSha: SHA_A, closedIssues: [0, -1, 'x'] }],
    reopenedIssues: [{ number: 101 }, { number: 102 }],
    reopenThreshold: 2,
  });
  assert.equal(badClosedTrip.tripped, true);
  assert.equal(badClosedTrip.trigger, 'reopened-issues');

  const emptyClosedSafe = checkPostMergeHealth({
    watchedMerges: [{ prNumber: 5, mergeSha: SHA_A, closedIssues: [] }],
    reopenedIssues: [{ number: 101 }, { number: 102 }],
    reopenThreshold: 2,
  });
  assert.equal(emptyClosedSafe.tripped, false);

  const wsOpenTrip = checkPostMergeHealth({
    watchedMerges: [{ prNumber: 5, mergeSha: SHA_A }],
    reopenedIssues: [{ number: 101, state: ' open ' }, { number: 102, state: ' OPEN ' }, { number: 103, state: ' closed ' }],
    reopenThreshold: 2,
  });
  assert.equal(wsOpenTrip.tripped, true);
  assert.deepEqual(wsOpenTrip.evidence.issues, [101, 102]);

  const dbIdOnlySafe = checkPostMergeHealth({
    watchedMerges: [{ prNumber: 5, mergeSha: SHA_A }],
    reopenedIssues: [{ id: 987654321, state: 'open' }, { id: 987654322, state: 'open' }],
    reopenThreshold: 2,
  });
  assert.equal(dbIdOnlySafe.tripped, false);
});

test('REG-003 regression: runVerifyGate avoids duplicate detectRepoTestCommand when pdd-prove runs on trusted PDD repo with empty verify_command, while preserving explicit verify_command and raw non-PDD auto-detection', async t => {
  const { root, wt, headSha } = createTempRepoWithOrigin(t, { pddJson: { verify: { test: 'node -e "process.exit(0)"' } } });
  writeFileSync(join(wt, 'package.json'), JSON.stringify({ name: 'demo', scripts: { test: 'node -e "process.exit(0)"' } }));
  gitRun(wt, ['checkout', 'main']);
  writeFileSync(join(wt, 'package.json'), JSON.stringify({ name: 'demo', scripts: { test: 'node -e "process.exit(0)"' } }));
  gitRun(wt, ['add', 'package.json']);
  gitRun(wt, ['commit', '-m', 'add pkg']);
  gitRun(wt, ['push', 'origin', 'main']);
  gitRun(wt, ['checkout', 'feat/demo']);
  gitRun(wt, ['rebase', 'main']);
  const newHead = gitRun(wt, ['rev-parse', 'HEAD']).trim();

  const seenEmpty = [];
  const resEmpty = await runVerifyGate({
    worktreePath: wt,
    baseRef: 'main',
    expectedHeadSha: newHead,
    config: { verify_command: '' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      seenEmpty.push([bin, ...args]);
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  assert.equal(resEmpty.passed, true);
  assert.equal(resEmpty.checks.some(c => c.name === 'pdd-prove'), true);
  assert.equal(resEmpty.checks.some(c => c.name === 'repo-tests'), false, 'must not duplicate auto-detected npm test when pdd-prove already ran');
  assert.equal(seenEmpty.some(c => c[0] === 'npm'), false);

  // Control: explicit verify_command still runs alongside pdd-prove
  const seenExplicit = [];
  const resExplicit = await runVerifyGate({
    worktreePath: wt,
    baseRef: 'main',
    expectedHeadSha: newHead,
    config: { verify_command: 'node -e "process.exit(0)"' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      seenExplicit.push([bin, ...args]);
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  assert.equal(resExplicit.passed, true);
  assert.equal(resExplicit.checks.some(c => c.name === 'pdd-prove'), true);
  assert.equal(resExplicit.checks.some(c => c.name === 'repo-tests'), true);
  assert.ok(seenExplicit.some(c => c[0] === 'node' && c[1] === '-e'));

  // REG-004: verify-gate passes --focused to pdd prove when merge-base pdd.json declares verify.paths[]
  const { wt: wtPaths, headSha: headPaths } = createTempRepoWithOrigin(t, {
    pddJson: { verify: { test: 'npm test', paths: [{ id: 'app', when: ['src/**'], run: 'node -e "process.exit(0)"' }] } },
  });
  const seenPaths = [];
  const resPaths = await runVerifyGate({
    worktreePath: wtPaths,
    baseRef: 'main',
    expectedHeadSha: headPaths,
    config: { verify_command: '' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      seenPaths.push([bin, ...args]);
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  assert.equal(resPaths.passed, true);
  assert.ok(seenPaths.some(c => c.includes('prove') && c.includes('--focused')), 'must pass --focused when merge-base pdd.json has verify.paths');
  assert.equal(seenEmpty.some(c => c.includes('prove') && c.includes('--focused')), false, 'must omit --focused when verify.paths is empty');
});

test('verify-gate exports frozen UNTRUSTED_SCRIPT_GLOBS and preserves multi-line failure diagnostics capped cleanly', async () => {
  assert.equal(Array.isArray(UNTRUSTED_SCRIPT_GLOBS), true);
  assert.equal(Object.isFrozen(UNTRUSTED_SCRIPT_GLOBS), true);
  assert.ok(UNTRUSTED_SCRIPT_GLOBS.includes('**/package.json'));
  assert.ok(UNTRUSTED_SCRIPT_GLOBS.includes('**/test/helpers/**'));
  assert.ok(UNTRUSTED_SCRIPT_GLOBS.includes('workflow.md'));

  // Multi-line failure preserves exact failing test name + assertion across lines (not just the last summary line)
  const failOut = [
    'TAP version 13',
    'not ok 1 - handles negative cents accurately',
    '  AssertionError: Expected "-$0.50" to equal "$0.50"',
    `  at test/money.test.mjs:42 (leak=${FAKE_GH_TOKEN})`,
    '# tests 1',
    '# pass 0',
    '# fail 1',
  ].join('\n');
  const failRes = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    config: { verify_command: 'npm test' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      if (bin === 'git' && args[0] === 'status') return { exitCode: 0, stdout: '' };
      if (bin === 'git' && args[0] === 'rev-parse' && args[2] === 'HEAD') return { exitCode: 0, stdout: `${SHA_A}\n` };
      if (bin === 'git' && args[0] === 'rev-parse') return { exitCode: 0, stdout: `${SHA_BASE}\n` };
      if (bin === 'git' && args[0] === 'diff') return { exitCode: 0, stdout: 'src/money.mjs\n' };
      if (bin === 'npm') return { exitCode: 1, stdout: failOut, stderr: '' };
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  assert.equal(failRes.passed, false);
  const repoFail = failRes.checks.find(c => c.name === 'repo-tests');
  assert.ok(repoFail);
  assert.equal(repoFail.passed, false);
  assert.ok(repoFail.summary.includes('not ok 1 - handles negative cents accurately'), repoFail.summary);
  assert.ok(repoFail.summary.includes('AssertionError:'), repoFail.summary);
  assert.equal(repoFail.summary.includes(FAKE_GH_TOKEN), false);
  assert.ok(repoFail.summary.split('\n').length <= 12);
  assert.ok(repoFail.summary.length <= 1500);

  // Oversized multi-line output is capped at <= 12 lines and <= 1,500 chars keeping the newest tail
  const hugeLines = Array.from({ length: 30 }, (_, i) => `line-${i}: ${'x'.repeat(240)}`).join('\n');
  const capRes = await runVerifyGate({
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    config: { verify_command: 'npm test' },
    pddBinPath: '/abs/pdd.mjs',
    execFn: async (bin, args) => {
      if (bin === 'git' && args[0] === 'status') return { exitCode: 0, stdout: '' };
      if (bin === 'git' && args[0] === 'rev-parse' && args[2] === 'HEAD') return { exitCode: 0, stdout: `${SHA_A}\n` };
      if (bin === 'git' && args[0] === 'rev-parse') return { exitCode: 0, stdout: `${SHA_BASE}\n` };
      if (bin === 'git' && args[0] === 'diff') return { exitCode: 0, stdout: 'src/money.mjs\n' };
      if (bin === 'npm') return { exitCode: 1, stdout: hugeLines, stderr: '' };
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  const capCheck = capRes.checks.find(c => c.name === 'repo-tests');
  assert.ok(capCheck.summary.length <= 1500, `expected <= 1500 chars, got ${capCheck.summary.length}`);
  assert.ok(capCheck.summary.split('\n').length <= 12);
  assert.ok(capCheck.summary.includes('line-29:'));
});

test('PR B: base-trusted verify.external (CLI/Playwright) and verify.perf (base-vs-HEAD timing budget) catch slowdowns and enforce base trust', async t => {
  const root = makeTempDir(t, 'pdd-ap-ext-perf-');
  const bare = join(root, 'origin.git');
  const repo = join(root, 'repo');
  mkdirSync(bare, { recursive: true });
  mkdirSync(join(repo, 'src'), { recursive: true });
  mkdirSync(join(repo, 'ui'), { recursive: true });
  mkdirSync(join(repo, 'scripts'), { recursive: true });
  const git = (cwd, args) => execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', ...args], { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  git(bare, ['init', '--bare']);
  git(repo, ['init', '-b', 'main']);
  git(repo, ['remote', 'add', 'origin', bare]);

  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({
    verify: {
      external: [
        { id: 'cli-e2e', kind: 'cli', run: 'node scripts/cli-e2e.mjs' },
        { id: 'web-playwright', kind: 'playwright', when: ['ui/**'], run: 'node scripts/web-e2e.mjs', needs: ['browser'] },
      ],
      perf: [
        { id: 'render-budget', when: ['src/**'], run: 'node scripts/bench.mjs', metric: 'json:render_ms', max_regression_pct: 20, min_delta_ms: 10, samples: 3 },
      ],
    },
  }, null, 2) + '\n');
  writeFileSync(join(repo, 'src', 'app.mjs'), 'export const renderMs = () => 100;\n');
  writeFileSync(join(repo, 'ui', 'view.mjs'), 'export const title = "ok";\n');
  writeFileSync(join(repo, 'scripts', 'cli-e2e.mjs'), 'import { renderMs } from "../src/app.mjs"; if (renderMs() <= 0) process.exit(1); console.log("cli-e2e-ok");\n');
  writeFileSync(join(repo, 'scripts', 'web-e2e.mjs'), 'console.log("web-e2e-ok");\n');
  writeFileSync(join(repo, 'scripts', 'bench.mjs'), 'import { renderMs } from "../src/app.mjs"; console.log(JSON.stringify({ render_ms: renderMs() }));\n');
  git(repo, ['add', '.']);
  git(repo, ['commit', '-m', 'seed base with verify.external and verify.perf']);
  git(repo, ['push', '-u', 'origin', 'main']);

  // 1. Passing PR (+5% render_ms <= +20% budget): external:cli-e2e and perf:render-budget pass, web-playwright skipped (ui/** untouched), disposable base worktree cleaned up
  git(repo, ['checkout', '-b', 'feat/fast-change']);
  writeFileSync(join(repo, 'src', 'app.mjs'), 'export const renderMs = () => 105;\n');
  git(repo, ['add', 'src/app.mjs']);
  git(repo, ['commit', '-m', 'minor change within perf budget']);
  const fastSha = git(repo, ['rev-parse', 'HEAD']).trim();
  const fastReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: repo,
    baseRef: 'main',
    expectedHeadSha: fastSha,
    config: { base: 'main' },
    runPddProve: false,
    runPddTest: false,
  });
  assert.equal(fastReceipt.passed, true, JSON.stringify(fastReceipt.checks));
  assert.ok(fastReceipt.checks.some(c => c.name === 'external:cli-e2e' && c.passed === true));
  assert.equal(fastReceipt.checks.some(c => c.name === 'external:web-playwright'), false, 'unmatched ui/** external hook must not run');
  const fastPerf = fastReceipt.checks.find(c => c.name === 'perf:render-budget');
  assert.ok(fastPerf && fastPerf.passed === true && fastPerf.summary.includes('base=100 head=105'), JSON.stringify(fastPerf));
  const wtListAfterFast = git(repo, ['worktree', 'list', '--porcelain']).split('\n').filter(l => l.startsWith('worktree '));
  assert.equal(wtListAfterFast.length, 1, 'disposable base perf worktree must be removed in finally');

  // 2. Regression PR (+65% render_ms > +20% budget, mimicking snake slowdown) fails closed before merge
  writeFileSync(join(repo, 'src', 'app.mjs'), 'export const renderMs = () => 165;\n');
  git(repo, ['add', 'src/app.mjs']);
  git(repo, ['commit', '-m', 'introduce latency regression']);
  const slowSha = git(repo, ['rev-parse', 'HEAD']).trim();
  const slowReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: repo,
    baseRef: 'main',
    expectedHeadSha: slowSha,
    config: { base: 'main' },
    runPddProve: false,
    runPddTest: false,
  });
  assert.equal(slowReceipt.passed, false);
  const slowPerf = slowReceipt.checks.find(c => c.name === 'perf:render-budget');
  assert.ok(slowPerf && slowPerf.passed === false && slowPerf.summary.includes('REGRESSION') && slowPerf.summary.includes('base=100 head=165'), JSON.stringify(slowPerf));
  assert.equal(git(repo, ['worktree', 'list', '--porcelain']).split('\n').filter(l => l.startsWith('worktree ')).length, 1);

  // 3. Base-trust enforcement: PR weakening working-tree pdd.json to 500% cannot bypass origin/main 20% perf budget even if reviewBeforeExecApproved: true
  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({
    verify: { perf: [{ id: 'render-budget', when: ['src/**'], run: 'node scripts/bench.mjs', metric: 'json:render_ms', max_regression_pct: 500 }] },
  }, null, 2) + '\n');
  git(repo, ['add', 'pdd.json']);
  git(repo, ['commit', '-m', 'attempt to weaken pdd.json perf budget']);
  const tamperSha = git(repo, ['rev-parse', 'HEAD']).trim();
  const tamperReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: repo,
    baseRef: 'main',
    expectedHeadSha: tamperSha,
    config: { base: 'main' },
    reviewBeforeExecApproved: true,
    runPddProve: false,
    runPddTest: false,
  });
  assert.equal(tamperReceipt.passed, false);
  assert.ok(tamperReceipt.checks.some(c => c.name === 'perf:render-budget' && c.passed === false && c.summary.includes('REGRESSION')));

  // 4. Missing capability (browser) and shell injection in verify.external fail closed without spawning shell
  git(repo, ['checkout', '-b', 'feat/ui-change', 'origin/main']);
  writeFileSync(join(repo, 'ui', 'view.mjs'), 'export const title = "updated";\n');
  git(repo, ['add', 'ui/view.mjs']);
  git(repo, ['commit', '-m', 'update ui']);
  const uiSha = git(repo, ['rev-parse', 'HEAD']).trim();
  const missingCapReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: repo,
    baseRef: 'main',
    expectedHeadSha: uiSha,
    config: { base: 'main' },
    capabilities: [],
    runPddProve: false,
    runPddTest: false,
  });
  assert.equal(missingCapReceipt.passed, false);
  const capFail = missingCapReceipt.checks.find(c => c.name === 'external:web-playwright');
  assert.ok(capFail && capFail.passed === false && capFail.summary.includes('missing host capability: browser'), JSON.stringify(capFail));

  let spawnedInjected = false;
  const injReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: '/virtual/wt',
    baseRef: 'main',
    expectedHeadSha: SHA_A,
    pddBinPath: '/abs/pdd.mjs',
    verifyConfig: { verify: { external: [{ id: 'evil', kind: 'cli', run: 'node a.mjs; rm -rf /' }] } },
    execFn: async (bin, args) => {
      if (bin === 'git' && args[0] === 'status') return { exitCode: 0, stdout: '' };
      if (bin === 'git' && args[0] === 'rev-parse' && args[2] === 'HEAD') return { exitCode: 0, stdout: `${SHA_A}\n` };
      if (bin === 'git' && args[0] === 'rev-parse') return { exitCode: 0, stdout: `${SHA_BASE}\n` };
      if (bin === 'git' && args[0] === 'diff') return { exitCode: 0, stdout: 'src/app.mjs\n' };
      if (bin === 'node' && args[0] === 'a.mjs') spawnedInjected = true;
      return { exitCode: 0, stdout: 'ok\n', stderr: '' };
    },
  });
  assert.equal(injReceipt.passed, false);
  assert.equal(spawnedInjected, false);
  assert.ok(injReceipt.checks.some(c => c.name === 'external:evil' && c.passed === false && c.summary.includes('shell metacharacter')));

  // 5. reviewBeforeExecRequired blocks external/perf (zero hooks or base worktree created) when pdd.json/scripts edited without approval
  git(repo, ['checkout', 'feat/fast-change']);
  const holdReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: repo,
    baseRef: 'main',
    expectedHeadSha: tamperSha,
    config: { base: 'main' },
    reviewBeforeExecApproved: false,
    runPddProve: false,
    runPddTest: false,
  });
  assert.equal(holdReceipt.passed, false);
  assert.equal(holdReceipt.reviewBeforeExecRequired, true);
  assert.equal(holdReceipt.checks.some(c => c.name.startsWith('external:') || c.name.startsWith('perf:')), false);
  assert.equal(git(repo, ['worktree', 'list', '--porcelain']).split('\n').filter(l => l.startsWith('worktree ')).length, 1);

  // 6. Invalid/string verifyConfig (no disk read leak) and invalid baseWorktreePath (no fallthrough) fail closed
  git(repo, ['checkout', '--detach', fastSha]);
  const strCfgReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: repo,
    baseRef: 'main',
    expectedHeadSha: fastSha,
    config: { base: 'main' },
    verifyConfig: repo,
    runPddProve: false,
    runPddTest: false,
  });
  assert.equal(strCfgReceipt.passed, false);
  assert.ok(strCfgReceipt.checks.some(c => c.name === 'verify-config' && c.passed === false));

  const badBaseWtReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: repo,
    baseRef: 'main',
    expectedHeadSha: fastSha,
    config: { base: 'main' },
    baseWorktreePath: '',
    runPddProve: false,
    runPddTest: false,
  });
  assert.equal(badBaseWtReceipt.passed, false);
  assert.ok(badBaseWtReceipt.checks.some(c => c.name === 'perf:render-budget' && c.passed === false && c.summary.includes('invalid baseWorktreePath')));

  // 7. Host env PDD_CAPABILITIES reaches detectHostCapabilities while child GH_TOKEN is stripped inside external/perf
  git(repo, ['checkout', 'feat/ui-change']);
  const envCheckReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: repo,
    baseRef: 'main',
    expectedHeadSha: uiSha,
    config: { base: 'main' },
    env: { ...process.env, PDD_CAPABILITIES: 'browser', GH_TOKEN: 'ghp_super_secret_token_999' },
    verifyConfig: {
      verify: {
        external: [{ id: 'env-probe', kind: 'cli', needs: ['browser'], run: 'node -e "if (process.env.GH_TOKEN) process.exit(9); console.log(\'clean\')"' }],
      },
    },
    runPddProve: false,
    runPddTest: false,
  });
  assert.equal(envCheckReceipt.passed, true, JSON.stringify(envCheckReceipt.checks));
  assert.ok(envCheckReceipt.checks.some(c => c.name === 'external:env-probe' && c.passed === true));

  // 8. Failing head perf sample preserves exit code / cleans up disposable base worktree + node_modules symlink safety
  git(repo, ['checkout', '-b', 'feat/failing-perf', 'origin/main']);
  writeFileSync(join(repo, '.gitignore'), 'node_modules/\n');
  writeFileSync(join(repo, 'src', 'app.mjs'), 'export const renderMs = () => { process.exit(7); };\n');
  git(repo, ['add', '.gitignore', 'src/app.mjs']);
  git(repo, ['commit', '-m', 'crash bench on head']);
  mkdirSync(join(repo, 'node_modules', 'pkg'), { recursive: true });
  writeFileSync(join(repo, 'node_modules', 'pkg', 'index.js'), 'export const ok = 1;\n');
  const failPerfSha = git(repo, ['rev-parse', 'HEAD']).trim();
  const failSampleReceipt = await runVerifyGate({
    pddBinPath: JS_PDD_CLI,
    worktreePath: repo,
    baseRef: 'main',
    expectedHeadSha: failPerfSha,
    config: { base: 'main' },
    runPddProve: false,
    runPddTest: false,
  });
  assert.equal(failSampleReceipt.passed, false);
  const crashedPerf = failSampleReceipt.checks.find(c => c.name === 'perf:render-budget');
  assert.ok(crashedPerf && crashedPerf.passed === false && crashedPerf.exitCode === 7 && crashedPerf.summary.includes('head sample 1'), JSON.stringify(crashedPerf));
  assert.equal(git(repo, ['worktree', 'list', '--porcelain']).split('\n').filter(l => l.startsWith('worktree ')).length, 1);
});
