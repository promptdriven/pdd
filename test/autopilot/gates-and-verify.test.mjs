import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { evaluateMergeGate, matchProtectedPaths } from '../../src/autopilot/merge-and-protected-gate.mjs';
import { detectBuildScriptEdits, formatClosingLines, isPddRepo, runVerifyGate, verifyReceiptMatchesHead } from '../../src/autopilot/verify-gate.mjs';

const SHA_A = 'a'.repeat(40);
const SHA_B = 'b'.repeat(40);

test('verify-gate: zero hardcoded src/ Prompt-Space blocker, lean protected-path check, and non-PDD repo auto-detection', async t => {
  // Normal src/ and test/ edits never trigger reviewBeforeExecRequired
  assert.equal(detectBuildScriptEdits(['src/app.mjs', 'test/app.test.mjs', 'prompts/app.prompt.md']).hasUntrustedScriptEdits, false);
  // Immutable protected paths DO trigger
  assert.equal(detectBuildScriptEdits(['.github/workflows/ci.yml']).hasUntrustedScriptEdits, true);
  assert.equal(detectBuildScriptEdits(['package.json']).hasUntrustedScriptEdits, true);

  // Non-PDD repo skips pdd lint/test/prove cleanly and runs native verify_command
  const dir = mkdtempSync(join(tmpdir(), 'pdd-nonpdd-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: dir });
  execFileSync('git', ['config', 'user.email', 't@example.com'], { cwd: dir });
  execFileSync('git', ['config', 'user.name', 't'], { cwd: dir });
  writeFileSync(join(dir, 'app.py'), 'def add(a, b): return a + b\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-qm', 'init'], { cwd: dir });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: dir });
  writeFileSync(join(dir, 'app.py'), 'def add(a, b): return a + b + 0\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-qm', 'fix'], { cwd: dir });
  const headSha = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: dir, encoding: 'utf8' }).trim();
  assert.equal(isPddRepo(dir), false);

  const ranBins = [];
  const receipt = await runVerifyGate({
    worktreePath: dir, baseRef: 'main', expectedHeadSha: headSha,
    config: { verify_command: 'python3 -c "print(1)"' },
    execFn: async (bin, args) => { ranBins.push([bin, ...args]); return { exitCode: 0, stdout: '1\n' }; },
  });
  assert.equal(receipt.passed, true);
  assert.equal(receipt.checks.some(c => c.name === 'pdd-lint'), false, 'non-PDD repo skips pdd lint');
  assert.equal(receipt.checks.some(c => c.name === 'repo-tests'), true);
  assert.equal(verifyReceiptMatchesHead(receipt, headSha).valid, true);
  assert.equal(verifyReceiptMatchesHead(receipt, SHA_B).valid, false);
});

test('Step 6 5-line AI completeness closing lock: Closes #N ONLY when all_phases_complete === true', () => {
  const full = formatClosingLines([42, 43], { all_phases_complete: true, remaining_items: [] });
  assert.equal(full.allComplete, true);
  assert.deepEqual(full.lines, ['Closes #42', 'Closes #43']);

  const partial = formatClosingLines([42], { all_phases_complete: false, remaining_items: ['Phase 2: dark mode', 'Phase 3: export CSV'] });
  assert.equal(partial.allComplete, false);
  assert.equal(partial.lines[0], 'Part of #42');
  assert.ok(partial.lines.includes('- [ ] Phase 2: dark mode'));
  assert.ok(partial.lines.includes('- [ ] Phase 3: export CSV'));

  // Missing review or missing flag fails closed to Part of #N
  const missing = formatClosingLines([42], null);
  assert.equal(missing.allComplete, false);
  assert.deepEqual(missing.lines, ['Part of #42']);
});

test('Step 7 lean merge gate: observe default, protected-path hold, and risk-tiered auto mode (no circuit breaker)', () => {
  const pull = { state: 'open', draft: false, merged: false, base: { ref: 'main', repo: { full_name: 'acme/demo', allow_squash_merge: true } }, head: { sha: SHA_A } };
  const baseReceipts = (extraRev = {}) => ({
    verify: { headSha: SHA_A, passed: true, reviewBeforeExecRequired: false, checks: [{ name: 'repo-tests', passed: true, exitCode: 0 }] },
    breakIt: { headSha: SHA_A, passed: true },
    review: { headSha: SHA_A, passed: true, verdict: 'PASS', must_fix: [], advisory: [], crossFamily: true, all_phases_complete: true, risk_tier: 'low', ...extraRev },
  });

  // 1. Default observe mode holds for human merge
  const obs = evaluateMergeGate({ pull, baseBranch: 'main', expectedRepo: 'acme/demo', verifiedHeadSha: SHA_A, changedFiles: ['src/a.mjs'], config: { mode: 'observe' }, receipts: baseReceipts(), checks: [{ status: 'completed', conclusion: 'success' }], unresolvedThreads: 0 });
  assert.equal(obs.action, 'held-observe');

  // 2. Protected path always holds even in auto mode
  assert.equal(matchProtectedPaths(['WORKFLOW.md']).protected, true);
  const prot = evaluateMergeGate({ pull, baseBranch: 'main', expectedRepo: 'acme/demo', verifiedHeadSha: SHA_A, changedFiles: ['WORKFLOW.md'], config: { mode: 'auto' }, receipts: baseReceipts(), checks: [{ status: 'completed', conclusion: 'success' }], unresolvedThreads: 0 });
  assert.equal(prot.action, 'held-protected');

  // 3. Risk-tiered auto mode: Tier 1 small reversible fix auto-merges
  const tier1 = evaluateMergeGate({ pull, baseBranch: 'main', expectedRepo: 'acme/demo', verifiedHeadSha: SHA_A, changedFiles: ['src/fix.mjs', 'test/fix.test.mjs'], config: { mode: 'auto', merge_strategy: 'squash' }, receipts: baseReceipts({ risk_tier: 'low' }), checks: [{ status: 'completed', conclusion: 'success' }], unresolvedThreads: 0 });
  assert.equal(tier1.action, 'merge-squash');

  // 4. Risk-tiered auto mode: UI change, >5 files, Prompt-Space batch, or medium/high risk holds for human merge!
  const uiHold = evaluateMergeGate({ pull, baseBranch: 'main', expectedRepo: 'acme/demo', verifiedHeadSha: SHA_A, changedFiles: ['src/App.tsx'], config: { mode: 'auto', merge_strategy: 'squash' }, receipts: baseReceipts({ risk_tier: 'low' }), checks: [{ status: 'completed', conclusion: 'success' }], unresolvedThreads: 0 });
  assert.equal(uiHold.action, 'held-risk-tier');
  assert.equal(uiHold.reason, 'ui-change-human-merge');

  const medHold = evaluateMergeGate({ pull, baseBranch: 'main', expectedRepo: 'acme/demo', verifiedHeadSha: SHA_A, changedFiles: ['src/a.mjs'], config: { mode: 'auto', merge_strategy: 'squash' }, receipts: baseReceipts({ risk_tier: 'medium' }), checks: [{ status: 'completed', conclusion: 'success' }], unresolvedThreads: 0 });
  assert.equal(medHold.action, 'held-risk-tier');

  const partialHold = evaluateMergeGate({ pull, baseBranch: 'main', expectedRepo: 'acme/demo', verifiedHeadSha: SHA_A, changedFiles: ['src/a.mjs'], config: { mode: 'auto', merge_strategy: 'squash' }, receipts: baseReceipts({ all_phases_complete: false }), checks: [{ status: 'completed', conclusion: 'success' }], unresolvedThreads: 0 });
  assert.equal(partialHold.action, 'held-risk-tier');
});

test('Bug #6 regression & security checks: stacked PR 2 holds in auto mode and path traversal fails closed', () => {
  const pull = { state: 'open', draft: false, merged: false, base: { ref: 'pdd/issue-7', repo: { full_name: 'acme/demo', allow_squash_merge: true } }, head: { sha: SHA_A } };
  const receipts = {
    verify: { headSha: SHA_A, passed: true, reviewBeforeExecRequired: false, checks: [{ name: 'repo-tests', passed: true, exitCode: 0 }] },
    breakIt: { headSha: SHA_A, passed: true },
    review: { headSha: SHA_A, passed: true, verdict: 'PASS', must_fix: [], advisory: [], crossFamily: true, all_phases_complete: true, risk_tier: 'low' },
  };
  const stacked = evaluateMergeGate({ pull, baseBranch: 'pdd/issue-7', expectedRepo: 'acme/demo', verifiedHeadSha: SHA_A, changedFiles: ['src/fix.mjs'], config: { mode: 'auto', merge_strategy: 'squash' }, receipts, checks: [{ status: 'completed', conclusion: 'success' }], unresolvedThreads: 0, isStackedPr: true });
  assert.equal(stacked.action, 'held-risk-tier');
  assert.equal(stacked.reason, 'stacked-pr-human-merge');

  // Path traversal & invalid paths fail closed as protected
  assert.equal(matchProtectedPaths(['../etc/passwd']).protected, true);
  assert.equal(matchProtectedPaths(['.git/config']).protected, false);
  assert.equal(detectBuildScriptEdits(['.git/config']).hasUntrustedScriptEdits, true);
  assert.equal(detectBuildScriptEdits(['../outside.mjs']).hasUntrustedScriptEdits, true);

  // Merge gate hard security blockers: unresolved threads, draft PR, HEAD SHA mismatch, missing cross-family in auto
  const baseValid = { pull, baseBranch: 'pdd/issue-7', expectedRepo: 'acme/demo', verifiedHeadSha: SHA_A, changedFiles: ['src/fix.mjs'], config: { mode: 'auto', merge_strategy: 'squash' }, receipts, checks: [{ status: 'completed', conclusion: 'success' }], unresolvedThreads: 0 };
  assert.equal(evaluateMergeGate({ ...baseValid, unresolvedThreads: 1 }).reason, 'unresolved-review-threads');
  assert.equal(evaluateMergeGate({ ...baseValid, pull: { ...pull, draft: true } }).reason, 'pr-is-draft');
  assert.equal(evaluateMergeGate({ ...baseValid, pull: { ...pull, head: { sha: SHA_B } } }).reason, 'head-sha-mismatch');
  assert.equal(evaluateMergeGate({ ...baseValid, receipts: { ...receipts, review: { ...receipts.review, crossFamily: false } } }).reason, 'cross-family-review-required');
});

test('verify-gate fails closed on dirty worktree, HEAD SHA mismatch, and protected-path edits', async t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-verify-sec-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: dir });
  execFileSync('git', ['config', 'user.email', 't@example.com'], { cwd: dir });
  execFileSync('git', ['config', 'user.name', 't'], { cwd: dir });
  writeFileSync(join(dir, 'app.mjs'), 'export const x = 1;\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-qm', 'init'], { cwd: dir });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: dir });

  // 1. Dirty worktree fails closed before running any commands
  writeFileSync(join(dir, 'dirty.txt'), 'uncommitted\n', 'utf8');
  const headSha = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: dir, encoding: 'utf8' }).trim();
  const dirtyReceipt = await runVerifyGate({ worktreePath: dir, baseRef: 'main', expectedHeadSha: headSha, config: {} });
  assert.equal(dirtyReceipt.passed, false);
  assert.match(dirtyReceipt.checks[0].summary, /dirty/i);
  rmSync(join(dir, 'dirty.txt'));

  // 2. HEAD SHA mismatch fails closed
  const wrongSha = headSha === SHA_A ? SHA_B : SHA_A;
  const mismatchReceipt = await runVerifyGate({ worktreePath: dir, baseRef: 'main', expectedHeadSha: wrongSha, config: {} });
  assert.equal(mismatchReceipt.passed, false);
  assert.match(mismatchReceipt.checks.at(-1).summary, /HEAD SHA mismatch/i);

  // 3. Protected path edit requires reviewBeforeExecRequired without executing verify_command
  mkdirSync(join(dir, '.github', 'workflows'), { recursive: true });
  writeFileSync(join(dir, '.github', 'workflows', 'ci.yml'), 'name: ci\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-qm', 'touch workflow'], { cwd: dir });
  const newHead = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: dir, encoding: 'utf8' }).trim();
  let executed = false;
  const protReceipt = await runVerifyGate({
    worktreePath: dir, baseRef: 'main', expectedHeadSha: newHead,
    config: { verify_command: 'echo should-not-run' },
    execFn: async () => { executed = true; return { exitCode: 0 }; },
  });
  assert.equal(protReceipt.passed, false);
  assert.equal(protReceipt.reviewBeforeExecRequired, true);
  assert.equal(executed, false);
});

test('#185 regressions: runRepoTests=false skips Code-Space npm test in Prompt Space and passing pdd-prove skips duplicate auto-detected repo-tests', async t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-verify-185-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: dir });
  execFileSync('git', ['config', 'user.email', 't@example.com'], { cwd: dir });
  execFileSync('git', ['config', 'user.name', 't'], { cwd: dir });
  mkdirSync(join(dir, 'prompts'), { recursive: true });
  writeFileSync(join(dir, 'package.json'), JSON.stringify({ name: 'demo', scripts: { test: 'node --test' } }), 'utf8');
  writeFileSync(join(dir, 'prompts', 'app.prompt.md'), '# App\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-qm', 'init'], { cwd: dir });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: dir });
  writeFileSync(join(dir, 'prompts', 'app.prompt.md'), '# App v2\n', 'utf8');
  writeFileSync(join(dir, 'prompts', 'other.prompt.md'), '# Other\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-qm', 'prompt edit'], { cwd: dir });
  const headSha = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: dir, encoding: 'utf8' }).trim();

  // 1. Prompt Space verify (runPddProve: false, runRepoTests: false) runs pdd-lint only, NEVER npm test
  const psReceipt = await runVerifyGate({
    worktreePath: dir, baseRef: 'main', expectedHeadSha: headSha, config: {},
    isPddRepo: true, runPddProve: false, runRepoTests: false,
    execFn: async () => ({ exitCode: 0, stdout: 'ok\n' }),
  });
  assert.equal(psReceipt.passed, true);
  assert.equal(psReceipt.checks.some(c => c.name === 'pdd-lint'), true);
  assert.equal(psReceipt.checks.some(c => c.name === 'repo-tests'), false);
  const diffCheck = psReceipt.checks.find(c => c.name === 'git-diff');
  assert.equal(diffCheck.summary, 'prompts/app.prompt.md, prompts/other.prompt.md', '#196: git-diff summary must join -z paths with ", " instead of NUL-gluing');

  // 2. Code Space verify when pdd-prove runs (pass OR fail) and no explicit verify_command: skips duplicate repo-tests
  const csReceipt = await runVerifyGate({
    worktreePath: dir, baseRef: 'main', expectedHeadSha: headSha, config: {},
    isPddRepo: true, runPddProve: true,
    execFn: async () => ({ exitCode: 0, stdout: 'ok\n' }),
  });
  assert.equal(csReceipt.passed, true);
  assert.equal(csReceipt.checks.some(c => c.name === 'pdd-prove'), true);
  assert.equal(csReceipt.checks.some(c => c.name === 'repo-tests'), false, 'must not double-run auto-detected npm test after pdd-prove passed');

  // 3. #226 regression: failing pdd-prove STILL skips duplicate auto-detected repo-tests
  const csFailReceipt = await runVerifyGate({
    worktreePath: dir, baseRef: 'main', expectedHeadSha: headSha, config: {},
    isPddRepo: true, runPddProve: true,
    execFn: async (bin, args) => ({ exitCode: args.includes('prove') ? 1 : 0, stdout: args.includes('prove') ? 'failed\n' : 'ok\n' }),
  });
  assert.equal(csFailReceipt.passed, false);
  assert.equal(csFailReceipt.checks.some(c => c.name === 'pdd-prove'), true);
  assert.equal(csFailReceipt.checks.some(c => c.name === 'repo-tests'), false, '#226: failing pdd-prove must not re-run duplicate auto-detected npm test');
});
