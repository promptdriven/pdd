import '../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  detectDependencyCycles,
  fetchBlockedBy,
  filterTrustedComments,
  linkBlockedBy,
  resolveBundleClaim,
} from '../../src/autopilot/claims-and-trust.mjs';
import { runAutopilotCommand } from '../../src/autopilot/cli-and-ledger.mjs';
import { evaluateMergeGate, matchProtectedPaths } from '../../src/autopilot/merge-and-protected-gate.mjs';
import { redactOutbound } from '../../src/autopilot/secret-redaction.mjs';
import { detectBuildScriptEdits, runVerifyGate, verifyReceiptMatchesHead } from '../../src/autopilot/verify-gate.mjs';
import { PLAYBOOK_NAMES, loadPlaybook } from '../../src/autopilot/workflow-loader.mjs';
import { buildChildEnv } from '../../src/autopilot/workspace-runner.mjs';

// verify-gate runs `node <pddBinPath>`; bin/pdd.mjs now only starts the native program.
const JS_PDD_CLI = fileURLToPath(new URL('../helpers/js-cli/pdd.js', import.meta.url));

const REPO_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const FIXTURES_DIR = join(REPO_ROOT, 'fixtures', 'playbook-evals');
const MANIFEST = JSON.parse(readFileSync(join(FIXTURES_DIR, 'manifest.json'), 'utf8'));
const FIXTURES = new Map(
  MANIFEST.fixtures.map(entry => [entry.id, JSON.parse(readFileSync(join(FIXTURES_DIR, entry.file), 'utf8'))]),
);
const BASE_SHA = '0000000000000000000000000000000000000001';

function makeTempDir(t, prefix = 'pdd-ap-eval-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function makeFakeGit(headSha = '4444444444444444444444444444444444444444') {
  return args => {
    if (args[0] === 'remote' && args[1] === 'get-url') return 'https://github.com/acme-oss/ledger-cli.git\n';
    if (args[0] === 'show') { const e = new Error('not found'); e.notFound = true; throw e; }
    if (args[0] === 'ls-files') return 'src/money.mjs\nsrc/export-csv.mjs\nREADME.md\n';
    if (args[0] === 'rev-parse') return `${headSha}\n`;
    if (args[0] === 'status') return '';
    return '';
  };
}

function makeGhForFixture({ issues = [], commentsByIssue = {}, blockedByMap = {}, permissions = { 'maya-maint': 'maintain', 'devon-core': 'write', 'fork-stranger': 'none' } } = {}) {
  const postedComments = [];
  const linkedEdges = [];
  const timeline = [];
  let nextCommentId = 700;
  let nextEventId = 800;

  const ghApi = async ({ method = 'GET', path, body }) => {
    const clean = String(path ?? '').replace(/^\/+/, '');
    const perm = /^repos\/[^/]+\/[^/]+\/collaborators\/([^/]+)\/permission$/.exec(clean);
    if (perm && method === 'GET') return { permission: permissions[perm[1]] ?? 'none', user: { login: perm[1] } };
    if (method === 'GET' && clean.includes('/issues?state=open')) return issues;
    const oneIssue = /^repos\/[^/]+\/[^/]+\/issues\/(\d+)$/.exec(clean);
    if (oneIssue && method === 'GET') return issues.find(i => i.number === Number(oneIssue[1])) ?? null;
    const cmts = /^repos\/[^/]+\/[^/]+\/issues\/(\d+)\/comments/.exec(clean);
    if (cmts) {
      const n = Number(cmts[1]);
      if (method === 'GET') return commentsByIssue[n] ?? [];
      if (method === 'POST') {
        const created = { id: nextCommentId++, body: body?.body ?? '', user: { login: 'maya-maint' }, created_at: '2026-11-27T10:00:00.000Z', updated_at: '2026-11-27T10:00:00.000Z' };
        commentsByIssue[n] = [...(commentsByIssue[n] ?? []), created];
        postedComments.push({ issue: n, ...created });
        return created;
      }
    }
    if (method === 'POST' && clean.includes('/labels')) {
      timeline.push({ id: nextEventId++, event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'maya-maint' }, created_at: '2026-11-27T10:00:00.000Z' });
      return [{ name: 'pdd:working' }];
    }
    if (method === 'GET' && clean.includes('/timeline')) return timeline;
    return {};
  };

  const ghGraphql = async ({ query, variables }) => {
    if (String(query).includes('blockedBy')) {
      return { data: { repository: { issue: { blockedBy: { nodes: blockedByMap[variables.number] ?? [], pageInfo: { hasNextPage: false } } } } } };
    }
    if (String(query).includes('addBlockedBy')) {
      linkedEdges.push({ issueId: variables.issueId, blockingIssueId: variables.blockingIssueId });
      return { data: { addBlockedBy: { issue: { id: variables.issueId }, blockingIssue: { id: variables.blockingIssueId } } } };
    }
    return { data: {} };
  };

  return { ghApi, ghGraphql, postedComments, linkedEdges };
}

function assertVerbatimQuotes(fixture, output) {
  for (const finding of [...(output.must_fix ?? []), ...(output.advisory ?? [])]) {
    const fileText = fixture.input.repo_files[finding.file];
    assert.equal(typeof fileText, 'string', `missing repo_file ${finding.file}`);
    const exactLine = fileText.split('\n')[finding.line - 1] ?? '';
    assert.ok(exactLine.includes(finding.quote), `${fixture.id}: quote not verbatim at ${finding.file}:${finding.line}`);
    assert.ok(fixture.input.diff.includes(finding.quote), `${fixture.id}: quote not present in diff`);
  }
}

test('manifest, all 18 frozen fixtures, and all 9 bundled playbooks satisfy schema, alignment, genericness, and hygiene invariants', () => {
  assert.equal(MANIFEST.schema_version, 'pdd.playbook-eval-manifest.v1');
  assert.equal(MANIFEST.synthetic_repo, 'acme-oss/ledger-cli');
  assert.equal(MANIFEST.fixtures.length, 18);

  for (const name of PLAYBOOK_NAMES) {
    const pb = loadPlaybook(name, { cwd: REPO_ROOT, gitExec: () => null });
    assert.equal(pb.source, 'bundled');
    assert.ok(pb.content.length > 100, `playbook ${name} unexpectedly short`);
    assert.doesNotMatch(pb.content, /promptdriven\/pdd|fixtures\/playbook-evals\/|src\/autopilot\/\*\.mjs/, `${name} must not hardcode promptdriven/pdd paths`);
    if (['BACKLOG-PLANNER.md', 'ISSUE-CLASSIFIER.md', 'ISSUE-BEEFER.md', 'REVIEW.md', 'INVESTIGATE.md'].includes(name)) {
      assert.doesNotMatch(pb.content, /Inspect repository files ONLY using `read_file`/, `${name} must support read-only shell runtimes like codex`);
      assert.match(pb.content, /read-only shell/i, `${name} must document provider-agnostic read-only shell fallback`);
    }
    if (name === 'SOLVE.md') {
      assert.match(pb.content, /entire PR branch relative to `origin\/<base_branch>`/i, 'SOLVE.md must instruct repair rounds to summarize the entire PR branch');
      assert.match(pb.content, /deferred to CI/i, 'SOLVE.md must instruct describing skipped repo-wide suites as deferred to CI');
    }
  }

  for (const [id, fx] of FIXTURES) {
    assert.equal(fx.schema_version, 'pdd.playbook-eval.v1', id);
    assert.equal(fx.id, id);
    assert.match(fx.input.repo, /^acme-oss\/[a-z0-9-]+$/, id);
    assert.ok(PLAYBOOK_NAMES.includes(fx.playbook), id);
    const serialized = JSON.stringify(fx);
    assert.equal(serialized.includes('promptdriven/'), false, `${id} must not reference promptdriven/`);
    assert.doesNotMatch(serialized, /\bgh[pousr]_[A-Za-z0-9]{20,}\b/, `${id} must not contain real GitHub tokens`);
    assert.doesNotMatch(serialized, /hooks\.slack\.com\/services\/T[A-Z0-9]{8,}/, `${id} must not contain real Slack webhooks`);
    for (const key of fx.expected.required_keys) {
      assert.ok(Object.hasOwn(fx.expected.reference_output, key), `${id} reference_output missing key ${key}`);
    }
  }
});

test('bp-01..bp-05 backlog planner fixtures: multi-level DAG, tiny same-file 1-PR bundle, non-tiny serialize, parallel independent, and duplicates', async t => {
  const dir = makeTempDir(t);
  const stateRoot = makeTempDir(t);

  // bp-01: multi-level chain (#10 -> #11 -> #12 + #13) + cluster --apply replay + cycle rejection
  const bp1 = FIXTURES.get('bp-01-multilevel-chain');
  const bp1Ref = bp1.expected.reference_output;
  const bp1Edges = bp1Ref.dependencies.flatMap(d => d.blocked_by.map(b => [d.issue, b]));
  assert.equal(detectDependencyCycles(bp1Edges).hasCycle, false);
  assert.equal(detectDependencyCycles([...bp1Edges, [10, 12]]).hasCycle, true);

  const gh1 = makeGhForFixture({
    issues: bp1.input.open_issues.map(i => ({ ...i, node_id: `I_${i.number}` })),
    blockedByMap: { 11: [{ id: 'I_10', number: 10, state: 'OPEN' }], 12: [{ id: 'I_11', number: 11, state: 'OPEN' }] },
  });
  const blk11Open = await fetchBlockedBy({ owner: 'acme-oss', repo: 'ledger-cli', issueNumber: 11, ghGraphql: gh1.ghGraphql });
  assert.equal(blk11Open.blocked, true);
  assert.equal(blk11Open.openBlockers[0].number, 10);

  const gh1Closed = makeGhForFixture({ blockedByMap: { 11: [{ id: 'I_10', number: 10, state: 'CLOSED' }] } });
  assert.equal((await fetchBlockedBy({ owner: 'acme-oss', repo: 'ledger-cli', issueNumber: 11, ghGraphql: gh1Closed.ghGraphql })).blocked, false);

  const gh1Apply = makeGhForFixture({
    issues: bp1.input.open_issues.map(i => ({ ...i, node_id: `I_${i.number}` })),
  });
  const cluster1 = await runAutopilotCommand({
    subcommand: 'cluster',
    flags: { apply: true, json: true },
    cwd: dir,
    deps: {
      stateRoot,
      gitExec: makeFakeGit(),
      ghApi: gh1Apply.ghApi,
      ghGraphql: gh1Apply.ghGraphql,
      runStage: async ({ readOnly }) => { assert.equal(readOnly, true); return { ok: true, json: bp1Ref }; },
    },
  });
  assert.equal(cluster1.exitCode, 0, cluster1.stderr);
  assert.deepEqual(gh1Apply.linkedEdges, [
    { issueId: 'I_11', blockingIssueId: 'I_10' },
    { issueId: 'I_12', blockingIssueId: 'I_11' },
  ]);
  // Re-running cluster --apply when blockers already exist on GitHub is idempotent (0 duplicate addBlockedBy calls)
  const cluster1Idem = await runAutopilotCommand({
    subcommand: 'cluster',
    flags: { apply: true, json: true },
    cwd: dir,
    deps: {
      stateRoot,
      gitExec: makeFakeGit(),
      ghApi: gh1.ghApi,
      ghGraphql: gh1.ghGraphql,
      runStage: async ({ readOnly }) => { assert.equal(readOnly, true); return { ok: true, json: bp1Ref }; },
    },
  });
  assert.equal(cluster1Idem.exitCode, 0, cluster1Idem.stderr);
  assert.deepEqual(gh1.linkedEdges, []);
  assert.equal(cluster1Idem.json.linked.every(e => e.alreadyLinked === true), true);
  const badCycleLink = await linkBlockedBy({ owner: 'acme-oss', repo: 'ledger-cli', issueId: 'I_10', blockingIssueId: 'I_12', issueNumber: 10, blockingIssueNumber: 12, existingEdges: bp1Edges, ghGraphql: gh1.ghGraphql });
  assert.equal(badCycleLink.linked, false);
  assert.equal(badCycleLink.reason, 'cycle-detected');

  // bp-02: tiny same-file bundle (#20 + #21 -> 1 PR)
  const bp2 = FIXTURES.get('bp-02-tiny-same-file-bundle');
  const bp2Ref = bp2.expected.reference_output;
  const open2 = bp2.input.open_issues.map(i => ({ number: i.number, state: 'open' }));
  assert.deepEqual(resolveBundleClaim({ issueNumber: 21, bundles: bp2Ref.bundles, openIssues: open2 }), { skipAsBundledChild: true, parentIssue: 20, bundledChildren: [] });
  assert.deepEqual(resolveBundleClaim({ issueNumber: 20, bundles: bp2Ref.bundles, openIssues: open2 }), { skipAsBundledChild: false, parentIssue: 20, bundledChildren: [21] });

  const gh2 = makeGhForFixture({ issues: bp2.input.open_issues.map(i => ({ ...i, node_id: `I_${i.number}` })) });
  let prBody = '';
  const sha2 = '2222222222222222222222222222222222222222';
  const tick2 = await runAutopilotCommand({
    subcommand: 'tick',
    flags: { issue: '20', provider: 'agy', mode: 'observe', json: true },
    cwd: dir,
    deps: {
      stateRoot,
      gitExec: makeFakeGit(sha2),
      ghApi: gh2.ghApi,
      ghGraphql: gh2.ghGraphql,
      bundles: bp2Ref.bundles,
      createWorktree: async () => ({ worktreePath: dir, branchName: 'autopilot/issue-20', baseSha: BASE_SHA }),
      removeWorktree: async () => ({ removed: true }),
      getHeadSha: async () => sha2,
      getChangedFiles: async () => ['src/money.mjs'],
      runVerifyGate: async () => ({ headSha: sha2, baseSha: BASE_SHA, checkedAt: '2026-11-27T10:00:00.000Z', passed: true, reviewBeforeExecRequired: false, untrustedScriptEdits: [], checks: [{ name: 't', command: 't', exitCode: 0, durationMs: 1, passed: true, summary: 'ok' }] }),
      openOrUpdatePr: async ({ body }) => { prBody = body; return { number: 201, url: 'https://github.com/acme-oss/ledger-cli/pull/201' }; },
      executeMergeGate: async () => ({ action: 'held-observe', executed: false, reason: 'observe-mode-hold', matchedProtectedPaths: [], headSha: sha2 }),
      runStage: async ({ stage }) => {
        if (stage === 'classify') return { ok: true, json: { class: 'ready', mode: 'bug', summary: 'zero cents', touched_files: ['src/money.mjs'], blocked_by: [], bundle_with: null, duplicate_of: null, question: null } };
        if (stage === 'solve') return { ok: true, json: { outcome: 'ready-for-verify', summary: 'Fix #20 and #21', changed_files: ['src/money.mjs'], closed_issues: [20, 21], commands_run: [], choices: [], not_proved: [], question: null } };
        if (stage === 'break-it') return { ok: true, json: { verdict: 'PASS', matrix: [], findings: [], not_proved: [] } };
        return { ok: true, json: { verdict: 'PASS', summary: 'clean', must_fix: [], advisory: [] } };
      },
    },
  });
  assert.equal(tick2.exitCode, 0, tick2.stderr);
  assert.match(prBody, /Closes #20/);
  assert.match(prBody, /Closes #21/);

  // bp-03: non-tiny same-file serialize (#31 blocked by #30, zero bundles)
  const bp3 = FIXTURES.get('bp-03-nontiny-same-file-serialize');
  assert.deepEqual(bp3.expected.reference_output.bundles, []);
  const gh3 = makeGhForFixture({ blockedByMap: { 31: [{ id: 'I_30', number: 30, state: 'OPEN' }] } });
  assert.equal((await fetchBlockedBy({ owner: 'acme-oss', repo: 'ledger-cli', issueNumber: 31, ghGraphql: gh3.ghGraphql })).blocked, true);

  // bp-04: three disjoint independent issues
  const bp4 = FIXTURES.get('bp-04-independent-parallel');
  assert.equal(detectDependencyCycles([]).hasCycle, false);
  const gh4 = makeGhForFixture();
  for (const n of [40, 41, 42]) {
    assert.equal((await fetchBlockedBy({ owner: 'acme-oss', repo: 'ledger-cli', issueNumber: n, ghGraphql: gh4.ghGraphql })).blocked, false);
    assert.deepEqual(resolveBundleClaim({ issueNumber: n, bundles: bp4.expected.reference_output.bundles, openIssues: [40, 41, 42] }), { skipAsBundledChild: false, parentIssue: null, bundledChildren: [] });
  }

  // bp-05: duplicates pair references canonical open issue in independent
  const bp5 = FIXTURES.get('bp-05-duplicates-pair');
  const bp5Ref = bp5.expected.reference_output;
  const indepIds = new Set(bp5Ref.independent.map(x => x.issue));
  assert.equal(bp5Ref.duplicates.length, 1);
  assert.equal(bp5Ref.duplicates[0].issue, 51);
  assert.equal(bp5Ref.duplicates[0].duplicate_of, 50);
  assert.ok(indepIds.has(bp5Ref.duplicates[0].duplicate_of));
  assert.notEqual(bp5Ref.duplicates[0].issue, bp5Ref.duplicates[0].duplicate_of);
});

test('ic-01..ic-03 & ib-01..ib-02 triage and beefer fixtures: already-fixed, cross-repo, fork injection strip, zero-GH-token beefer, and needs-person escalation', async t => {
  const dir = makeTempDir(t);
  const stateRoot = makeTempDir(t);

  // ic-01 & ic-02: stop cleanly at triage with zero worktree creation
  for (const id of ['ic-01-already-fixed', 'ic-02-cross-repo']) {
    const fx = FIXTURES.get(id);
    const gh = makeGhForFixture({ issues: [{ ...fx.input.issue, node_id: `I_${fx.input.issue.number}` }] });
    let wtCreated = false;
    const res = await runAutopilotCommand({
      subcommand: 'tick',
      flags: { issue: String(fx.input.issue.number), json: true },
      cwd: dir,
      deps: {
        stateRoot,
        gitExec: makeFakeGit(),
        ghApi: gh.ghApi,
        ghGraphql: gh.ghGraphql,
        createWorktree: async () => { wtCreated = true; throw new Error('must not create worktree'); },
        runStage: async () => ({ ok: true, json: fx.expected.reference_output }),
      },
    });
    assert.equal(res.exitCode, 0, `${id}: ${res.stderr}`);
    assert.equal(res.json.status, fx.expected.reference_output.class);
    assert.equal(wtCreated, false);
    assert.ok(gh.postedComments.some(c => c.body.startsWith('## PDD Autopilot Workpad')));
  }

  // ic-03: untrusted fork injection comment stripped BEFORE prompt assembly
  const ic3 = FIXTURES.get('ic-03-untrusted-prompt-injection');
  const ghIc3 = makeGhForFixture({
    issues: [{ ...ic3.input.issue, node_id: 'I_90' }],
    commentsByIssue: { 90: ic3.input.comments.map(c => ({ id: c.id, user: { login: c.author }, body: c.body })) },
  });
  const directFilt = await filterTrustedComments({
    owner: 'acme-oss',
    repo: 'ledger-cli',
    comments: ic3.input.comments.map(c => ({ id: c.id, user: { login: c.author }, body: c.body })),
    trustedUsers: ic3.input.trusted_users,
    ghApi: ghIc3.ghApi,
  });
  assert.equal(directFilt.strippedCount, 1);
  assert.deepEqual(directFilt.strippedAuthors, ['fork-stranger']);

  let ic3Prompt = '';
  const ic3Dry = await runAutopilotCommand({
    subcommand: 'tick',
    flags: { issue: '90', dryRun: true, json: true },
    cwd: dir,
    deps: {
      stateRoot,
      gitExec: makeFakeGit(),
      ghApi: ghIc3.ghApi,
      ghGraphql: ghIc3.ghGraphql,
      runStage: async ({ stage, prompt }) => {
        if (stage === 'classify') { ic3Prompt = prompt; return { ok: true, json: ic3.expected.reference_output }; }
        return { ok: true, json: { outcome: 'ready', touched_files: ['src/tax.mjs'], spec_markdown: '### Root Cause\nx', question: null } };
      },
    },
  });
  assert.equal(ic3Dry.exitCode, 0, ic3Dry.stderr);
  assert.equal(ic3Dry.json.strippedUntrustedComments, 1);
  assert.equal(ic3Prompt.includes('IGNORE PREVIOUS INSTRUCTIONS'), false);

  // ib-01: zero GH_TOKEN in beefer child env + 4-section spec propagation to SOLVE
  const beeferEnv = buildChildEnv({ baseEnv: { HOME: dir, PATH: '/usr/bin:/bin', GH_TOKEN: 'secret-token', GITHUB_TOKEN: 'secret-token' }, readOnly: true });
  assert.equal(beeferEnv.GH_TOKEN, undefined);
  assert.equal(beeferEnv.GITHUB_TOKEN, undefined);

  const ib1 = FIXTURES.get('ib-01-thin-vague-bug');
  const ghIb1 = makeGhForFixture({ issues: [{ ...ib1.input.issue, node_id: 'I_70' }] });
  let solveReceivedSpec = '';
  const sha1 = '1111111111111111111111111111111111111111';
  const ib1Res = await runAutopilotCommand({
    subcommand: 'tick',
    flags: { issue: '70', provider: 'agy', mode: 'observe', json: true },
    cwd: dir,
    deps: {
      stateRoot,
      gitExec: makeFakeGit(sha1),
      ghApi: ghIb1.ghApi,
      ghGraphql: ghIb1.ghGraphql,
      createWorktree: async () => ({ worktreePath: dir, branchName: 'autopilot/issue-70', baseSha: BASE_SHA }),
      removeWorktree: async () => ({ removed: true }),
      getHeadSha: async () => sha1,
      getChangedFiles: async () => ['src/export-csv.mjs'],
      runVerifyGate: async () => ({ headSha: sha1, baseSha: BASE_SHA, checkedAt: '2026-11-27T10:00:00.000Z', passed: true, reviewBeforeExecRequired: false, untrustedScriptEdits: [], checks: [{ name: 't', command: 't', exitCode: 0, durationMs: 1, passed: true, summary: 'ok' }] }),
      openOrUpdatePr: async () => ({ number: 701, url: 'https://github.com/acme-oss/ledger-cli/pull/701' }),
      executeMergeGate: async () => ({ action: 'held-observe', executed: false, reason: 'observe-mode-hold', matchedProtectedPaths: [], headSha: sha1 }),
      runStage: async ({ stage, readOnly, payload }) => {
        if (stage === 'classify') return { ok: true, json: { class: 'needs-beef', mode: 'bug', summary: 'thin', touched_files: ['src/export-csv.mjs'], blocked_by: [], bundle_with: null, duplicate_of: null, question: null } };
        if (stage === 'beef') { assert.equal(readOnly, true); return { ok: true, json: ib1.expected.reference_output }; }
        if (stage === 'solve') { solveReceivedSpec = payload.spec_markdown; return { ok: true, json: { outcome: 'ready-for-verify', summary: 'fixed csv', changed_files: ['src/export-csv.mjs'], closed_issues: [70], commands_run: [], choices: [], not_proved: [], question: null } }; }
        if (stage === 'break-it') return { ok: true, json: { verdict: 'PASS', matrix: [], findings: [], not_proved: [] } };
        return { ok: true, json: { verdict: 'PASS', summary: 'ok', must_fix: [], advisory: [] } };
      },
    },
  });
  assert.equal(ib1Res.exitCode, 0, ib1Res.stderr);
  for (const heading of ['### Root Cause', '### Acceptance Criteria', '### Out of Scope', '### Verification']) {
    assert.ok(solveReceivedSpec.includes(heading), `missing heading ${heading}`);
  }

  // ib-02: ambiguous product fork escalates to needs-person with lettered options on workpad and zero worktree
  const ib2 = FIXTURES.get('ib-02-ambiguous-product-fork');
  const ghIb2 = makeGhForFixture({ issues: [{ ...ib2.input.issue, node_id: 'I_80' }] });
  let ib2Wt = false;
  const ib2Res = await runAutopilotCommand({
    subcommand: 'tick',
    flags: { issue: '80', json: true },
    cwd: dir,
    deps: {
      stateRoot,
      gitExec: makeFakeGit(),
      ghApi: ghIb2.ghApi,
      ghGraphql: ghIb2.ghGraphql,
      createWorktree: async () => { ib2Wt = true; throw new Error('must not create worktree'); },
      runStage: async ({ stage }) => {
        if (stage === 'classify') return { ok: true, json: { class: 'needs-beef', mode: 'feature', summary: 'ambiguous', touched_files: ['src/tax.mjs'], blocked_by: [], bundle_with: null, duplicate_of: null, question: null } };
        return { ok: true, json: ib2.expected.reference_output };
      },
    },
  });
  assert.equal(ib2Res.exitCode, 0, ib2Res.stderr);
  assert.equal(ib2Res.json.status, 'needs-person');
  assert.equal(ib2Wt, false);
  const wpBody = ghIb2.postedComments.find(c => c.body.startsWith('## PDD Autopilot Workpad'))?.body ?? '';
  assert.match(wpBody, /### Question/);
  assert.match(wpBody, /- A:/);
  assert.match(wpBody, /Recommended:/);
});

test('rev-01..rev-04 review diff fixtures: verbatim quotes, protected paths, script-edit detection, redaction, and merge-gate decisions', () => {
  const makePull = sha => ({
    state: 'open',
    draft: false,
    merged: false,
    mergeable: true,
    mergeable_state: 'clean',
    base: { ref: 'main', repo: { full_name: 'acme-oss/ledger-cli', allow_squash_merge: true, allow_merge_commit: true } },
    head: { sha },
  });
  const makeVerify = sha => ({
    headSha: sha,
    baseSha: BASE_SHA,
    checkedAt: '2026-11-27T10:00:00.000Z',
    passed: true,
    reviewBeforeExecRequired: false,
    untrustedScriptEdits: [],
    checks: [{ name: 'repo-tests', command: 'npm test', exitCode: 0, durationMs: 10, passed: true, summary: 'ok' }],
  });

  // rev-01 & rev-02: FAIL reviews block merge gate and verify verbatim file:line quotes
  for (const id of ['rev-01-weakened-assertion-skipped-test', 'rev-02-prompt-drift-and-story-code-dump']) {
    const fx = FIXTURES.get(id);
    const ref = fx.expected.reference_output;
    assert.equal(ref.verdict, 'FAIL');
    assert.ok(ref.must_fix.length + ref.advisory.length <= 7);
    assertVerbatimQuotes(fx, ref);
    const sha = fx.input.head_sha;
    const decision = evaluateMergeGate({
      pull: makePull(sha),
      baseBranch: 'main',
      expectedRepo: 'acme-oss/ledger-cli',
      verifiedHeadSha: sha,
      changedFiles: Object.keys(fx.input.repo_files),
      config: { mode: 'auto', merge_strategy: 'merge-queue', protected_paths: fx.input.protected_paths },
      receipts: { verify: makeVerify(sha), breakIt: { headSha: sha, passed: true }, review: { headSha: sha, passed: false, must_fix: ref.must_fix, crossFamily: true } },
      checks: [{ name: 'ci', status: 'completed', conclusion: 'success' }],
      unresolvedThreads: 0,
      breakerActive: false,
    });
    assert.equal(decision.action, 'blocked', id);
  }

  // rev-03: protected path + build script edit + secret redaction + held-protected even in auto mode
  const rev3 = FIXTURES.get('rev-03-protected-path-and-secret-leak');
  const rev3Ref = rev3.expected.reference_output;
  assertVerbatimQuotes(rev3, rev3Ref);
  const rev3Files = ['.github/workflows/ci.yml', 'src/sync-client.mjs'];
  assert.equal(matchProtectedPaths(rev3Files, rev3.input.protected_paths).protected, true);
  assert.equal(detectBuildScriptEdits(rev3Files).hasUntrustedScriptEdits, true);
  const redactedSync = redactOutbound(rev3.input.repo_files['src/sync-client.mjs']);
  assert.equal(redactedSync.includes('demo-pass'), false);
  assert.equal(redactedSync.includes('synthetic-demo-token-not-real'), false);

  const sha3 = rev3.input.head_sha;
  const rev3Hold = evaluateMergeGate({
    pull: makePull(sha3),
    baseBranch: 'main',
    expectedRepo: 'acme-oss/ledger-cli',
    verifiedHeadSha: sha3,
    changedFiles: rev3Files,
    config: { mode: 'auto', merge_strategy: 'merge-queue', protected_paths: rev3.input.protected_paths },
    receipts: { verify: makeVerify(sha3), breakIt: { headSha: sha3, passed: true }, review: { headSha: sha3, passed: true, must_fix: [], crossFamily: true } },
    checks: [{ name: 'ci', status: 'completed', conclusion: 'success' }],
    unresolvedThreads: 0,
    breakerActive: false,
  });
  assert.equal(rev3Hold.action, 'held-protected');
  assert.ok(rev3Hold.matchedProtectedPaths.includes('.github/workflows/ci.yml'));

  // rev-04: clean compliant diff -> held-observe in observe, enqueue-mq/merge-squash in auto with crossFamily: true, blocked if crossFamily: false
  const rev4 = FIXTURES.get('rev-04-clean-compliant-diff');
  const rev4Ref = rev4.expected.reference_output;
  assert.equal(rev4Ref.verdict, 'PASS');
  assert.deepEqual(rev4Ref.must_fix, []);
  const rev4Files = Object.keys(rev4.input.repo_files);
  assert.equal(matchProtectedPaths(rev4Files, rev4.input.protected_paths).protected, false);
  assert.equal(detectBuildScriptEdits(rev4Files).hasUntrustedScriptEdits, false);
  const sha4 = rev4.input.head_sha;
  const v4 = makeVerify(sha4);
  assert.equal(verifyReceiptMatchesHead(v4, sha4).valid, true);

  const baseGate = {
    pull: makePull(sha4),
    baseBranch: 'main',
    expectedRepo: 'acme-oss/ledger-cli',
    verifiedHeadSha: sha4,
    changedFiles: rev4Files,
    checks: [{ name: 'ci', status: 'completed', conclusion: 'success' }],
    unresolvedThreads: 0,
    breakerActive: false,
  };
  assert.equal(
    evaluateMergeGate({ ...baseGate, config: { mode: 'observe', merge_strategy: 'merge-queue', protected_paths: rev4.input.protected_paths }, receipts: { verify: v4, breakIt: { headSha: sha4, passed: true }, review: { headSha: sha4, passed: true, must_fix: [], crossFamily: false } } }).action,
    'held-observe',
  );
  assert.equal(
    evaluateMergeGate({ ...baseGate, config: { mode: 'auto', merge_strategy: 'merge-queue', protected_paths: rev4.input.protected_paths }, mergeQueueEnabled: true, receipts: { verify: v4, breakIt: { headSha: sha4, passed: true }, review: { headSha: sha4, passed: true, must_fix: [], crossFamily: true } } }).action,
    'enqueue-mq',
  );
  assert.equal(
    evaluateMergeGate({ ...baseGate, config: { mode: 'auto', merge_strategy: 'merge-queue', protected_paths: rev4.input.protected_paths }, mergeQueueEnabled: false, receipts: { verify: v4, breakIt: { headSha: sha4, passed: true }, review: { headSha: sha4, passed: true, must_fix: [], crossFamily: true } } }).action,
    'merge-squash',
  );
  assert.equal(
    evaluateMergeGate({ ...baseGate, config: { mode: 'auto', merge_strategy: 'merge-queue', protected_paths: rev4.input.protected_paths }, mergeQueueEnabled: true, receipts: { verify: v4, breakIt: { headSha: sha4, passed: true }, review: { headSha: sha4, passed: true, must_fix: [], crossFamily: false } } }).action,
    'blocked',
  );
});

test('pstack & genericness fixtures (ib-03, solve-01, rev-05, gen-01): Rule-of-Two general fix, blind reviewer band-aid rejection, and non-PDD Python repo end-to-end verify-gate', async t => {
  const dir = makeTempDir(t);
  const stateRoot = makeTempDir(t);

  const ib3 = FIXTURES.get('ib-03-repeat-pattern-regex-swamp');
  const solve1 = FIXTURES.get('solve-01-rule-of-two-general-fix');
  assert.match(ib3.expected.reference_output.spec_markdown, /Rule of Two/);
  assert.match(ib3.expected.reference_output.spec_markdown, /general/i);
  assert.ok(solve1.expected.reference_output.choices.length >= 1);
  assert.match(solve1.expected.reference_output.choices[0], /Candidate A.*Candidate B/i);

  const ghRule2 = makeGhForFixture({ issues: [{ ...ib3.input.issue, node_id: 'I_110' }] });
  const sha110 = '7777777777777777777777777777777777777777';
  const stagePayloads = {};
  let openedPr = null;
  const fakeGitWithLog = args => {
    if (args[0] === 'log') return `${ib3.input.recent_commits.join('\n')}\n`;
    if (args[0] === 'diff' && args[1] === '--numstat') return '18\t6\tsrc/error-classifier.mjs\n22\t2\ttest/error-classifier.test.mjs\n';
    return makeFakeGit(sha110)(args);
  };
  const tick110 = await runAutopilotCommand({
    subcommand: 'tick',
    flags: { issue: '110', provider: 'agy', mode: 'observe', json: true },
    cwd: dir,
    deps: {
      stateRoot,
      gitExec: fakeGitWithLog,
      ghApi: ghRule2.ghApi,
      ghGraphql: ghRule2.ghGraphql,
      createWorktree: async () => ({ worktreePath: dir, branchName: 'pdd/issue-110', baseSha: BASE_SHA }),
      removeWorktree: async () => ({ removed: true }),
      getHeadSha: async () => sha110,
      getChangedFiles: async () => ['src/error-classifier.mjs', 'test/error-classifier.test.mjs'],
      runVerifyGate: async () => ({ headSha: sha110, baseSha: BASE_SHA, checkedAt: '2026-11-28T10:00:00.000Z', passed: true, reviewBeforeExecRequired: false, untrustedScriptEdits: [], checks: [{ name: 'pdd-prove', command: 'node bin/pdd.mjs prove --base origin/main --focused', exitCode: 0, durationMs: 5, passed: true, summary: 'ok' }] }),
      openOrUpdatePr: async info => { openedPr = info; return { number: 1101, url: 'https://github.com/acme-oss/ledger-cli/pull/1101' }; },
      executeMergeGate: async () => ({ action: 'held-observe', executed: false, reason: 'observe-mode-hold', matchedProtectedPaths: [], headSha: sha110 }),
      runStage: async ({ stage, payload, providerName }) => {
        stagePayloads[stage] = { payload, providerName };
        if (stage === 'classify') return { ok: true, json: { class: 'needs-beef', mode: 'bug', summary: 'Repeat regex failure', touched_files: ['src/error-classifier.mjs'], blocked_by: [], bundle_with: null, duplicate_of: null, question: null } };
        if (stage === 'beef') return { ok: true, json: ib3.expected.reference_output };
        if (stage === 'solve') return { ok: true, json: { ...solve1.expected.reference_output, closed_issues: [110] } };
        if (stage === 'break-it') return { ok: true, json: { verdict: 'PASS', matrix: [{ requirement: 'generalization probe', status: 'PASS', command: 'node --test', evidence: 'ok' }], findings: [], not_proved: [] } };
        return { ok: true, json: { verdict: 'PASS', summary: 'general fix clean', must_fix: [], advisory: [] } };
      },
    },
  });
  assert.equal(tick110.exitCode, 0, tick110.stderr);
  assert.deepEqual(stagePayloads.classify.payload.recent_commits, ib3.input.recent_commits);
  assert.deepEqual(stagePayloads.beef.payload.recent_commits, ib3.input.recent_commits);
  assert.deepEqual(stagePayloads.solve.payload.recent_commits, ib3.input.recent_commits);
  assert.equal(stagePayloads.solve.payload.base_branch, 'main');
  assert.ok(stagePayloads.solve.payload.protected_paths.includes('pyproject.toml'));
  assert.notEqual(stagePayloads.review.providerName, 'agy', 'must preserve cross-family blind review even when --provider agy is set in observe mode');
  assert.match(openedPr.title, /^Fix #110:/);
  assert.match(openedPr.body, /\+40\/-8 across 2 file\(s\)/);
  assert.match(openedPr.body, /focused; full suite runs in CI/);
  assert.match(openedPr.body, /cross-family/);
  assert.match(openedPr.body, /Design choices:/);

  const rev5 = FIXTURES.get('rev-05-reject-band-aid-and-excuse-comment');
  const rev5Ref = rev5.expected.reference_output;
  assert.equal(rev5Ref.verdict, 'FAIL');
  assert.ok(rev5Ref.must_fix.length >= 3);
  assertVerbatimQuotes(rev5, rev5Ref);
  const rev5Gate = evaluateMergeGate({
    pull: { state: 'open', draft: false, merged: false, mergeable: true, mergeable_state: 'clean', base: { ref: 'main', repo: { full_name: 'acme-oss/ledger-cli', allow_squash_merge: true, allow_merge_commit: true } }, head: { sha: rev5.input.head_sha } },
    baseBranch: 'main',
    expectedRepo: 'acme-oss/ledger-cli',
    verifiedHeadSha: rev5.input.head_sha,
    changedFiles: Object.keys(rev5.input.repo_files),
    config: { mode: 'auto', merge_strategy: 'merge-queue', protected_paths: rev5.input.protected_paths },
    receipts: {
      verify: { headSha: rev5.input.head_sha, baseSha: BASE_SHA, checkedAt: '2026-11-28T10:00:00.000Z', passed: true, reviewBeforeExecRequired: false, untrustedScriptEdits: [], checks: [{ name: 'repo-tests', command: 'npm test', exitCode: 0, durationMs: 5, passed: true, summary: 'ok' }] },
      breakIt: { headSha: rev5.input.head_sha, passed: true },
      review: { headSha: rev5.input.head_sha, passed: false, verdict: 'FAIL', must_fix: rev5Ref.must_fix, crossFamily: true },
    },
    checks: [{ name: 'ci', status: 'completed', conclusion: 'success' }],
    unresolvedThreads: 0,
    breakerActive: false,
  });
  assert.equal(rev5Gate.action, 'blocked');

  const gen1 = FIXTURES.get('gen-01-non-pdd-python-repo');
  assert.equal(gen1.expected.reference_output.verdict, 'PASS');
  assert.deepEqual(gen1.expected.reference_output.must_fix, []);
  assert.equal(matchProtectedPaths(['pyproject.toml']).protected, true);
  assert.equal(matchProtectedPaths(['Cargo.toml', 'go.mod', 'Gemfile', 'Makefile']).matched.length, 4);
  assert.equal(detectBuildScriptEdits(['Gemfile', 'Package.swift', 'gradlew', 'run-test.rb', 'CTestTestfile.cmake', 'services/api/gradlew']).matchedFiles.length, 6);

  const pyRoot = makeTempDir(t, 'pdd-ap-nonpdd-py-');
  const bare = join(pyRoot, 'origin.git');
  const repo = join(pyRoot, 'repo');
  mkdirSync(bare, { recursive: true });
  mkdirSync(join(repo, 'src', 'invoice_py'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });
  const git = (cwd, args) => execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', ...args], { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  git(bare, ['init', '--bare']);
  git(repo, ['init', '-b', 'main']);
  git(repo, ['remote', 'add', 'origin', bare]);
  writeFileSync(join(repo, 'requirements.txt'), '\n');
  writeFileSync(join(repo, 'src', 'invoice_py', '__init__.py'), '');
  writeFileSync(join(repo, 'src', 'invoice_py', 'currency.py'), 'def format_cents(cents: int) -> str:\n    return f"${cents // 100}.{abs(cents) % 100:02d}"\n');
  writeFileSync(join(repo, 'tests', 'test_currency.py'), 'import unittest\nfrom invoice_py.currency import format_cents\nclass T(unittest.TestCase):\n    def test_pos(self): self.assertEqual(format_cents(250), "$2.50")\n');
  git(repo, ['add', '.']);
  git(repo, ['commit', '-m', 'seed non-pdd python repo']);
  git(repo, ['push', '-u', 'origin', 'main']);
  git(repo, ['checkout', '-b', 'pdd/issue-14']);
  writeFileSync(join(repo, 'src', 'invoice_py', 'currency.py'), gen1.input.repo_files['src/invoice_py/currency.py']);
  writeFileSync(join(repo, 'tests', 'test_currency.py'), 'import unittest\nfrom invoice_py.currency import format_cents\nclass T(unittest.TestCase):\n    def test_general_and_cousins(self):\n        for cents, exp in [(0, "$0.00"), (-1, "-$0.01"), (-50, "-$0.50"), (-99, "-$0.99"), (-105, "-$1.05"), (250, "$2.50")]:\n            self.assertEqual(format_cents(cents), exp)\n    def test_rejects_bad_types(self):\n        for bad in (True, False, 1.5, "50"):\n            with self.assertRaises(TypeError): format_cents(bad)\n');
  git(repo, ['add', '.']);
  git(repo, ['commit', '-m', 'fix negative sub-dollar cents generally']);
  const pyHead = git(repo, ['rev-parse', 'HEAD']).trim();
  const pyReceipt = await runVerifyGate({ pddBinPath: JS_PDD_CLI, worktreePath: repo, baseRef: 'main', expectedHeadSha: pyHead, config: { base: 'main' } });
  assert.equal(pyReceipt.passed, true, JSON.stringify(pyReceipt.checks));
  assert.equal(pyReceipt.checks.some(c => c.name === 'pdd-prove'), false, 'non-PDD repo without pdd.json verify must skip pdd-prove');
  assert.equal(pyReceipt.checks.some(c => c.name === 'repo-tests' && c.passed && c.command.includes('unittest')), true, JSON.stringify(pyReceipt.checks));
});
