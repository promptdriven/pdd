import '../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  analyzeIssueCompletionScope,
  buildPrMetadata,
  evaluateIssueCompletion,
  neutralizeClosingKeywords,
  readLedger,
  runAutopilotCommand,
} from '../../src/autopilot/cli-and-ledger.mjs';
import { checkPostMergeHealth } from '../../src/autopilot/post-merge-breaker.mjs';

const HEAD_SHA = 'a1b2c3d4e5f6a1b2c3d4e5f6a1b2c3d4e5f6a1b2';
const BASE_SHA = '0000000000000000000000000000000000000001';

function makeTempDir(t, prefix = 'pdd-ap-mp-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function makeFakeGit(headSha = HEAD_SHA) {
  return args => {
    if (args[0] === 'remote' && args[1] === 'get-url') return 'https://github.com/acme-oss/ledger-cli.git\n';
    if (args[0] === 'show') { const e = new Error('not found'); e.notFound = true; throw e; }
    if (args[0] === 'ls-files') return 'src/app.mjs\ntest/app.test.mjs\n';
    if (args[0] === 'rev-parse') return `${headSha}\n`;
    if (args[0] === 'diff' && args[1] === '--numstat') return '12\t3\tsrc/app.mjs\n';
    if (args[0] === 'diff') return 'src/app.mjs\n';
    if (args[0] === 'status') return '';
    return '';
  };
}

function makeMockGh(issues) {
  const commentsByIssue = {};
  const timeline = [];
  let nextCommentId = 500;
  let nextEventId = 600;
  const ghApi = async ({ method = 'GET', path, body }) => {
    const clean = String(path ?? '').replace(/^\/+/, '');
    if (method === 'GET' && clean.includes('/collaborators/')) return { permission: 'maintain', user: { login: 'maya-maint' } };
    if (method === 'GET' && clean.includes('/issues?state=open')) return issues;
    const one = /^repos\/[^/]+\/[^/]+\/issues\/(\d+)$/.exec(clean);
    if (one && method === 'GET') return issues.find(i => i.number === Number(one[1])) ?? null;
    const cmts = /^repos\/[^/]+\/[^/]+\/issues\/(\d+)\/comments/.exec(clean);
    if (cmts) {
      const n = Number(cmts[1]);
      if (method === 'GET') return commentsByIssue[n] ?? [];
      if (method === 'POST') {
        const c = { id: nextCommentId++, body: body?.body ?? '', user: { login: 'maya-maint' }, created_at: '2026-12-02T10:00:00.000Z', updated_at: '2026-12-02T10:00:00.000Z' };
        commentsByIssue[n] = [...(commentsByIssue[n] ?? []), c];
        return c;
      }
    }
    if (method === 'PATCH' && clean.includes('/issues/comments/')) return { id: 500, body: body?.body ?? '' };
    if (method === 'POST' && clean.includes('/labels')) {
      timeline.push({ id: nextEventId++, event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'maya-maint' }, created_at: '2026-12-02T10:00:00.000Z' });
      return [{ name: 'pdd:working' }];
    }
    if (method === 'GET' && clean.includes('/timeline')) return timeline;
    return {};
  };
  const ghGraphql = async ({ query }) => {
    if (String(query).includes('blockedBy')) return { data: { repository: { issue: { blockedBy: { nodes: [], pageInfo: { hasNextPage: false } } } } } };
    return { data: {} };
  };
  return { ghApi, ghGraphql, commentsByIssue };
}

test('analyzeIssueCompletionScope parses multi-phase headers, checklists, tables, and ignores fenced code, comments, and casual prose', () => {
  const multiBody = [
    '## Overview',
    'Deliver staged rollout across three phases.',
    '',
    '### phase 1: Core parser',
    '- [x] Add deterministic parser',
    '- [ ] Export helper for unit tests',
    '',
    '### PHASE 2 — Runtime guard',
    '* [ ] Block premature Closes #N',
    '  + [ ] List remaining phases in PR body',
    '',
    '#### Phase 3 (Docs & rollout) ####',
    '1. [ ] Update playbook guidance',
    '2. [X] Verify existing fixtures stay green',
    '- [ ]   ',
  ].join('\r\n');

  const multi = analyzeIssueCompletionScope({ body: multiBody });
  assert.equal(multi.isMultiPhase, true);
  assert.deepEqual(multi.phases.map(p => p.id), ['Phase 1', 'Phase 2', 'Phase 3']);
  assert.deepEqual(multi.phases.map(p => p.key), ['phase:1', 'phase:2', 'phase:3']);
  assert.equal(multi.hasUncheckedChecklist, true);
  assert.deepEqual(multi.uncheckedItems, [
    'Export helper for unit tests',
    'Block premature Closes #N',
    'List remaining phases in PR body',
    'Update playbook guidance',
  ]);
  assert.deepEqual(multi.checkedItems, [
    'Add deterministic parser',
    'Verify existing fixtures stay green',
  ]);

  // Stage, Part, Milestone, Roman numerals, sub-ids, bold lines, checklist phases, and tables
  const variants = [
    ['stage', '## Stage 1: Prepare\n## stage 2: Execute', ['Stage 1', 'Stage 2']],
    ['part', '**Part 1:** Backend API\n**Part 2** Frontend UI', ['Part 1', 'Part 2']],
    ['milestone', 'Milestone 1: Schema\nMilestone 2 - Migration', ['Milestone 1', 'Milestone 2']],
    ['roman', '## Phase I: Discovery\n## Phase II: Rollout\n## phase iii: Cleanup', ['Phase I', 'Phase II', 'Phase III']],
    ['sub-id', '## 1. Phase 1a: Parser\n## 2. Phase 1b: Guard', ['Phase 1a', 'Phase 1b']],
    ['table', '| Phase | Scope |\n| --- | --- |\n| Phase 1 | Core |\n| Phase 2 | CLI |', ['Phase 1', 'Phase 2']],
  ];
  for (const [label, body, expectedIds] of variants) {
    const parsed = analyzeIssueCompletionScope(body);
    assert.equal(parsed.isMultiPhase, true, `${label} must detect multi-phase`);
    assert.deepEqual(parsed.phases.map(p => p.id), expectedIds, label);
  }

  // Checked vs unchecked phase deduplication fails closed when any instance is unchecked
  const mixedChecked = analyzeIssueCompletionScope([
    '- [x] Phase 1: Initial pass',
    '- [ ] Phase 1: Initial pass follow-up',
    '- [x] Phase 2: Complete item',
  ].join('\n'));
  assert.equal(mixedChecked.isMultiPhase, true);
  assert.equal(mixedChecked.phases[0].checked, false);
  assert.equal(mixedChecked.phases[1].checked, true);

  // Code fences (backticks, nested 4-backtick, tildes) and HTML comments are ignored, while inline backtick spans do not open fences
  const fenced = [
    'Normal description with inline ```Phase 2``` token.',
    '```markdown',
    '## Phase 1: Fake example',
    '## Phase 2: Fake example',
    '- [ ] Fake checkbox inside backtick fence',
    '```',
    '````md',
    '```',
    '## Stage 1: Nested fake',
    '## Stage 2: Nested fake',
    '```',
    '````',
    '~~~',
    '## Part 1: Fake tilde',
    '## Part 2: Fake tilde',
    '- [ ] Fake tilde checkbox',
    '~~~',
    '<!-- ## Phase 1: Hidden\n## Phase 2: Hidden\n- [ ] Hidden checkbox -->',
    'Inline <!-- ## Milestone 1 --> text',
    '## Real Single Section',
    '- [ ] Real unchecked criterion',
  ].join('\n');
  const fencedParsed = analyzeIssueCompletionScope(fenced);
  assert.equal(fencedParsed.isMultiPhase, false);
  assert.deepEqual(fencedParsed.phases, []);
  assert.deepEqual(fencedParsed.uncheckedItems, ['Real unchecked criterion']);

  // Non-multi-phase cousins (single phase, repeated same phase, numbered bug report, casual prose, Roman prose guard)
  const nonMultiCases = [
    ['numbered-bug', '## 1. Problem\nCrash on null.\n## 2. Steps to reproduce\n1. Open CLI\n2. Run command'],
    ['single-followup', '## Phase 2: Retry backoff\nImplement exponential retry backoff only.'],
    ['duplicate-same-phase', '## Phase 1: Setup\n**Phase 1:** Setup details'],
    ['casual-prose', 'Phase 1 was already completed last week.\n- Part 1 of the log shows a timeout\n## Phase in progress\n## Phase i want to discuss'],
    ['empty', ''],
  ];
  for (const [label, body] of nonMultiCases) {
    const parsed = analyzeIssueCompletionScope(body);
    assert.equal(parsed.isMultiPhase, false, `${label} must NOT trigger multi-phase`);
  }

  // Prototype-pollution & non-string input resilience
  const polluted = Object.create({ body: '## Phase 1: A\n## Phase 2: B\n- [ ] Hack' });
  assert.deepEqual(analyzeIssueCompletionScope(polluted), {
    isMultiPhase: false,
    phases: [],
    uncheckedItems: [],
    checkedItems: [],
    hasUncheckedChecklist: false,
  });
  assert.equal(analyzeIssueCompletionScope(null).isMultiPhase, false);
  assert.equal(analyzeIssueCompletionScope(123).isMultiPhase, false);
});

test('neutralizeClosingKeywords rewrites all GitHub closing variants for target issue without mangling other issues or substrings', () => {
  const input = [
    'Closes #42 and close: #42 and closed #42.',
    'Fixes #42, fix #42, FIXED: #42.',
    'Resolves acme-oss/ledger-cli#42 and resolve https://github.com/acme-oss/ledger-cli/issues/42.',
    'Keep Closes #420, Fixes #21, prefix #42, and Fixes other-org/other-repo#42 untouched.',
  ].join('\n');
  const out = neutralizeClosingKeywords(input, 42, 'acme-oss/ledger-cli');
  assert.doesNotMatch(out, /\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s*:?\s*(?:#42|acme-oss\/ledger-cli#42|https?:\/\/github\.com\/acme-oss\/ledger-cli\/issues\/42)(?!\d)/i);
  assert.match(out, /Part of #42/);
  assert.match(out, /Part of acme-oss\/ledger-cli#42/);
  assert.match(out, /Part of https:\/\/github\.com\/acme-oss\/ledger-cli\/issues\/42/);
  assert.match(out, /Closes #420/);
  assert.match(out, /Fixes #21/);
  assert.match(out, /prefix #42/);
  assert.match(out, /Fixes other-org\/other-repo#42/);
  assert.equal(neutralizeClosingKeywords(null, 42), '');
  assert.equal(neutralizeClosingKeywords('Closes #42', 0), 'Closes #42');
});

test('evaluateIssueCompletion enforces deterministic closure grid across single-phase, checklist, multi-phase, contradictory, and bundled cases', () => {
  const singleIssue = { number: 10, title: 'Fix crash', body: 'Crash when input is empty.' };
  const checklistIssue = { number: 11, title: 'Add flag', body: '## Acceptance\n- [ ] Parse flag\n- [ ] Add unit tests' };
  const multiIssue = {
    number: 20,
    title: 'Multi-phase rollout',
    body: '## Phase 1: Parser\n- [ ] Build parser\n\n## Phase 2: Guard\n- [ ] Add runtime guard\n\n## Phase 3: Docs\n- [ ] Update docs',
  };
  const checkedMultiIssue = {
    number: 25,
    title: 'Already checked phases',
    body: '- [x] Phase 1: Done\n- [x] Phase 2: Done',
  };
  const phase1And10Issue = {
    number: 30,
    title: 'Ten phases',
    body: '## Phase 1: First\n## Phase 10: Tenth',
  };

  const grid = [
    // Single-phase & normal checklist issues close normally unless solver signals partial
    ['single-legacy', singleIssue, [], { closed_issues: [10] }, true, 'complete', [10], []],
    ['single-null-meta', singleIssue, [], null, true, 'complete', [10], []],
    ['checklist-legacy', checklistIssue, [], { closed_issues: [11] }, true, 'complete', [11], []],
    ['checklist-explicit-partial', checklistIssue, [], { closed_issues: [], partial_completion: true, remaining_phases: ['Add unit tests'] }, false, 'solver-partial', [], ['Add unit tests']],
    ['checklist-omitted-primary', checklistIssue, [], { closed_issues: [] }, false, 'solver-partial', [], ['Parse flag', 'Add unit tests']],
    ['checklist-closes-false', checklistIssue, [], { closed_issues: [11], closes_issue: false }, false, 'solver-partial', [], ['Parse flag', 'Add unit tests']],

    // Multi-phase fail-closed without explicit confirmation
    ['multi-unconfirmed-legacy', multiIssue, [], { closed_issues: [20] }, false, 'unconfirmed-multiphase', [], ['Phase 1: Parser', 'Phase 2: Guard', 'Phase 3: Docs']],
    ['multi-unconfirmed-null', multiIssue, [], null, false, 'unconfirmed-multiphase', [], ['Phase 1: Parser', 'Phase 2: Guard', 'Phase 3: Docs']],
    ['multi-only-phase1-completed', multiIssue, [], { closed_issues: [20], completed_phases: ['Phase 1'] }, false, 'unconfirmed-multiphase', [], ['Phase 2: Guard', 'Phase 3: Docs']],
    ['multi-phase10-boundary', phase1And10Issue, [], { closed_issues: [30], completed_phases: ['Phase 10'] }, false, 'unconfirmed-multiphase', [], ['Phase 1: First']],

    // Multi-phase explicit partial & contradictory fail-closed cases
    ['multi-explicit-partial', multiIssue, [], { closed_issues: [], partial_completion: true, remaining_phases: ['Phase 2: Guard', 'Phase 3: Docs'] }, false, 'solver-partial', [], ['Phase 2: Guard', 'Phase 3: Docs']],
    ['multi-contradictory-rem', multiIssue, [], { closed_issues: [20], partial_completion: false, remaining_phases: ['Phase 3: Docs'] }, false, 'solver-partial', [], ['Phase 3: Docs']],
    ['multi-contradictory-flags', multiIssue, [], { closed_issues: [20], partial_completion: true, all_phases_completed: true }, false, 'solver-partial', [], ['Phase 1: Parser', 'Phase 2: Guard', 'Phase 3: Docs']],
    ['multi-contradictory-omitted', multiIssue, [], { closed_issues: [], all_phases_completed: true }, false, 'solver-partial', [], ['Phase 1: Parser', 'Phase 2: Guard', 'Phase 3: Docs']],
    ['multi-string-remaining', multiIssue, [], { closed_issues: [20], remaining_phases: 'Phase 2: Guard' }, false, 'solver-partial', [], ['Phase 2: Guard']],

    // Multi-phase explicit full completion confirmations
    ['multi-confirm-partial-false', multiIssue, [], { closed_issues: [20], partial_completion: false, remaining_phases: [] }, true, 'complete', [20], []],
    ['multi-confirm-all-flag', multiIssue, [], { closed_issues: ['#20'], all_phases_completed: true }, true, 'complete', [20], []],
    ['multi-confirm-empty-rem', multiIssue, [], { closed_issues: [20], remaining_phases: [] }, true, 'complete', [20], []],
    ['multi-confirm-completed-list', multiIssue, [], { closed_issues: [20], completed_phases: ['Phase 1', 'Phase 2', 'Phase 3'] }, true, 'complete', [20], []],
    ['multi-already-checked', checkedMultiIssue, [], { closed_issues: [25] }, true, 'complete', [25], []],

    // Bundled child remains closed when primary multi-phase issue is partial
    ['multi-partial-with-child', multiIssue, [21], { closed_issues: [21], partial_completion: true, remaining_phases: ['Phase 2: Guard'] }, false, 'solver-partial', [21], ['Phase 2: Guard']],
    ['multi-complete-with-child', multiIssue, [21], { closed_issues: [20, 21], partial_completion: false, remaining_phases: [] }, true, 'complete', [20, 21], []],
  ];

  for (const [label, issue, bundledChildren, solveMeta, expCloses, expReason, expClosedIssues, expRemaining] of grid) {
    const res = evaluateIssueCompletion({ issue, issueNumber: issue.number, bundledChildren, solveMeta });
    assert.equal(res.closesPrimary, expCloses, `${label}: closesPrimary`);
    assert.equal(res.partialCompletion, !expCloses, `${label}: partialCompletion`);
    assert.equal(res.reason, expReason, `${label}: reason`);
    assert.deepEqual(res.closedIssues, expClosedIssues, `${label}: closedIssues`);
    assert.deepEqual(res.remainingPhases, expRemaining, `${label}: remainingPhases`);
  }
});

test('buildPrMetadata emits Part of #N, lists remaining phases, neutralizes ANSI/bidi closing keywords, and preserves secrets redaction & bundled children', () => {
  const synthToken = `ghp_${'z'.repeat(36)}`;
  const multiIssue = {
    number: 3731,
    title: 'Support prompt language detection (Fixes #3731)',
    body: '## Phase 1: .gitattributes\n## Phase 2: Linguist grammar\n## Phase 3: Docs',
  };

  // Partial PR: must forbid Closes/Fixes/Resolves #3731 in title & body, list remaining phases, redact secrets, and keep bundled child Closes #3732
  const partial = buildPrMetadata({
    issue: multiIssue,
    mode: 'bug',
    bundledChildren: [3732],
    changedFiles: ['.gitattributes'],
    diffLine: '+2/-0 across 1 file(s)',
    summary: 'Shipped Phase 1 (Closes #3731, Cl\x1b[0moses #3731, Fix\u202ees acme-oss/ledger-cli#3731, Resolves https://github.com/acme-oss/ledger-cli/issues/3731).',
    solveMeta: {
      closed_issues: [3732],
      partial_completion: true,
      remaining_phases: [`Phase 2: Linguist grammar (${synthToken})`, 'Phase 3: Docs'],
      choices: ['Deferred Phase 2 and Phase 3 (Fixes #3731)'],
      not_proved: [],
    },
    repoFullName: 'acme-oss/ledger-cli',
  });
  assert.equal(partial.completion.closesPrimary, false);
  assert.match(partial.title, /^Fix \(Part of #3731\):/);
  assert.doesNotMatch(partial.title, /\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s*:?\s*#3731\b/i);
  assert.doesNotMatch(partial.body, /\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s*:?\s*(?:#3731|acme-oss\/ledger-cli#3731|https?:\/\/github\.com\/acme-oss\/ledger-cli\/issues\/3731)(?!\d)/i);
  assert.match(partial.body, /^Part of #3731$/m);
  assert.match(partial.body, /^Closes #3732$/m);
  assert.match(partial.body, /^- \*\*Remaining phases:\*\* Phase 2: Linguist grammar \(\[redacted\]\); Phase 3: Docs$/m);
  assert.equal(partial.body.includes(synthToken), false);

  // Full completion on multi-phase issue: normal Closes #3731 and normal title
  const full = buildPrMetadata({
    issue: { number: 3731, title: 'Support prompt language detection', body: multiIssue.body },
    mode: 'feature',
    bundledChildren: [],
    changedFiles: ['.gitattributes', 'docs/lang.md'],
    diffLine: '+40/-2 across 2 file(s)',
    summary: 'Completed all three phases.',
    solveMeta: { closed_issues: [3731], partial_completion: false, remaining_phases: [], choices: [], not_proved: [] },
    repoFullName: 'acme-oss/ledger-cli',
  });
  assert.equal(full.completion.closesPrimary, true);
  assert.equal(full.title, 'Feat #3731: Support prompt language detection');
  assert.match(full.body, /^Closes #3731$/m);
  assert.equal(full.body.includes('Remaining phases'), false);
  assert.equal(full.body.includes('Part of #3731'), false);
});

test('runAutopilotCommand tick enforces multi-phase guard end-to-end across stage payloads, PR body, ledger, and post-merge breaker', async t => {
  const dir = makeTempDir(t);
  const stateRoot = makeTempDir(t);

  const runTickCase = async ({ issue, solveJson }) => {
    const gh = makeMockGh([issue]);
    const payloads = {};
    let capturedPr = null;
    const res = await runAutopilotCommand({
      subcommand: 'tick',
      flags: { issue: String(issue.number), provider: 'agy', mode: 'observe', json: true },
      cwd: dir,
      deps: {
        stateRoot,
        gitExec: makeFakeGit(HEAD_SHA),
        ghApi: gh.ghApi,
        ghGraphql: gh.ghGraphql,
        createWorktree: async () => ({ worktreePath: dir, branchName: `pdd/issue-${issue.number}`, baseSha: BASE_SHA }),
        removeWorktree: async () => ({ removed: true }),
        getHeadSha: async () => HEAD_SHA,
        getChangedFiles: async () => ['src/app.mjs'],
        runVerifyGate: async () => ({ headSha: HEAD_SHA, baseSha: BASE_SHA, checkedAt: '2026-12-02T10:00:00.000Z', passed: true, reviewBeforeExecRequired: false, untrustedScriptEdits: [], checks: [{ name: 'repo-tests', command: 'node --test', exitCode: 0, durationMs: 5, passed: true, summary: 'ok' }] }),
        openOrUpdatePr: async info => { capturedPr = info; return { number: 900 + issue.number, url: `https://github.com/acme-oss/ledger-cli/pull/${900 + issue.number}` }; },
        executeMergeGate: async () => ({ action: 'held-observe', executed: false, reason: 'observe-mode-hold', matchedProtectedPaths: [], headSha: HEAD_SHA }),
        runStage: async ({ stage, payload }) => {
          payloads[stage] = payload;
          if (stage === 'classify') return { ok: true, json: { class: 'ready', mode: 'feature', summary: issue.title, touched_files: ['src/app.mjs'], blocked_by: [], bundle_with: null, duplicate_of: null, question: null } };
          if (stage === 'solve') return { ok: true, json: solveJson };
          if (stage === 'break-it') return { ok: true, json: { verdict: 'PASS', matrix: [], findings: [], not_proved: [] } };
          return { ok: true, json: { verdict: 'PASS', summary: 'clean', must_fix: [], advisory: [] } };
        },
      },
    });
    assert.equal(res.exitCode, 0, res.stderr);
    return { res, payloads, capturedPr };
  };

  // Case A: Explicit partial multi-phase issue (Phase 1 remaining, sneaky Fixes #3784 in summary)
  const caseA = await runTickCase({
    issue: {
      number: 3784,
      node_id: 'I_3784',
      title: 'Reset credits & status visibility',
      body: '## Phase 1: accounts status visibility\n- [ ] Show reset-credit counts\n\n## Phase 2: accounts reset CLI\n- [ ] Add reset command',
      labels: [{ name: 'pdd:autopilot' }],
    },
    solveJson: {
      outcome: 'ready-for-verify',
      summary: 'Implemented Phase 2 reset CLI (Fixes #3784).',
      changed_files: ['src/app.mjs'],
      closed_issues: [],
      partial_completion: true,
      remaining_phases: ['Phase 1: accounts status visibility'],
      commands_run: ['node --test'],
      choices: [],
      not_proved: [],
      question: null,
    },
  });
  assert.equal(caseA.payloads.solve.issue.completion_scope.isMultiPhase, true);
  assert.deepEqual(caseA.payloads.review.solve_completion, {
    partial_completion: true,
    remaining_phases: ['Phase 1: accounts status visibility'],
    closes_primary: false,
  });
  assert.match(caseA.capturedPr.title, /^Feat \(Part of #3784\):/);
  assert.match(caseA.capturedPr.body, /^Part of #3784$/m);
  assert.match(caseA.capturedPr.body, /^- \*\*Remaining phases:\*\* Phase 1: accounts status visibility$/m);
  assert.doesNotMatch(caseA.capturedPr.body, /\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s*:?\s*#3784\b/i);
  assert.deepEqual(caseA.res.json.closedIssues, []);
  assert.equal(caseA.res.json.partialCompletion, true);
  assert.deepEqual(caseA.res.json.remainingPhases, ['Phase 1: accounts status visibility']);

  // Post-merge breaker must NOT false-trip when partially-completed issue #3784 remains open after merge
  const health = checkPostMergeHealth({
    baseCiRuns: [],
    recentCommits: [],
    reopenedIssues: [{ number: 3784, state: 'open', updated_at: '2026-12-02T11:00:00.000Z' }],
    watchedMerges: [{ prNumber: caseA.res.json.pr.number, mergeSha: HEAD_SHA, mergedAt: '2026-12-02T10:30:00.000Z', closedIssues: caseA.res.json.closedIssues }],
  });
  assert.equal(health.tripped, false);

  // Case B: Multi-phase issue where solver omits completion confirmation and blindly claims closed_issues: [3731] -> fails closed
  const caseB = await runTickCase({
    issue: {
      number: 3731,
      node_id: 'I_3731',
      title: 'Prompt repo language',
      body: '## Phase 1: .gitattributes\n## Phase 2: Grammar\n## Phase 3: Docs',
      labels: [{ name: 'pdd:autopilot' }],
    },
    solveJson: {
      outcome: 'ready-for-verify',
      summary: 'Added .gitattributes.',
      changed_files: ['src/app.mjs'],
      closed_issues: [3731],
      commands_run: ['node --test'],
      choices: [],
      not_proved: [],
      question: null,
    },
  });
  assert.match(caseB.capturedPr.body, /^Part of #3731$/m);
  assert.doesNotMatch(caseB.capturedPr.body, /\bCloses #3731\b/i);
  assert.match(caseB.capturedPr.body, /^- \*\*Remaining phases:\*\* Phase 1: \.gitattributes; Phase 2: Grammar; Phase 3: Docs$/m);
  assert.deepEqual(caseB.res.json.closedIssues, []);
  assert.equal(caseB.res.json.partialCompletion, true);

  // Case C: Multi-phase issue with explicit full completion -> Closes #3732 normally
  const caseC = await runTickCase({
    issue: {
      number: 3732,
      node_id: 'I_3732',
      title: 'Two-stage update',
      body: '## Stage 1: Core\n- [ ] Build core\n## Stage 2: Tests\n- [ ] Add tests',
      labels: [{ name: 'pdd:autopilot' }],
    },
    solveJson: {
      outcome: 'ready-for-verify',
      summary: 'Completed Stage 1 and Stage 2.',
      changed_files: ['src/app.mjs'],
      closed_issues: [3732],
      partial_completion: false,
      remaining_phases: [],
      commands_run: ['node --test'],
      choices: [],
      not_proved: [],
      question: null,
    },
  });
  assert.equal(caseC.capturedPr.title, 'Feat #3732: Two-stage update');
  assert.match(caseC.capturedPr.body, /^Closes #3732$/m);
  assert.equal(caseC.capturedPr.body.includes('Remaining phases'), false);
  assert.deepEqual(caseC.res.json.closedIssues, [3732]);
  assert.equal(caseC.res.json.partialCompletion, undefined);

  const ledger = readLedger({ stateRoot, repoKey: 'acme-oss/ledger-cli', limit: 10 });
  const rowA = ledger.find(r => r.issue === 3784);
  const rowB = ledger.find(r => r.issue === 3731);
  const rowC = ledger.find(r => r.issue === 3732);
  assert.deepEqual(rowA?.closedIssues, []);
  assert.equal(rowA?.partialCompletion, true);
  assert.deepEqual(rowB?.closedIssues, []);
  assert.equal(rowB?.partialCompletion, true);
  assert.deepEqual(rowC?.closedIssues, [3732]);
  assert.equal(rowC?.partialCompletion, undefined);
});
