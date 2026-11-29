import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { productNext, productStart, productStatus, runProduct } from '../src/product.mjs';

test('3484: pdd product status, next, and start recover closed-unbuilt slice issues without deadlocking or duplicating issues', async t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-product-closed-unbuilt-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  mkdirSync(join(cwd, 'product'), { recursive: true });
  mkdirSync(join(cwd, 'contracts'), { recursive: true });

  writeFileSync(join(cwd, 'contracts', 'world.md'), '# World\n');
  writeFileSync(join(cwd, 'product', 'map.md'), [
    '# Pocket: map',
    '',
    'Size: medium',
    '',
    '## Parts',
    '| Part | Folder | What it is |',
    '| --- | --- | --- |',
    '| hub | prompts/hub | Hub service |',
    '| node | prompts/node | Edge node |',
    '| phone | prompts/phone | Mobile client |',
    '',
    '## Stories',
    '| Id | Part | Story | Tag |',
    '| --- | --- | --- | --- |',
    '| H01 | hub | Hub registers devices. | CORE |',
    '| H02 | hub | Hub relays events. | CORE |',
    '| N01 | node | Node pairs with hub. | CORE |',
    '| N02 | node | Node streams status. | CORE |',
    '| N03 | node | Node caches offline queue. | CORE |',
    '| P01 | phone | Phone lists paired nodes. | CORE |',
    '| P02 | phone | Phone triggers node action. | CORE |',
    '',
    '## Journeys',
    '| Id | Journey | Stories |',
    '| --- | --- | --- |',
    '| J1 | Pair and trigger action end to end. | H01, N01, P01, P02 |',
    '',
    '## Questions',
    '| Id | Question | Recommendation | Example | Answer |',
    '| --- | --- | --- | --- | --- |',
  ].join('\n'));

  writeFileSync(join(cwd, 'product', 'plan.md'), [
    '# Pocket: plan',
    '',
    '## Boundaries',
    '| From | To | What crosses | Contract |',
    '| --- | --- | --- | --- |',
    '| phone | hub | register, relay | contracts/world.md |',
    '| node | hub | pair, status | contracts/world.md |',
    '',
    '## Runs',
    '| Run | Part | Slice | Stories | Needs |',
    '| --- | --- | --- | --- | --- |',
    '| hub-1 | hub | 1 | H01, H02 | - |',
    '| node-1 | node | 1 | N01, N02, N03 | - |',
    '| phone-1 | phone | 1 | P01, P02 | - |',
    '| journeys | all | 1 | J1 | hub-1, node-1, phone-1 |',
  ].join('\n'));

  const state = {
    productState: null,
    clock: 1000,
    reopened: [],
    created: [],
    starts: [],
    prs: [],
    events: {},
    savedStories: [],
    issues: [
      { number: 3, state: 'CLOSED', author_association: 'OWNER', user: { login: 'owner' }, created_at: '2026-11-16T01:00:00Z', body: '<!-- pdd-product: run=hub-1 -->' },
      { number: 4, state: 'CLOSED', author_association: 'OWNER', user: { login: 'owner' }, created_at: '2026-11-16T01:01:00Z', body: '<!-- pdd-product: run=node-1 -->' },
    ],
  };

  const ports = {
    env: { HOME: process.env.HOME, PATH: process.env.PATH },
    lockProductState: async () => ({ handle: 'lock-1' }),
    unlockProductState: async () => ({}),
    readProductState: async () => ({ json: state.productState }),
    writeProductState: async ({ json }) => { state.productState = json; return {}; },
    now: async () => ({ milliseconds: (state.clock += 1000) }),
    resolveRepository: async () => ({ repository: 'acme/pocket', defaultBranch: 'main' }),
    planOnBase: async () => true,
    listRuns: async () => [],
    storyEvidence: async () => [],
    savedStoryEvidence: async () => ({ stories: state.savedStories, warnings: [] }),
    issuePage: async ({ page, perPage }) => ({
      items: state.issues.slice((page - 1) * perPage, page * perPage),
      total_count: state.issues.length,
      incomplete_results: false,
    }),
    issueByNumber: async ({ number }) => state.issues.find(i => i.number === number) ?? { status: 404, message: 'Not Found' },
    timelinePage: async ({ issue }) => state.events[issue] ?? [],
    pullRequest: async ({ number }) => state.prs.find(p => p.number === number),
    currentActor: async () => ({ login: 'owner' }),
    openBaseSource: async () => ({ root: cwd, handle: null }),
    closeBaseSource: async () => ({}),
    reopenIssue: async ({ number }) => {
      state.reopened.push(number);
      const found = state.issues.find(i => i.number === number);
      if (found) found.state = 'OPEN';
      return {};
    },
    createIssue: async payload => {
      const nextNum = 10 + state.created.length;
      state.created.push(payload);
      state.issues.push({ number: nextNum, state: 'OPEN', author_association: 'OWNER', user: { login: 'owner' }, created_at: '2026-11-16T02:00:00Z', body: payload.body });
      return { url: `https://github.com/acme/pocket/issues/${nextNum}` };
    },
    startRun: async args => {
      state.starts.push(args);
      return { exitCode: 0, message: `Started feature #${args.issue}.` };
    },
  };

  // 1) Status reports closed-unbuilt issues honestly and includes them in Can start now!
  const statusObj = await productStatus({ cwd }, ports);
  assert.deepEqual(
    statusObj.runs.map(r => [r.run, r.state, r.issue]),
    [
      ['hub-1', 'issue closed (0 of 2 pass)', 3],
      ['node-1', 'issue closed (0 of 3 pass)', 4],
      ['phone-1', 'planned', null],
      ['journeys', 'planned', null],
    ],
  );
  assert.deepEqual(statusObj.ready, ['hub-1', 'node-1', 'phone-1']);

  const cliStatus = await runProduct({ command: 'status', cwd }, ports);
  assert.equal(cliStatus.exitCode, 0);
  assert.match(cliStatus.message, /hub-1: issue closed \(0 of 2 pass\) · issue #3/);
  assert.match(cliStatus.message, /node-1: issue closed \(0 of 3 pass\) · issue #4/);
  assert.match(cliStatus.message, /Can start now: hub-1, node-1, phone-1\./);

  // 2) Next offers hub-1, node-1, phone-1 and keeps journeys waiting on all three.
  const nextObj = await productNext({ cwd }, ports);
  assert.deepEqual(nextObj.ready, ['hub-1', 'node-1', 'phone-1']);
  assert.deepEqual(nextObj.waiting, [{ run: 'journeys', needs: ['hub-1', 'node-1', 'phone-1'] }]);

  // 3) Partial saved pass (1 of 2 on hub-1) still reports `issue closed (1 of 2 pass)` and stays startable.
  state.savedStories = [{ story: 'H01-register.md', pass: true, current: true, at: 5000 }];
  const partialStatus = await runProduct({ command: 'status', cwd }, ports);
  assert.match(partialStatus.message, /hub-1: issue closed \(1 of 2 pass\) · issue #3/);

  // 4) Starting hub-1 reopens existing issue #3 on GitHub without creating a duplicate issue!
  const startedHub = await productStart({ cwd, run: 'hub-1', agent: 'codex' }, ports);
  assert.equal(startedHub.exitCode, 0, startedHub.message);
  assert.equal(startedHub.issue, 3);
  assert.equal(startedHub.created, false);
  assert.equal(startedHub.started, true);
  assert.deepEqual(state.reopened, [3]);
  assert.equal(state.created.length, 0, 'reopens #3 instead of creating a duplicate issue');
  assert.equal(state.starts.length, 1);
  assert.equal(state.starts[0].issue, 3);

  // 5) Now #3 is OPEN on GitHub, so status reports `issue ready · issue #3` while node-1 remains `issue closed (0 of 3 pass)`.
  const afterReopen = await runProduct({ command: 'status', cwd }, ports);
  assert.match(afterReopen.message, /hub-1: issue ready · issue #3/);
  assert.match(afterReopen.message, /node-1: issue closed \(0 of 3 pass\) · issue #4/);
  assert.match(afterReopen.message, /Can start now: node-1, phone-1\./);

  // 6) When hub-1 merges its code PR and #3 closes again, status reports `merged` (never `issue closed` or reopened).
  state.issues.find(i => i.number === 3).state = 'CLOSED';
  state.events[3] = [{ event: 'cross-referenced', source: { issue: { pull_request: { html_url: 'https://github.com/acme/pocket/pull/55' } } } }];
  state.prs.push({
    number: 55,
    url: 'https://github.com/acme/pocket/pull/55',
    state: 'MERGED',
    isDraft: false,
    isCrossRepository: false,
    headRefName: 'feat/hub-1',
    updatedAt: '2026-11-16T03:00:00Z',
    body: '<!-- pdd-product: run=hub-1 -->\n<!-- pdd-workflow:run-hub:code -->',
  });
  const afterMerge = await runProduct({ command: 'status', cwd }, ports);
  assert.match(afterMerge.message, /hub-1: merged · issue #3/);
  assert.match(afterMerge.message, /Can start now: node-1, phone-1\./);
});

test('3484: productStatus and productStart never reopen closed slices with merged PRs or planned Story files on cold local test caches', async t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-product-cold-cache-3484-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  mkdirSync(join(cwd, 'product'), { recursive: true });
  mkdirSync(join(cwd, 'user_stories', 'single'), { recursive: true });

  writeFileSync(join(cwd, 'product', 'map.md'), `# Demo: map
Sentence: "Demo slices"
Size: medium (4 CORE Stories, 3 parts)

## Parts
| Part | Folder | What it is |
| --- | --- | --- |
| unbuilt | prompts/unbuilt | Unbuilt slice |
| single | prompts/single | Autopilot single-PR slice with cold cache |
| prmerged | prompts/prmerged | Closed slice with merged non-code PR |

## Stories
| Id | Part | Story | Tag |
| --- | --- | --- | --- |
| U01 | unbuilt | As an operator, I want U01, so that unbuilt works. | CORE |
| S01 | single | As an operator, I want S01, so that single works. | CORE |
| S02 | single | As an operator, I want S02, so that single syncs. | CORE |
| M01 | prmerged | As an operator, I want M01, so that merged PR displays. | CORE |

## Journeys
| Id | Journey | Stories |
| --- | --- | --- |

## Questions
| Id | Question | Recommendation | Example | Answer |
| --- | --- | --- | --- | --- |
`);

  writeFileSync(join(cwd, 'product', 'plan.md'), `# Demo: plan

## Boundaries
| From | To | What crosses | Contract |
| --- | --- | --- | --- |
| unbuilt | single | events | contracts/unbuilt-single.md |

## Runs
| Run | Part | Slice | Stories | Needs |
| --- | --- | --- | --- | --- |
| unbuilt-1 | unbuilt | 1 | U01 | - |
| single-1 | single | 1 | S01, S02 | - |
| prmerged-1 | prmerged | 1 | M01 | - |
`);

  // Planned Story files for single-1 already exist on cwd (merged via Autopilot single-PR flow),
  // while local savedStoryEvidence cache is cold (0 of 2 pass, notRun === 2)!
  writeFileSync(join(cwd, 'user_stories', 'single', 'S01-login.md'), '# S01\n');
  writeFileSync(join(cwd, 'user_stories', 'single', 'S02-sync.md'), '# S02\n');

  const reopened = [];
  const starts = [];
  const state = {
    productState: null,
    issues: [
      { number: 11, state: 'CLOSED', author_association: 'OWNER', user: { login: 'owner' }, created_at: '2026-11-17T01:00:00Z', body: '<!-- pdd-product: run=unbuilt-1 -->' },
      { number: 12, state: 'CLOSED', author_association: 'OWNER', user: { login: 'owner' }, created_at: '2026-11-17T01:01:00Z', body: '<!-- pdd-product: run=single-1 -->' },
      { number: 13, state: 'CLOSED', author_association: 'OWNER', user: { login: 'owner' }, created_at: '2026-11-17T01:02:00Z', body: '<!-- pdd-product: run=prmerged-1 -->' },
    ],
    events: {
      11: [],
      12: [],
      13: [{ event: 'cross-referenced', source: { issue: { pull_request: { html_url: 'https://github.com/acme/demo/pull/77' } } } }],
    },
    prs: [
      {
        number: 77,
        url: 'https://github.com/acme/demo/pull/77',
        state: 'MERGED',
        isDraft: false,
        isCrossRepository: false,
        headRefName: 'feat/prmerged-1',
        updatedAt: '2026-11-17T02:00:00Z',
        body: '<!-- pdd-product: run=prmerged-1 -->\nMerged without :code workflow marker.',
      },
    ],
  };

  const ports = {
    env: { HOME: process.env.HOME, PATH: process.env.PATH },
    lockProductState: async () => ({ handle: 'lock-demo' }),
    unlockProductState: async () => ({}),
    readProductState: async () => ({ json: state.productState }),
    writeProductState: async ({ json }) => { state.productState = json; return {}; },
    now: async () => ({ milliseconds: 2000 }),
    listRuns: async () => [],
    resolveRepository: async () => ({ repository: 'acme/demo', defaultBranch: 'main' }),
    planOnBase: async () => true,
    savedStoryEvidence: async () => ({ stories: [], warnings: [] }), // Cold local cache: notRun === total!
    issuePage: async ({ page }) => ({ items: page === 1 ? state.issues : [], total_count: state.issues.length, incomplete_results: false }),
    issueByNumber: async ({ number }) => state.issues.find(i => i.number === number) ?? { status: 404, message: 'Not Found' },
    timelinePage: async ({ issue }) => state.events[issue] ?? [],
    pullRequest: async ({ number }) => state.prs.find(p => p.number === number),
    currentActor: async () => ({ login: 'owner' }),
    openBaseSource: async () => ({ root: cwd, handle: null }),
    closeBaseSource: async () => ({}),
    reopenIssue: async ({ number }) => { reopened.push(number); return {}; },
    startRun: async args => { starts.push(args); return { exitCode: 0, message: `Started #${args.issue}.` }; },
  };

  const status = await productStatus({ cwd }, ports);
  assert.deepEqual(
    status.runs.map(r => [r.run, r.state, r.issue]),
    [
      ['unbuilt-1', 'issue closed (0 of 1 pass)', 11],
      ['single-1', 'issue ready', 12],
      ['prmerged-1', 'PR #77 (merged)', 13],
    ],
  );
  assert.deepEqual(status.ready, ['unbuilt-1'], 'ONLY unbuilt-1 (0 Story files, 0 merged PRs) is ready/closedUnbuilt');
  const next = await productNext({ cwd }, ports);
  assert.deepEqual(next.ready, ['unbuilt-1']);

  // Starting single-1 (cold cache, Story files exist) must NOT reopen #12!
  await productStart({ cwd, run: 'single-1', noRun: true }, ports);
  assert.deepEqual(reopened, [], 'closed slice with existing Story files is NOT reopened');

  // Starting prmerged-1 (MERGED PR in detail.prs without :code marker) must NOT reopen #13!
  await productStart({ cwd, run: 'prmerged-1', noRun: true }, ports);
  assert.deepEqual(reopened, [], 'closed slice with MERGED PR is NOT reopened');

  // Starting unbuilt-1 (0 Story files, 0 merged PRs) DOES reopen #11!
  await productStart({ cwd, run: 'unbuilt-1', noRun: true }, ports);
  assert.deepEqual(reopened, [11]);

  // Terminal local workflow records (cancelled or failed) must NOT shadow closedUnbuilt or block recovery!
  for (const terminalState of ['cancelled', 'failed']) {
    const termPorts = {
      ...ports,
      listRuns: async () => [{ id: `r-${terminalState}`, workflow: 'feature', issue: 11, run: 'unbuilt-1', state: terminalState, baseBranch: 'main' }],
    };
    const termStatus = await productStatus({ cwd }, termPorts);
    assert.deepEqual(
      termStatus.runs.find(r => r.run === 'unbuilt-1'),
      { run: 'unbuilt-1', issue: 11, state: 'issue closed (0 of 1 pass)', prs: [], fromPr: null },
      `terminal local state ${terminalState} still surfaces issue closed (0 of 1 pass)`,
    );
    assert.deepEqual(termStatus.ready, ['unbuilt-1']);
  }

  // Story files committed only on git baseBranch (main) when absent from cwd working tree still prevent false reopen via git ls-tree!
  const { execFileSync } = await import('node:child_process');
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd });
  execFileSync('git', ['config', 'user.email', 'test@example.com'], { cwd });
  execFileSync('git', ['add', '.'], { cwd });
  execFileSync('git', ['commit', '-qm', 'base stories on main'], { cwd });
  execFileSync('git', ['checkout', '-qb', 'clean-wt'], { cwd });
  rmSync(join(cwd, 'user_stories'), { recursive: true, force: true });
  reopened.length = 0;
  const gitBranchStatus = await productStatus({ cwd }, ports);
  assert.equal(gitBranchStatus.runs.find(r => r.run === 'single-1')?.state, 'issue ready', 'git ls-tree on main detects planned Story files even when absent from cwd');
  await productStart({ cwd, run: 'single-1', noRun: true }, ports);
  assert.deepEqual(reopened, [], 'closed slice with Story files on main branch is NOT reopened');
});
