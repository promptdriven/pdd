import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { chmodSync, cpSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { productStatus, resolveProductRepository, runProduct } from '../src/product.mjs';
import { createSavedStoryEvidenceReader, runtimePreflightSlice } from '../src/runtime-seam.mjs';

const CLI = new URL('../bin/pdd.mjs', import.meta.url).pathname;
const COFFEE = new URL('../examples/coffee-pickup/', import.meta.url);

function git(cwd, ...args) {
  const res = spawnSync('git', args, { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  assert.equal(res.status, 0, `git ${args.join(' ')} failed: ${res.stderr}`);
  return res.stdout;
}

function initCoffeeRepo(t, remoteUrl = 'https://github.com/example/coffee.git') {
  const cwd = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-3780-')));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  cpSync(COFFEE, cwd, { recursive: true });
  git(cwd, 'init', '-q', '-b', 'main');
  git(cwd, 'config', 'user.name', 'Test');
  git(cwd, 'config', 'user.email', 'test@example.invalid');
  if (remoteUrl) git(cwd, 'remote', 'add', 'origin', remoteUrl);
  git(cwd, 'add', '.');
  git(cwd, 'commit', '-qm', 'initial');
  return cwd;
}

function writeFakeGh(dir, body) {
  const bin = join(dir, 'fake-bin');
  mkdirSync(bin, { recursive: true });
  const ghPath = join(bin, 'gh');
  writeFileSync(ghPath, `#!${process.execPath}\n${body}\n`);
  chmodSync(ghPath, 0o755);
  return bin;
}

test('hanging gh subprocess fails promptly with bounded timeout diagnostic and non-interactive env', async t => {
  const cwd = initCoffeeRepo(t);
  const envLog = join(cwd, 'gh-env.json');
  const bin = writeFakeGh(cwd, `
const fs = require('node:fs');
const args = process.argv.slice(2);
fs.writeFileSync(${JSON.stringify(envLog)}, JSON.stringify({
  GH_PROMPT_DISABLED: process.env.GH_PROMPT_DISABLED ?? null,
  GIT_TERMINAL_PROMPT: process.env.GIT_TERMINAL_PROMPT ?? null,
  args,
}));
setTimeout(() => {}, 30000);
`);

  const prevPath = process.env.PATH;
  process.env.PATH = `${bin}:${prevPath}`;
  t.after(() => { process.env.PATH = prevPath; });

  const t0 = performance.now();
  await assert.rejects(
    resolveProductRepository({ cwd }, { commandTimeoutMs: 250 }),
    err => /timed out/i.test(err.message) && /\bgh\b/i.test(err.message),
  );
  const elapsed = performance.now() - t0;
  assert.ok(elapsed < 2500, `Expected bounded timeout well under 2.5s, took ${Math.round(elapsed)}ms`);

  const observed = JSON.parse(readFileSync(envLog, 'utf8'));
  assert.equal(observed.GH_PROMPT_DISABLED, '1');
  assert.equal(observed.GIT_TERMINAL_PROMPT, '0');
});

test('command-level GitHub budget prevents N-run bound-issue hangs from multiplying per-call timeout', async t => {
  const cwd = initCoffeeRepo(t);
  const bin = writeFakeGh(cwd, `
const args = process.argv.slice(2);
if (args[0] === 'repo' && args[1] === 'view') {
  process.stdout.write(JSON.stringify({ nameWithOwner: 'example/coffee', defaultBranchRef: { name: 'main' }, url: 'https://github.com/example/coffee' }));
} else if (args[0] === 'api' && args[1]?.includes('/issues/')) {
  setTimeout(() => {}, 30000);
} else if (args[0] === 'api' && args[1]?.startsWith('search/issues?')) {
  process.stdout.write(JSON.stringify({ items: [], total_count: 0, incomplete_results: false }));
} else {
  process.stdout.write('[]');
}
`);

  const prevPath = process.env.PATH;
  process.env.PATH = `${bin}:${prevPath}`;
  t.after(() => { process.env.PATH = prevPath; });

  const savedJson = JSON.stringify({
    version: 2,
    repository: 'example/coffee',
    bindings: [
      { run: 'server-1', issue: 81 },
      { run: 'phone-1', issue: 82 },
      { run: 'barista-1', issue: 83 },
      { run: 'journeys', issue: 84 },
    ],
  });

  const t0 = performance.now();
  const out = await runProduct(
    { command: 'status', cwd },
    {
      commandTimeoutMs: 250,
      githubTimeoutMs: 500,
      readProductState: async () => ({ json: savedJson }),
      writeProductState: async () => ({}),
      lockProductState: async () => ({ handle: 'lock' }),
      unlockProductState: async () => ({}),
      savedStoryEvidence: async () => ({ stories: [], warnings: [] }),
    },
  );
  const elapsed = performance.now() - t0;
  assert.ok(elapsed < 2000, `Expected command-level GitHub budget to finish fast, took ${Math.round(elapsed)}ms`);
  assert.ok(out.message.length > 0, 'Must emit non-empty diagnostic or status output');
});

test('N+1 bound issues, timelines, and PR metadata use bounded concurrency while preserving deterministic order', async t => {
  const cwd = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-3780-conc-')));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  mkdirSync(join(cwd, 'product'), { recursive: true });

  const runNames = Array.from({ length: 8 }, (_, i) => `run-${i + 1}`);
  writeFileSync(join(cwd, 'product/map.md'), [
    '# Scale Demo: map',
    'Size: large',
    '',
    '## Parts',
    '| Part | What it is | Folder |',
    '| --- | --- | --- |',
    ...runNames.map((_, i) => `| part${i + 1} | Part ${i + 1} service. | prompts/part${i + 1} |`),
    '',
    '## Stories',
    '| Id | Part | Story | Tag |',
    '| --- | --- | --- | --- |',
    ...runNames.map((_, i) => `| S0${i + 1} | part${i + 1} | Story ${i + 1}. | CORE |`),
    '',
    '## Journeys',
    '| Id | Journey | Stories |',
    '| --- | --- | --- |',
    '| J01 | End to end. | S01 |',
    '',
    '## Questions',
    '| Id | Question | Recommendation | Example | Answer |',
    '| --- | --- | --- | --- | --- |',
    '| Q01 | Done? | Yes | Example | Yes |',
  ].join('\n'));

  writeFileSync(join(cwd, 'product/plan.md'), [
    '# Scale Demo: plan',
    '',
    '## Runs',
    '| Run | Part | Slice | Stories | Needs |',
    '| --- | --- | --- | --- | --- |',
    ...runNames.map((name, i) => `| ${name} | part${i + 1} | 1 | S0${i + 1} | - |`),
    '',
    '## Boundaries',
    '| From | To | What crosses | Contract |',
    '| --- | --- | --- | --- |',
    '| part1 | part2 | `part2.ping` | contracts/world.md |',
  ].join('\n'));

  let active = 0;
  let maxActive = 0;
  const delay = async fn => {
    active++;
    if (active > maxActive) maxActive = active;
    try {
      await new Promise(resolve => setTimeout(resolve, 60));
      return fn();
    } finally {
      active--;
    }
  };

  const bindings = runNames.map((run, i) => ({ run, issue: 100 + i }));
  const ports = {
    resolveRepository: async () => ({ repository: 'example/scale', defaultBranch: 'main' }),
    listRuns: async () => [],
    planOnBase: async () => true,
    openBaseSource: async () => ({ root: cwd, handle: null }),
    savedStoryEvidence: async () => ({ stories: [], warnings: [] }),
    readProductState: async () => ({ json: JSON.stringify({ version: 2, repository: 'example/scale', bindings }) }),
    writeProductState: async () => ({}),
    lockProductState: async () => ({ handle: 'lock' }),
    unlockProductState: async () => ({}),
    now: async () => ({ milliseconds: 100000 }),
    issueByNumber: async ({ number }) => delay(() => {
      const idx = number - 100;
      return {
        number,
        body: `<!-- pdd-product: run=${runNames[idx]} -->`,
        state: 'OPEN',
        author_association: 'MEMBER',
        user: { login: 'member' },
        created_at: '2026-10-01T00:00:00Z',
      };
    }),
    timelinePage: async ({ issue }) => delay(() => {
      const idx = issue - 100;
      return [
        { event: 'cross-referenced', source: { issue: { pull_request: { html_url: `https://github.com/example/scale/pull/${200 + idx * 2}` } } } },
        { event: 'cross-referenced', source: { issue: { pull_request: { html_url: `https://github.com/example/scale/pull/${201 + idx * 2}` } } } },
      ];
    }),
    pullRequest: async ({ number }) => delay(() => {
      const idx = Math.floor((number - 200) / 2);
      const run = runNames[idx];
      return {
        number,
        url: `https://github.com/example/scale/pull/${number}`,
        body: `<!-- pdd-product: run=${run} -->`,
        state: 'OPEN',
        isDraft: false,
        updatedAt: '2026-10-02T00:00:00Z',
        headRefName: `branch-${number}`,
        isCrossRepository: false,
        headRepository: { name: 'scale' },
        headRepositoryOwner: { login: 'example' },
      };
    }),
  };

  // Sequential 32 calls * 60ms = 1920ms; bounded concurrency (<=6) should finish well under 1000ms.
  const t0 = performance.now();
  const status = await productStatus({ cwd }, ports);
  const elapsed = performance.now() - t0;

  assert.ok(maxActive >= 2, `Expected concurrent GitHub reads (maxActive >= 2), got ${maxActive}`);
  assert.ok(maxActive <= 6, `Expected bounded concurrency (<= 6), got ${maxActive}`);
  assert.ok(elapsed < 1100, `Expected concurrent reads to beat sequential 1.92s, took ${Math.round(elapsed)}ms`);
  assert.deepEqual(status.runs.map(r => r.run), runNames);
  for (let i = 0; i < runNames.length; i++) {
    assert.deepEqual(status.runs[i].prs, [200 + i * 2, 201 + i * 2]);
  }
});

test('default savedStoryEvidence fast-filters foreign batches, avoids O(batches*stories) capture storm, and preserves stale detection on edits', async t => {
  const cwd = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-3780-saved-')));
  const stateDir = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-3780-state-')));
  t.after(() => {
    rmSync(cwd, { recursive: true, force: true });
    rmSync(stateDir, { recursive: true, force: true });
  });

  // Build a multi-part repo with 8 Stories and 4 scenarios per Story (32 scenarios total).
  const storyIds = ['S01', 'S02', 'S03', 'S04', 'S05', 'S06', 'S07', 'S08'];
  for (const id of storyIds) {
    mkdirSync(join(cwd, 'prompts'), { recursive: true });
    mkdirSync(join(cwd, 'user_stories'), { recursive: true });
    mkdirSync(join(cwd, 'tests/runtime'), { recursive: true });
    writeFileSync(join(cwd, `prompts/${id.toLowerCase()}.prompt.md`), [
      `# ${id} service`,
      '',
      `Handle ${id} operation deterministically.`,
      '',
      '## Dependencies',
      'None.',
      '',
      '<details><summary>Runtime interface</summary>',
      '',
      '```json',
      JSON.stringify({
        entries: [{
          operation: 'ping',
          input_schema: { type: 'object', properties: { n: { type: 'integer' } }, required: ['n'], additionalProperties: false },
          result_schema: { type: 'object', properties: { ok: { type: 'boolean' } }, required: ['ok'], additionalProperties: false },
        }],
        calls: [],
        resources: [],
        limits: { max_steps: 20, max_model_calls: 5 },
      }, null, 2),
      '```',
      '</details>',
    ].join('\n'));
    writeFileSync(join(cwd, `user_stories/${id}-story.md`), [
      `# ${id} story`,
      '',
      '## Acceptance Criteria',
      `- Ping returns ok.`,
    ].join('\n'));
    for (let k = 1; k <= 4; k++) {
      writeFileSync(join(cwd, `tests/runtime/${id}-story.case${k}.json`), JSON.stringify({
        schema_version: 'prompt-runtime.program-scenario.v1',
        story_path: `user_stories/${id}-story.md`,
        entry_path: `prompts/${id.toLowerCase()}.prompt.md`,
        criteria: [{ id: `${id}_AC1`, text: 'Ping returns ok.' }],
        steps: [{
          step_id: `step_${k}`,
          entry_path: `prompts/${id.toLowerCase()}.prompt.md`,
          operation: 'ping',
          input: { n: k },
          checks: [{ criterion_id: `${id}_AC1`, target: 'result', path: '/ok', op: 'equals', value: true }],
        }],
      }, null, 2));
    }
  }
  git(cwd, 'init', '-q', '-b', 'main');
  git(cwd, 'config', 'user.name', 'Test');
  git(cwd, 'config', 'user.email', 'test@example.invalid');
  git(cwd, 'add', '.');
  git(cwd, 'commit', '-qm', 'stories');

  const { findTests, captureSource } = runtimePreflightSlice();
  const found = findTests({ root: cwd });
  const allTests = found.tests.map(item => (typeof item === 'string' ? item : item.path));
  const cap = captureSource(cwd, { tests: allTests, appMap: null });
  assert.equal(cap.stories.length, 8);

  const batchesDir = join(stateDir, 'batches');
  mkdirSync(batchesDir, { recursive: true });

  // 1) 40 foreign batches (including a large one with "root" placed past 2 KiB head).
  for (let i = 0; i < 40; i++) {
    const id = `20261101-0100${String(i).padStart(2, '0')}-frg${i.toString(36)}`;
    const dir = join(batchesDir, id);
    mkdirSync(dir, { recursive: true });
    const obj = i === 0
      ? { version: 1, batch: id, pad: 'x'.repeat(3000), root: '/some/other/repo', intent: 'check', rows: [] }
      : { version: 1, batch: id, origin: 'https://promptdriven.ai', root: `/foreign/repo-${i}`, intent: 'check', pad: 'y'.repeat(10000), rows: [] };
    writeFileSync(join(dir, 'batch.json'), JSON.stringify(obj));
  }

  // 2) 10 matching unsent batches (with valid contract_snapshots, zero request_ids).
  const subsets = [
    tests => [tests[0]],
    tests => [tests[1]],
    tests => [tests[2]],
    tests => [tests[3]],
    tests => [tests[0], tests[1]],
    tests => [tests[0], tests[2]],
    tests => [tests[1], tests[2]],
    tests => [tests[1], tests[3]],
    tests => [tests[0], tests[1], tests[2]],
    tests => [tests[0], tests[2], tests[3]],
    tests => [tests[1], tests[2], tests[3]],
    tests => tests,
  ];
  for (let i = 0; i < 10; i++) {
    const id = `20261110-0100${String(i).padStart(2, '0')}-uns${i.toString(36)}`;
    const dir = join(batchesDir, id);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, 'batch.json'), JSON.stringify({
      version: 1,
      batch: id,
      origin: 'https://promptdriven.ai',
      root: cwd,
      intent: 'check',
      source_sha256: cap.sha256,
      created_at: '2026-11-10T01:00:00Z',
      rows: cap.stories.flatMap(st => subsets[i](st.tests).map(testPath => ({
        test: testPath, story: st.story_path, request_ids: [], criteria_total: 1, criterion_texts: { AC1: 'ok' },
      }))),
      contract_snapshots: cap.stories.map(st => ({ ...st, tests: subsets[i](st.tests) })),
    }));
  }

  // 3) 12 matching completed batches with valid contract_snapshots & real passing receipts (12 distinct subsets).
  let seq = 0;
  for (let b = 0; b < 12; b++) {
    const id = `20261120-0100${String(b).padStart(2, '0')}-ok${b.toString(36).padStart(2, '0')}`;
    const dir = join(batchesDir, id);
    mkdirSync(dir, { recursive: true });
    const rows = [];
    const snapshots = [];
    for (const st of cap.stories) {
      const storyId = st.story_path.slice('user_stories/'.length, 'user_stories/'.length + 3);
      const chosen = subsets[b](st.tests);
      for (const testPath of chosen) {
        const reqId = `11111111-1111-4111-8111-${String(++seq).padStart(12, '0')}`;
        const cid = `${storyId}_AC1`;
        rows.push({
          test: testPath,
          story: st.story_path,
          request_ids: [reqId],
          state: 'passed',
          ended_at: 1700000000000 + b * 1000,
          criteria_total: 1,
          criterion_texts: { [cid]: 'Ping returns ok.' },
          steps: [{ step_id: 'step_1', checks: [{ criterion_id: cid, target: 'result', path: '/ok', op: 'equals', value: true }] }],
        });
        writeFileSync(join(dir, `${reqId}.json`), JSON.stringify({
          requestId: reqId,
          id: reqId,
          command: 'check',
          state: 'passed',
          result: {
            report: {
              criterion_results: [{ criterion_id: cid, status: 'passed' }],
              samples: [{ sample: 1, steps: [{ step_id: 'step_1', checks: [{ criterion_id: cid, passed: true }] }] }],
            },
          },
        }));
      }
      snapshots.push({ ...st, tests: chosen });
    }
    writeFileSync(join(dir, 'batch.json'), JSON.stringify({
      version: 1,
      batch: id,
      origin: 'https://promptdriven.ai',
      root: cwd,
      intent: 'check',
      source_sha256: cap.sha256,
      created_at: new Date(1700000000000 + b * 1000).toISOString(),
      rows,
      contract_snapshots: snapshots,
    }));
  }

  // 4) 1 corrupt batch.json (must still surface a finite warning).
  const corruptDir = join(batchesDir, '20261121-000000-crpt');
  mkdirSync(corruptDir, { recursive: true });
  writeFileSync(join(corruptDir, 'batch.json'), '{not-valid-json');

  // Measure: 12 matching batches x 8 stories (96 distinct story-test subsets) + 10 unsent batches + 40 foreign batches.
  // Compare against single-capture baseline so timing is hardware-independent.
  const tBase0 = performance.now();
  captureSource(cwd, { tests: allTests, appMap: null });
  const singleCaptureMs = Math.max(performance.now() - tBase0, 20);

  const env = { ...process.env, PDD_STATE_DIR: stateDir };
  const t0 = performance.now();
  const reader = createSavedStoryEvidenceReader({ env });
  const result = await reader({ root: cwd, comparisonRoot: cwd });
  const readMs = performance.now() - t0;

  // Must stay near O(1) capture cost (well below 5x single capture + 300ms; unpatched runs 96 captures > 20x).
  assert.ok(
    readMs < singleCaptureMs * 5 + 300,
    `Expected near-O(1) single-pass capture (${Math.round(singleCaptureMs)}ms baseline), but savedStoryEvidence took ${Math.round(readMs)}ms`,
  );

  // All 8 Stories must have current passing entries from the latest batch, plus the corrupt warning.
  const latestByStory = new Map();
  for (const row of result.stories) {
    const prev = latestByStory.get(row.story);
    if (!prev || row.at >= prev.at) latestByStory.set(row.story, row);
  }
  assert.equal(latestByStory.size, 8);
  for (const id of storyIds) {
    const row = latestByStory.get(`user_stories/${id}-story.md`);
    assert.equal(row?.pass, true, `${id} should pass`);
    assert.equal(row?.current, true, `${id} should be current`);
  }
  assert.ok(result.warnings.some(w => w.includes('20261121-000000-crpt')), 'Corrupt batch warning must remain visible');

  // Editing S01's prompt and opening a FRESH reader must mark ONLY S01 stale while S02..S06 stay current.
  const s01Prompt = join(cwd, 'prompts/s01.prompt.md');
  writeFileSync(s01Prompt, readFileSync(s01Prompt, 'utf8').replace('deterministically.', 'deterministically v2.'));
  const freshReader = createSavedStoryEvidenceReader({ env });
  const afterEdit = await freshReader({ root: cwd, comparisonRoot: cwd });
  const afterByStory = new Map();
  for (const row of afterEdit.stories) {
    const prev = afterByStory.get(row.story);
    if (!prev || row.at >= prev.at) afterByStory.set(row.story, row);
  }
  assert.equal(afterByStory.get('user_stories/S01-story.md')?.current, false, 'Edited S01 must become stale');
  for (const id of storyIds.slice(1)) {
    assert.equal(afterByStory.get(`user_stories/${id}-story.md`)?.current, true, `Unedited ${id} must remain current`);
  }
});

test('real CLI pdd product status with hanging fake gh terminates within bounded timeout with non-empty diagnostic', t => {
  const cwd = initCoffeeRepo(t);
  const bin = writeFakeGh(cwd, 'setTimeout(() => {}, 30000);');
  const stateDir = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-3780-cli-state-')));
  t.after(() => rmSync(stateDir, { recursive: true, force: true }));

  const t0 = performance.now();
  const res = spawnSync(process.execPath, [CLI, 'product', 'status'], {
    cwd,
    encoding: 'utf8',
    timeout: 14000,
    env: {
      ...process.env,
      HOME: cwd,
      PDD_STATE_DIR: stateDir,
      PATH: `${bin}:${process.env.PATH}`,
    },
  });
  const elapsed = performance.now() - t0;
  assert.equal(res.error, undefined, `CLI must not hang until external 14s kill (elapsed=${Math.round(elapsed)}ms): ${res.error?.message}`);
  assert.notEqual(res.status, 0);
  assert.ok((res.stderr + res.stdout).trim().length > 0, 'Must print a clear diagnostic instead of empty stdout/stderr');
  assert.match(res.stderr, /timed out/i);
});

test('default savedStoryEvidence matches raw reader on nested root keys, malformed headers, symlinked root, empty batches, boundary Stories, and broken siblings', async t => {
  const cwd = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-3780-edge-')));
  const stateDir = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-3780-edge-state-')));
  const symDir = mkdtempSync(join(tmpdir(), 'pdd-3780-edge-sym-'));
  const symRoot = join(symDir, 'linked-repo');
  symlinkSync(cwd, symRoot);
  t.after(() => {
    rmSync(cwd, { recursive: true, force: true });
    rmSync(stateDir, { recursive: true, force: true });
    rmSync(symDir, { recursive: true, force: true });
  });

  const env = { ...process.env, PDD_STATE_DIR: stateDir };
  const { captureSource } = runtimePreflightSlice();
  const makeRawReader = () => createSavedStoryEvidenceReader({
    env,
    readDir: dir => readdirSync(dir),
    readFile: file => readFileSync(file, 'utf8'),
    captureSource: (folder, opts) => captureSource(folder, opts),
  });
  const makeReceipt = (reqId, cid) => ({
    requestId: reqId,
    id: reqId,
    command: 'check',
    state: 'passed',
    result: {
      report: {
        criterion_results: [{ criterion_id: cid, status: 'passed' }],
        samples: [{ sample: 1, steps: [{ step_id: 'step_1', checks: [{ criterion_id: cid, passed: true }] }] }],
      },
    },
  });

  // 1) Empty batches directory returns empty cleanly.
  const batchesDir = join(stateDir, 'batches');
  mkdirSync(batchesDir, { recursive: true });
  const emptyRes = await createSavedStoryEvidenceReader({ env })({ root: cwd, comparisonRoot: cwd });
  assert.deepEqual(emptyRes, { stories: [], warnings: [] });

  // Build repo with a boundary Story (2 tests pulling different prompts), a normal Story, and a third Story.
  mkdirSync(join(cwd, 'prompts'), { recursive: true });
  mkdirSync(join(cwd, 'user_stories'), { recursive: true });
  mkdirSync(join(cwd, 'tests/runtime'), { recursive: true });
  const iface = op => JSON.stringify({
    entries: [{ operation: op, input_schema: { type: 'object', properties: {}, additionalProperties: false }, result_schema: { type: 'object', properties: { ok: { type: 'boolean' } }, required: ['ok'], additionalProperties: false } }],
    calls: [], resources: [], limits: { max_steps: 10, max_model_calls: 2 },
  });
  writeFileSync(join(cwd, 'prompts/a.prompt.md'), `# A\n\nHandle a. Uses [B](b.prompt.md).\n\n## Dependencies\n- [B](b.prompt.md)\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${iface('run_a')}\n\`\`\`\n</details>\n`);
  writeFileSync(join(cwd, 'prompts/b.prompt.md'), `# B\n\nHandle b.\n\n## Dependencies\nNone.\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${iface('run_b')}\n\`\`\`\n</details>\n`);
  writeFileSync(join(cwd, 'prompts/c.prompt.md'), `# C\n\nHandle c.\n\n## Dependencies\nNone.\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${iface('run_c')}\n\`\`\`\n</details>\n`);
  writeFileSync(join(cwd, 'prompts/d.prompt.md'), `# D\n\nHandle d.\n\n## Dependencies\nNone.\n\n<details><summary>Runtime interface</summary>\n\n\`\`\`json\n${iface('run_d')}\n\`\`\`\n</details>\n`);

  writeFileSync(join(cwd, 'user_stories/S01-bound.md'), '# S01 boundary\n\n```pdd-boundary\nprompts/a.prompt.md\n```\n\n## Acceptance Criteria\n- Run A succeeds.\n');
  writeFileSync(join(cwd, 'tests/runtime/S01-bound.case1.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1', story_path: 'user_stories/S01-bound.md', entry_path: 'prompts/a.prompt.md',
    criteria: [{ id: 'S01_AC1', text: 'Run A succeeds.' }],
    steps: [{ step_id: 'step_1', entry_path: 'prompts/a.prompt.md', operation: 'run_a', input: {}, checks: [{ criterion_id: 'S01_AC1', target: 'result', path: '/ok', op: 'equals', value: true }] }],
  }));
  writeFileSync(join(cwd, 'tests/runtime/S01-bound.case2.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1', story_path: 'user_stories/S01-bound.md', entry_path: 'prompts/a.prompt.md',
    context: [{ prompt_path: 'prompts/c.prompt.md' }],
    criteria: [{ id: 'S01_AC1', text: 'Run A succeeds.' }],
    steps: [{ step_id: 'step_1', entry_path: 'prompts/a.prompt.md', operation: 'run_a', input: {}, checks: [{ criterion_id: 'S01_AC1', target: 'result', path: '/ok', op: 'equals', value: true }] }],
  }));

  writeFileSync(join(cwd, 'user_stories/S02-normal.md'), '# S02 normal\n\n## Acceptance Criteria\n- Run D succeeds.\n');
  writeFileSync(join(cwd, 'tests/runtime/S02-normal.case1.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1', story_path: 'user_stories/S02-normal.md', entry_path: 'prompts/d.prompt.md',
    criteria: [{ id: 'S02_AC1', text: 'Run D succeeds.' }],
    steps: [{ step_id: 'step_1', entry_path: 'prompts/d.prompt.md', operation: 'run_d', input: {}, checks: [{ criterion_id: 'S02_AC1', target: 'result', path: '/ok', op: 'equals', value: true }] }],
  }));

  writeFileSync(join(cwd, 'user_stories/S03-gone.md'), '# S03 gone\n\n## Acceptance Criteria\n- Run D succeeds.\n');
  writeFileSync(join(cwd, 'tests/runtime/S03-gone.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1', story_path: 'user_stories/S03-gone.md', entry_path: 'prompts/d.prompt.md',
    criteria: [{ id: 'S03_AC1', text: 'Run D succeeds.' }],
    steps: [{ step_id: 'step_1', entry_path: 'prompts/d.prompt.md', operation: 'run_d', input: {}, checks: [{ criterion_id: 'S03_AC1', target: 'result', path: '/ok', op: 'equals', value: true }] }],
  }));

  git(cwd, 'init', '-q', '-b', 'main');
  git(cwd, 'config', 'user.name', 'Test');
  git(cwd, 'config', 'user.email', 'test@example.invalid');
  git(cwd, 'add', '.');
  git(cwd, 'commit', '-qm', 'init');

  const capS01 = captureSource(cwd, { tests: ['tests/runtime/S01-bound.case1.json'], appMap: null });
  const capS02 = captureSource(cwd, { tests: ['tests/runtime/S02-normal.case1.json'], appMap: null });
  const capS03 = captureSource(cwd, { tests: ['tests/runtime/S03-gone.json'], appMap: null });

  // 2) Batch with nested "root" decoy before top-level symlinked "root" + boundary Story subset.
  const idNested = '20261120-010000-nst1';
  const r1 = '66666666-6666-4666-8666-000000000001';
  const r2 = '66666666-6666-4666-8666-000000000002';
  mkdirSync(join(batchesDir, idNested), { recursive: true });
  writeFileSync(join(batchesDir, idNested, `${r1}.json`), JSON.stringify(makeReceipt(r1, 'S01_AC1')));
  writeFileSync(join(batchesDir, idNested, `${r2}.json`), JSON.stringify(makeReceipt(r2, 'S02_AC1')));
  writeFileSync(join(batchesDir, idNested, 'batch.json'), JSON.stringify({
    meta: { root: '/foreign/decoy' },
    version: 1,
    batch: idNested,
    origin: 'https://promptdriven.ai',
    root: symRoot,
    intent: 'check',
    source_sha256: capS01.sha256,
    created_at: '2026-11-20T01:00:00Z',
    rows: [
      { test: 'tests/runtime/S01-bound.case1.json', story: 'user_stories/S01-bound.md', request_ids: [r1], state: 'passed', ended_at: 1700000001000, criteria_total: 1, criterion_texts: { S01_AC1: 'Run A succeeds.' }, steps: [{ step_id: 'step_1', checks: [{ criterion_id: 'S01_AC1', target: 'result', path: '/ok', op: 'equals', value: true }] }] },
      { test: 'tests/runtime/S02-normal.case1.json', story: 'user_stories/S02-normal.md', request_ids: [r2], state: 'passed', ended_at: 1700000001000, criteria_total: 1, criterion_texts: { S02_AC1: 'Run D succeeds.' }, steps: [{ step_id: 'step_1', checks: [{ criterion_id: 'S02_AC1', target: 'result', path: '/ok', op: 'equals', value: true }] }] },
    ],
    contract_snapshots: [...capS01.stories, ...capS02.stories],
  }));

  // 3) Batch with mismatched batch ID + foreign root (must still warn, never silently fast-skipped).
  const idMismatch = '20261120-010001-mis1';
  mkdirSync(join(batchesDir, idMismatch), { recursive: true });
  writeFileSync(join(batchesDir, idMismatch, 'batch.json'), JSON.stringify({
    version: 1, batch: 'wrong-id', root: '/foreign/other', intent: 'check', rows: [],
  }));

  // Verify exact parity (including symlinked lookup and boundary subset current === true).
  const fast1 = await createSavedStoryEvidenceReader({ env })({ root: symRoot, comparisonRoot: symRoot });
  const raw1 = await makeRawReader()({ root: symRoot, comparisonRoot: symRoot });
  assert.deepEqual(fast1, raw1);
  assert.equal(fast1.stories.find(s => s.story === 'user_stories/S01-bound.md')?.current, true);
  assert.equal(fast1.stories.find(s => s.story === 'user_stories/S02-normal.md')?.current, true);
  assert.ok(fast1.warnings.some(w => w.includes(idMismatch)));

  // 4) Break S03 (deleted test triggers capUnion fallback) + add a broken unselected sibling on S02.
  const idS03 = '20261120-010002-gon1';
  const r3 = '66666666-6666-4666-8666-000000000003';
  mkdirSync(join(batchesDir, idS03), { recursive: true });
  writeFileSync(join(batchesDir, idS03, `${r3}.json`), JSON.stringify(makeReceipt(r3, 'S03_AC1')));
  writeFileSync(join(batchesDir, idS03, 'batch.json'), JSON.stringify({
    version: 1,
    batch: idS03,
    origin: 'https://promptdriven.ai',
    root: cwd,
    intent: 'check',
    source_sha256: capS03.sha256,
    created_at: '2026-11-20T01:00:02Z',
    rows: [
      { test: 'tests/runtime/S03-gone.json', story: 'user_stories/S03-gone.md', request_ids: [r3], state: 'passed', ended_at: 1700000002000, criteria_total: 1, criterion_texts: { S03_AC1: 'Run D succeeds.' }, steps: [{ step_id: 'step_1', checks: [{ criterion_id: 'S03_AC1', target: 'result', path: '/ok', op: 'equals', value: true }] }] },
    ],
    contract_snapshots: capS03.stories,
  }));
  rmSync(join(cwd, 'tests/runtime/S03-gone.json'));
  writeFileSync(join(cwd, 'tests/runtime/S02-normal.case2.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1', story_path: 'user_stories/S02-normal.md', entry_path: 'prompts/missing.prompt.md',
    criteria: [{ id: 'S02_AC1', text: 'Run D succeeds.' }],
    steps: [{ step_id: 'step_1', entry_path: 'prompts/missing.prompt.md', operation: 'run_d', input: {}, checks: [{ criterion_id: 'S02_AC1', target: 'result', path: '/ok', op: 'equals', value: true }] }],
  }));

  const fast2 = await createSavedStoryEvidenceReader({ env })({ root: cwd, comparisonRoot: cwd });
  const raw2 = await makeRawReader()({ root: cwd, comparisonRoot: cwd });
  assert.deepEqual(fast2, raw2);
  assert.equal(fast2.stories.find(s => s.story === 'user_stories/S01-bound.md')?.current, true);
  assert.equal(fast2.stories.find(s => s.story === 'user_stories/S02-normal.md')?.current, false);
  assert.equal(fast2.stories.find(s => s.story === 'user_stories/S03-gone.md')?.current, false);
});
