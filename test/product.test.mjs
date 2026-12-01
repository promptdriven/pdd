import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { cpSync, mkdirSync, mkdtempSync, realpathSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { execFileSync } from 'node:child_process';
import { computeProductWaves, readProduct, productStatus, productNext, productStart, resolveProductRepository, runProduct, sourceFingerprint, storyEvidence } from '../src/product.mjs';
import { runPdd } from '../src/pdd-cli.mjs';
import { parseArgv } from '../src/argument-parser.mjs';

const root = new URL('../', import.meta.url).pathname;
const stream = () => ({ text: '', write(value) { this.text += value; } });
const pr = (number, state = 'OPEN', extra = {}) => ({ number, url: `https://github.com/example/coffee/pull/${number}`, isCrossRepository: false, headRepository: {name:'coffee'}, headRepositoryOwner:{login:'example'}, headRefName: `branch-${number}`, state, body: `PR 2 of this run: the code.\n<!-- pdd-workflow:run-${number}:code -->`, isDraft: true, updatedAt: `2026-10-${number}`, ...extra });
function fixture(t) {
  const cwd = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-product-')));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  cpSync(new URL('../examples/coffee-pickup/', import.meta.url), cwd, { recursive: true });
  const state = { issues: [], runs: [], prs: [], events: [], base: true, starts: [], commands: [] };
  const ports = {
    lockProductState: async () => ({ handle: 'owned-test-lock' }),
    unlockProductState: async () => ({}),
    readProductState: async () => ({ json: state.productState ?? null }),
    writeProductState: async ({ json }) => { state.productState = json; return {}; },
    now: async () => ({ milliseconds: (state.clock = (state.clock ?? 0) + 60000) }),
    issueByNumber: async ({ number }) => {
      if (state.fail) throw Error('GitHub unavailable');
      const row = (state.pages?.flat() ?? state.issues).find(item => item.number === number);
      return row && { author_association: 'MEMBER', user: { login: 'member' }, created_at: '2026-10-01T00:00:00Z', ...row };
    },
    listRuns: async () => state.runs,
    openBaseSource: async () => ({root:cwd,handle:null}),
    resolveRepository: async () => ({ repository: 'example/coffee', defaultBranch: 'alpha' }),
    planOnBase: async args => { state.baseArgs = args; return state.base; },
    storyEvidence: async run => run.rows ?? [],
    startRun: async args => { state.starts.push(args); return { exitCode: 0, message: `Started feature #${args.issue}.` }; },
    execFile: async (file, args) => {
      state.commands.push({ file, args });
      if (state.fail) throw Error('GitHub unavailable');
      assert.equal(file, 'gh');
      if (args[0] === 'api') {
        if (args[1].includes('/timeline?')) return {stdout:JSON.stringify(state.events.map(event => ({event:'cross-referenced',...event})))};
        const all = (state.pages?.flat() ?? state.issues).map(item => ({author_association:'MEMBER',user:{login:'member'},created_at:'2026-10-01T00:00:00Z',...item}));
        const query = new URL('https://api.github.com/'+args[1]).searchParams, page=Number(query.get('page')), size=Number(query.get('per_page'));
        return {stdout:JSON.stringify({items:all.slice((page-1)*size,page*size),total_count:all.length,incomplete_results:false})};
      }
      if (args[0] === 'issue' && args[1] === 'create') {
        const issue = { number: 81 + state.issues.length, state: 'OPEN', body: args[args.indexOf('--body') + 1] };
        state.issues.push(issue); return { stdout: `https://github.com/example/coffee/issues/${issue.number}\n` };
      }
      if (args[0] === 'pr' && args[1] === 'view') return {stdout:JSON.stringify(state.prs.find(pr => pr.number === Number(args[2])))};
      assert.fail(`${file} ${args.join(' ')}`);
    },
  };
  return { cwd, state, ports };
}
const issue = (run, number = 81) => ({ number, state: 'OPEN', body: `<!-- pdd-product: run=${run} -->` });

test('product catalog exposes commands and options and computes topological waves', () => {
  assert.deepEqual(
    computeProductWaves([
      { run: 'server-1', needs: ['plan PR'] },
      { run: 'phone-1', needs: ['plan PR'] },
      { run: 'journeys', needs: ['server-1', 'phone-1'] },
    ]),
    [
      { wave: 1, runs: ['server-1', 'phone-1'] },
      { wave: 2, runs: ['journeys'] },
    ],
  );
  assert.equal(parseArgv(['product', 'status', '--json']).local, 'product-status');
  assert.equal(parseArgv(['product', 'start', 'phone-1', '--no-run', '--agent', 'claude']).options['--no-run'], true);
  // 2901: --agent also takes an agents.json entry name; product validation refuses an unknown one, not the parser.
  assert.equal(parseArgv(['product', 'start', 'phone-1', '--agent', 'Claude (account-a)']).options['--agent'], 'Claude (account-a)');
});

test('2901: product start refuses an unknown agent name before any GitHub call, and passes an agents.json entry name to the run', async t => {
  const f = fixture(t), home = join(f.cwd, '.test-home');
  mkdirSync(join(home, '.config', 'pdd'), { recursive: true });
  writeFileSync(join(home, '.config', 'pdd', 'agents.json'), JSON.stringify({ agents: [{ name: 'Claude (account-a)', kind: 'claude', command: '/usr/bin/true' }] }));
  const ports = { ...f.ports, env: { HOME: home } };
  const refused = await productStart({ cwd: f.cwd, run: 'phone-1', agent: 'other' }, ports);
  assert.equal(refused.exitCode, 1);
  assert.equal(refused.message, 'Unknown agent "other". Choose --agent codex, --agent claude, --agent gemini or --agent agy, or a name from ~/.config/pdd/agents.json: "Claude (account-a)".');
  assert.deepEqual(f.state.commands, []); assert.equal(f.state.issues.length, 0); assert.equal(f.state.starts.length, 0);
  const started = await productStart({ cwd: f.cwd, run: 'phone-1', agent: 'Claude (account-a)' }, ports);
  assert.equal(started.exitCode, 0, started.message);
  assert.equal(f.state.starts[0].agent, 'Claude (account-a)');
});

test('coffee example provides three parts, twelve core Stories and four planned runs', async t => {
  const f = fixture(t), product = await readProduct({ cwd: f.cwd }, f.ports);
  assert.equal(product.name, 'Coffee pickup'); assert.equal(product.size, 'medium');
  assert.equal(product.stories.filter(story => story.tag === 'CORE').length, 12);
  assert.deepEqual(product.runs.map(run => run.run), ['server-1', 'phone-1', 'barista-1', 'journeys']);
  assert.deepEqual((await productNext({ cwd: f.cwd }, f.ports)).ready, ['server-1', 'phone-1', 'barista-1']);
});

test('start creates exactly once, preserves body/contracts and safely passes multiline text', async t => {
  const f = fixture(t), input = { cwd: f.cwd, run: 'phone-1', noRun: true };
  const first = await productStart(input, f.ports), second = await productStart(input, f.ports);
  assert.equal(first.created, true); assert.equal(second.created, false); assert.equal(first.issue, second.issue);
  assert.equal(f.state.commands.filter(call => call.args[0] === 'issue').length, 1);
  assert.match(f.state.issues[0].body, /contracts\/phone-server\.md/);
  assert.match(f.state.issues[0].body, /P01: I see the menu with prices\./);
  assert.equal((f.state.issues[0].body.match(/pdd-product:/g) ?? []).length, 1);
  assert.equal(f.state.starts.length, 0);
});

test('exact marker on a later closed page is reused; lookup failures and unknown runs never create', async t => {
  const f = fixture(t); f.state.pages = [[issue('phone-10')], [{ ...issue('phone-1', 92), state: 'CLOSED' }]];
  assert.equal((await productStart({ cwd: f.cwd, run: 'phone-1', agent: 'claude' }, f.ports)).issue, 92);
  assert.equal(f.state.starts[0].agent, 'claude');
  f.state.fail = true;
  assert.equal((await productStart({ cwd: f.cwd, run: 'phone-1' }, f.ports)).exitCode, 1);
  const before = f.state.commands.length;
  assert.equal((await productStart({ cwd: f.cwd, run: 'missing' }, f.ports)).exitCode, 1);
  assert.equal(f.state.commands.length, before);
  assert.equal(f.state.commands.some(call => call.args[0] === 'issue'), false);
});

test('only a merged implementation PR satisfies needs, not stopped prompt-only workflows', async t => {
  const f = fixture(t);
  f.state.issues = ['server-1', 'phone-1', 'barista-1'].map((name, i) => issue(name, 81 + i));
  f.state.runs = f.state.issues.map((item, i) => ({ number: item.number, state: 'completed', doneAt: 'PR 1', pr: [{ number: 20 + i, stage: 'prompt-pr', branch: `branch-${20+i}` }], rows: [] }));
  f.state.prs = [20, 21, 22].map(number => pr(number, 'MERGED', { body: 'PR 1 of this run: the prompt, Story and test cases.' }));
  assert.deepEqual((await productNext({ cwd: f.cwd }, f.ports)).ready, []);
  f.state.runs.forEach((run, i) => run.pr.push({ number: 30 + i, stage: 'code', branch: `branch-${30+i}` }));
  f.state.prs.push(...[30, 31, 32].map(number => pr(number, 'MERGED')));
  assert.deepEqual((await productNext({ cwd: f.cwd }, f.ports)).ready, ['journeys']);
});

test('base-plan lookup uses saved product base; missing plan advises explicit start without blocking', async t => {
  const f = fixture(t); f.state.base = false; f.state.runs.push({ workflow: 'product', number: 50, baseBranch: 'review-base' });
  assert.deepEqual((await productNext({ cwd: f.cwd }, f.ports)).ready, []);
  assert.equal(f.state.baseArgs.baseBranch, 'review-base');
  const started = await productStart({ cwd: f.cwd, run: 'phone-1' }, f.ports);
  assert.equal(started.exitCode, 0); assert.match(started.message, /Advice: phone-1 still needs plan PR/); assert.equal(f.state.starts.length, 1);
});

test('remote PR evidence is labelled and counts only exact leading Story ids', async t => {
  const f = fixture(t); f.state.issues = [issue('phone-1')];
  f.state.events = [{ source: { issue: { pull_request: { html_url: 'https://github.com/example/coffee/pull/61' } } } }];
  f.state.prs = [pr(61, 'OPEN', { body: '<!-- pdd-product: run=phone-1 -->\nRuntime check (user_stories/P01-menu.md): ✓ 1 of 1 criteria\nRuntime check (P010-wrong): ✓ 1 of 1 criteria' })];
  const status = await productStatus({ cwd: f.cwd }, f.ports);
  assert.equal(status.parts[0].pass, 1); assert.equal(status.runs[1].fromPr, 61);
  assert.match((await runProduct({ cwd: f.cwd, command: 'status' }, f.ports)).message, /from PR #61/);
});

test('shared evidence preserves partial compatible Stories and reports stale evidence separately', t => {
  const f = fixture(t); execFileSync('git', ['init', '-q'], { cwd: f.cwd }); execFileSync('git', ['add', '.'], { cwd: f.cwd });
  const sha256 = sourceFingerprint(f.cwd), source = { kind: 'git-content-v1', sha256 };
  const run = { root: f.cwd, evidence: [
    { at: 1, source, summary: 'Runtime check (P01-menu): ✓\nRuntime check (P02-order): ✓' },
    { at: 2, source: { ...source, sha256: '0'.repeat(64) }, summary: 'Runtime check (P01-menu): ✗\nRuntime check (P03-ready): ✓' },
    { at: 3, source, summary: 'Runtime check (P02-order): ✗' },
  ] };
  const rows = storyEvidence(run);
  assert.deepEqual(rows.find(row => row.story === 'P01-menu'), { story: 'P01-menu', current: true, pass: true, result: '✓', at: 1 });
  assert.equal(rows.find(row => row.story === 'P02-order').pass, false);
  assert.equal(rows.find(row => row.story === 'P03-ready').current, false);
});

test('CLI resolves subdirectory and delegates parsed values once; malformed replies remain finite', async () => {
  const stdout = stream(), stderr = stream(), calls = [];
  const deps = { stdout, stderr, cwd: '/repo/sub', packageRoot: '/bundle', gitContext: async cwd => { assert.equal(cwd, '/repo/sub'); return { toplevel: '/repo' }; },
    product: { runProduct: async args => { calls.push(args); return { exitCode: 0, message: 'Ready.' }; } } };
  assert.equal(await runPdd(['product', 'start', 'phone-1', '--no-run', '--agent', 'claude'], deps), 0);
  assert.deepEqual(calls, [{ command: 'start', run: 'phone-1', noRun: true, agent: 'claude', json: false, cwd: '/repo', packageRoot: '/bundle' }]);
  assert.equal(stdout.text, 'Ready.\n'); assert.equal(stderr.text, '');
  deps.product.runProduct = async () => null;
  assert.equal(await runPdd(['product', 'next'], deps), 1);
  assert.match(stderr.text, /product command failed/);
});

test('default plan lookup honors existing origin ref absence without falling back to local plan', async t => {
  const f = fixture(t); execFileSync('git', ['init', '-q', '-b', 'alpha'], { cwd: f.cwd });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd: f.cwd }); execFileSync('git', ['config', 'user.email', 'test@example.invalid'], { cwd: f.cwd });
  writeFileSync(join(f.cwd, 'baseline.txt'), 'base'); execFileSync('git', ['add', 'baseline.txt'], { cwd: f.cwd }); execFileSync('git', ['commit', '-qm', 'base'], { cwd: f.cwd });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/alpha', 'HEAD'], { cwd: f.cwd });
  execFileSync('git', ['add', '.'], { cwd: f.cwd }); execFileSync('git', ['commit', '-qm', 'plan local only'], { cwd: f.cwd });
  delete f.ports.planOnBase;
  const gh = f.ports.execFile; f.ports.execFile = async (file, args, options) => file === 'git' ? { stdout: execFileSync(file, args, { ...options, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }) } : gh(file, args, options);
  // execFileSync errors are native process errors with numeric status rather than code; adapt at the port boundary.
  const exec = f.ports.execFile; f.ports.execFile = async (...args) => { try { return await exec(...args); } catch (error) { if (Number.isInteger(error.status)) return { stdout: '', stderr: error.stderr?.toString(), code: error.status }; throw error; } };
  assert.deepEqual((await productNext({ cwd: f.cwd }, f.ports)).ready, []);
  execFileSync('git', ['update-ref', '-d', 'refs/remotes/origin/alpha'], { cwd: f.cwd });
  assert.deepEqual((await productNext({ cwd: f.cwd }, f.ports)).ready, ['server-1', 'phone-1', 'barista-1']);
});

test('shared repository identity export uses verified GitHub origin metadata', async () => {
  const calls = [];
  const result = await resolveProductRepository({ cwd: '/repo' }, { execFile: async (file, args) => {
    calls.push([file, ...args]); return { stdout: file === 'git' ? 'git@github.com:example/coffee.git\n' : JSON.stringify({ nameWithOwner: 'example/coffee', url: 'https://github.com/example/coffee', defaultBranchRef: { name: 'alpha' } }) };
  } });
  assert.deepEqual(result, { repository: 'example/coffee', defaultBranch: 'alpha' }); assert.equal(calls.length, 2);
});

test('a near-prefix pass and a stale pass never become a local current pass', async t => {
  const f = fixture(t); f.state.issues = [issue('phone-1')];
  f.state.runs = [{ number: 81, state: 'running', rows: [
    { story: 'P010-unrelated', pass: true, current: true },
    { story: 'P02-order', pass: true, current: false },
    { story: 'P03-ready', pass: false, current: true },
  ] }];
  const status = await productStatus({ cwd: f.cwd }, f.ports);
  assert.deepEqual(status.parts[0], { part: 'phone', total: 4, pass: 0, stale: 1, notRun: 3 });
});

test('an oversized planned run warns without preventing explicit issue preparation', async t => {
  const f = fixture(t), map = join(f.cwd, 'product/map.md'), plan = join(f.cwd, 'product/plan.md');
  const ids = Array.from({ length: 13 }, (_, i) => `P${i + 10}`);
  writeFileSync(map, readFileSync(map, 'utf8').replace('## Journeys', ids.map(id => `| ${id} | phone | I use ${id}. | CORE |`).join('\n') + '\n\n## Journeys'));
  writeFileSync(plan, readFileSync(plan, 'utf8').replace('P01, P02, P03, P04 | plan PR', `${ids.join(', ')} | plan PR`));
  const result = await productStart({ cwd: f.cwd, run: 'phone-1', noRun: true }, f.ports);
  assert.equal(result.exitCode, 0); assert.match(result.message, /Warning: phone-1 has 13 Stories/);
  assert.equal(f.state.issues.length, 1);
});

test('real CLI process resolves nested repo cwd with a fake gh executable and no runtime', t => {
  const f = fixture(t); execFileSync('git', ['init', '-q', '-b', 'alpha'], { cwd: f.cwd });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd: f.cwd }); execFileSync('git', ['config', 'user.email', 'test@example.invalid'], { cwd: f.cwd });
  execFileSync('git', ['remote', 'add', 'origin', 'https://github.com/example/coffee.git'], { cwd: f.cwd });
  execFileSync('git', ['add', '.'], { cwd: f.cwd }); execFileSync('git', ['commit', '-qm', 'reviewed plan'], { cwd: f.cwd });
  const bin = join(f.cwd, 'fake-bin'); mkdirSync(bin); mkdirSync(join(f.cwd, 'nested'));
  writeFileSync(join(bin, 'gh'), '#!/usr/bin/env node\nconst args=process.argv.slice(2);process.stdout.write(JSON.stringify(args[0]==="repo"?{nameWithOwner:"example/coffee",defaultBranchRef:{name:"alpha"},url:"https://github.com/example/coffee"}:{items:[],total_count:0,incomplete_results:false}));\n', { mode: 0o755 });
  const output = execFileSync(process.execPath, [join(root, 'bin/pdd.mjs'), 'product', 'next'], { cwd: join(f.cwd, 'nested'), encoding: 'utf8', env: { ...process.env, HOME: f.cwd, PATH: `${bin}:${process.env.PATH}` } });
  assert.match(output, /server-1, phone-1, barista-1/); assert.match(output, /pdd product start phone-1/);
});

const tipsMap = () => JSON.parse(readFileSync(new URL('./runtime/product-map.json', import.meta.url))).initial_world.files['/project/product/map.md'].content;
test('small map-only start hands off its map and folder without absent contract dependencies', async t => {
  const f = fixture(t);
  writeFileSync(join(f.cwd, 'product/map.md'), tipsMap());
  rmSync(join(f.cwd, 'product/plan.md')); rmSync(join(f.cwd, 'contracts'), { recursive: true });
  const result = await productStart({ cwd: f.cwd, run: 'tips', noRun: true }, f.ports);
  assert.equal(result.exitCode, 0); assert.equal(f.state.issues.length, 1);
  const body = f.state.issues[0].body;
  assert.match(body, /product\/map\.md/); assert.match(body, /prompts\/tips/);
  assert.deepEqual(body.match(/contracts\/[A-Za-z0-9_./-]+/g) ?? [], []);
  assert.equal(f.state.starts.length, 0);
});

test('missing required table columns fail before returning incomplete structures or creating an issue', async t => {
  for (const [file, section, column] of [
    ['map', 'Parts', 'Folder'], ['map', 'Stories', 'Story'], ['map', 'Stories', 'Tag'],
    ['map', 'Journeys', 'Journey'], ['map', 'Questions', 'Answer'],
    ['plan', 'Runs', 'Needs'], ['plan', 'Boundaries', 'Contract'],
  ]) {
    const f = fixture(t), path = join(f.cwd, `product/${file}.md`);
    const text = readFileSync(path, 'utf8').replace(new RegExp(`(## ${section}\\n)([\\s\\S]*?)(?=\\n## |$)`), (whole, heading, table) => {
      const lines = table.split('\n'), index = lines.find(line => line.startsWith('|')).split('|').findIndex(cell => cell.trim() === column);
      return heading + lines.map(line => line.startsWith('|') ? line.split('|').filter((cell, i) => i !== index).join('|') : line).join('\n');
    });
    writeFileSync(path, text);
    await assert.rejects(readProduct({ cwd: f.cwd }, f.ports), error => error.code === 'invalid-product' && error.message.includes(`product/${file}.md`) && error.message.includes(column), `${section}/${column}`);
    const result = await productStart({ cwd: f.cwd, run: 'phone-1', noRun: true }, f.ports);
    assert.notEqual(result.exitCode, 0); assert.equal(f.state.issues.length, 0); assert.equal(f.state.commands.length, 0);
  }
});

test('escaped pipes stay in Story cells and preserve the CORE Story in the small run and issue', async t => {
  for (const [cell, story] of [
    [String.raw`I run x \| y.`, 'I run x | y.'], [String.raw`I see \|`, 'I see |'],
    [String.raw`I compare x \| y \| z.`, 'I compare x | y | z.'],
    [String.raw`I keep C:\tmp and x \| y.`, String.raw`I keep C:\tmp and x | y.`],
  ]) {
    const f = fixture(t);
    writeFileSync(join(f.cwd, 'product/map.md'), tipsMap().replace('I enter a bill.', cell));
    rmSync(join(f.cwd, 'product/plan.md'));
    const product = await readProduct({ cwd: f.cwd }, f.ports);
    assert.equal(product.stories[0].story, story); assert.equal(product.stories[0].tag, 'CORE');
    assert.deepEqual(product.runs[0].stories, ['T01', 'T02', 'T03', 'T04']);
    const result = await productStart({ cwd: f.cwd, run: 'tips', noRun: true }, f.ports);
    assert.equal(result.exitCode, 0); assert.ok(f.state.issues[0].body.includes(`T01: ${story}`));
  }
});

test('issue creation port receives the planned handoff and starts the returned issue once', async t => {
  const f = fixture(t), creates = [];
  f.state.runs.push({ workflow: 'product', number: 50, baseBranch: 'alpha' });
  f.ports.createIssue = async payload => { creates.push(payload); return { url: 'https://github.com/example/coffee/issues/82' }; };
  const result = await productStart({ cwd: f.cwd, run: 'barista-1', agent: 'claude' }, f.ports);
  assert.equal(result.exitCode, 0); assert.equal(result.issue, 82); assert.equal(result.created, true); assert.equal(result.started, true);
  assert.equal(creates.length, 1); assert.equal(creates[0].repository, 'example/coffee');
  for (const id of ['barista-1', 'B01', 'B02', 'B03', 'B04']) assert.ok(creates[0].title.includes(id));
  for (const value of ['Part of #50', 'prompts/barista', 'contracts/server-barista.md', 'contracts/world.md', '<!-- pdd-product: run=barista-1 -->']) assert.ok(creates[0].body.includes(value));
  assert.deepEqual(f.state.starts, [{ name: 'feature', issue: 82, agent: 'claude', cwd: f.cwd }]);
  assert.equal(f.state.commands.some(call => call.args[0] === 'issue'), false);
});

test('unconfirmed creation-port replies never start a workflow or retry the mutation', async t => {
  for (const response of [null, { url: 'https://github.com/other/coffee/issues/82' }, { url: 'not-an-issue' }]) {
    const f = fixture(t); let creates = 0;
    f.ports.createIssue = async () => { creates++; return response; };
    const result = await productStart({ cwd: f.cwd, run: 'barista-1' }, f.ports);
    assert.notEqual(result.exitCode, 0); assert.equal(result.started, false); assert.equal(creates, 1);
    assert.equal(f.state.starts.length, 0); assert.equal(f.state.commands.some(call => call.args[0] === 'issue'), false);
  }
});

test('ready-run guidance offers parallel or in-order work while retaining the small path', async t => {
  const f = fixture(t), guidance = 'These can run in parallel, or one person can start them in order.';
  assert.equal((await productNext({ cwd: f.cwd }, f.ports)).guidance, guidance);
  assert.ok((await runProduct({ cwd: f.cwd, command: 'next' }, f.ports)).message.includes(guidance));
  f.state.issues = [issue('server-1'), issue('phone-1', 82)];
  assert.equal((await productNext({ cwd: f.cwd }, f.ports)).guidance, '');
  writeFileSync(join(f.cwd, 'product/map.md'), tipsMap()); rmSync(join(f.cwd, 'product/plan.md'));
  f.state.issues = [];
  assert.equal((await productNext({ cwd: f.cwd }, f.ports)).guidance, 'run one feature run');
});

for (const latestPass of [true, false]) {
  test(`newest source-compatible receipt wins across runs when latest pass is ${latestPass}`, async t => {
    const f = fixture(t), other = fixture(t);
    for (const cwd of [f.cwd, other.cwd]) {
      execFileSync('git', ['init', '-q'], { cwd });
      execFileSync('git', ['add', '.'], { cwd });
    }
    const receipt = (cwd, at, pass) => ({ root: cwd, state: 'running', pr: [], evidence: [{
      at, source: { kind: 'git-content-v1', sha256: sourceFingerprint(cwd) },
      summary: `Runtime check (P01-menu): ${pass ? '✓' : '✗'}`,
    }] });
    f.state.issues = [issue('phone-1', 81), issue('barista-1', 82)];
    f.state.runs = [
      { number: 81, ...receipt(f.cwd, 20, latestPass) },
      { number: 82, ...receipt(other.cwd, 10, !latestPass) },
    ];
    delete f.ports.storyEvidence;
    const status = await productStatus({ cwd: f.cwd }, f.ports);
    assert.deepEqual(status.parts[0], { part: 'phone', total: 4, pass: latestPass ? 1 : 0, stale: 0, notRun: latestPass ? 3 : 4 });
    const planPath = join(f.cwd, 'product/plan.md');
    const plan = readFileSync(planPath, 'utf8');
    const phone = plan.split('\n').find(line => line.startsWith('| phone-1 |'));
    const barista = plan.split('\n').find(line => line.startsWith('| barista-1 |'));
    writeFileSync(planPath, plan.replace(phone, '__swap__').replace(barista, phone).replace('__swap__', barista));
    f.state.runs[0].evidence[0].source.sha256 = sourceFingerprint(f.cwd);
    assert.deepEqual((await productStatus({ cwd: f.cwd }, f.ports)).parts[0], status.parts[0]);
  });
}

test('remote progress uses PR receipt time across runs and keeps each PR source label', async t => {
  const f = fixture(t); f.state.issues = [issue('phone-1', 81), issue('barista-1', 82)];
  f.state.prs = [
    pr(61, 'OPEN', { updatedAt: '2026-10-30T00:00:20Z', body: '<!-- pdd-product: run=phone-1 -->\nRuntime check (P01-menu): ✓ 1 of 1 criteria' }),
    pr(62, 'OPEN', { updatedAt: '2026-10-30T00:00:10Z', body: '<!-- pdd-product: run=barista-1 -->\nRuntime check (P01-menu): ✗ 0 of 1 criteria' }),
  ];
  const gh = f.ports.execFile;
  f.ports.execFile = async (file, args) => {
    const number = /\/issues\/(81|82)\/timeline\?/.exec(args[1])?.[1];
    return number ? { stdout: JSON.stringify([{ event: 'cross-referenced', source: { issue: { pull_request: {
      html_url: `https://github.com/example/coffee/pull/${number === '81' ? 61 : 62}`,
    } } } }]) } : gh(file, args);
  };
  const status = await productStatus({ cwd: f.cwd }, f.ports);
  assert.deepEqual(status.parts[0], { part: 'phone', total: 4, pass: 1, stale: 0, notRun: 3 });
  assert.equal(status.runs.find(row => row.run === 'phone-1').fromPr, 61);
  assert.equal(status.runs.find(row => row.run === 'barista-1').fromPr, 62);
});

test('#3572: Through: prompt-pr in plan.md and --through prompt-pr unlock Needs on merged prompt PRs without weakening code default', async t => {
  const f = fixture(t);
  const planPath = join(f.cwd, 'product/plan.md');
  const basePlan = readFileSync(planPath, 'utf8');
  // 1. Remote merged prompt PRs (both :prompt-pr and :prompt canonical markers) plus a local stage:prompt-pr PR.
  f.state.issues = ['server-1', 'phone-1', 'barista-1'].map((name, i) => issue(name, 81 + i));
  f.state.runs = [{ number: 81, state: 'completed', doneAt: 'PR 1', pr: [{ number: 20, stage: 'prompt-pr', branch: 'branch-20' }], rows: [] }];
  f.state.prs = [
    pr(20, 'MERGED', { isDraft: false, body: 'PR 1 of this run: the prompt, Story and test cases.' }),
    pr(21, 'MERGED', { isDraft: false, body: '<!-- pdd-product: run=phone-1 -->\n<!-- pdd-workflow:run-21:prompt-pr -->' }),
    pr(22, 'MERGED', { isDraft: false, body: '<!-- pdd-product: run=barista-1 -->\n<!-- pdd-workflow:run-22:prompt -->' }),
  ];
  const gh = f.ports.execFile;
  f.ports.execFile = async (file, args) => {
    const num = /\/issues\/(81|82|83)\/timeline\?/.exec(args[1])?.[1];
    if (num) return { stdout: JSON.stringify([{ event: 'cross-referenced', source: { issue: { pull_request: { html_url: `https://github.com/example/coffee/pull/${Number(num) - 61}` } } } }]) };
    return gh(file, args);
  };

  // Default (no Through: in plan, no --through flag) still requires merged code PRs.
  assert.deepEqual((await productNext({ cwd: f.cwd }, f.ports)).ready, []);
  assert.equal((await productStatus({ cwd: f.cwd }, f.ports)).runs.find(row => row.run === 'phone-1').state, 'PR #21 (merged)');

  // Explicit --through prompt-pr unlocks journeys and prints --through prompt-pr in next commands.
  const nextExplicit = await productNext({ cwd: f.cwd, through: 'prompt-pr' }, f.ports);
  assert.deepEqual(nextExplicit.ready, ['journeys']);
  assert.deepEqual(nextExplicit.waiting, []);
  const statusExplicit = await productStatus({ cwd: f.cwd, through: 'prompt-pr' }, f.ports);
  assert.deepEqual(statusExplicit.ready, ['journeys']);
  assert.deepEqual(statusExplicit.runs.slice(0, 3).map(row => row.state), ['merged', 'merged', 'merged']);
  const cliNext = await runProduct({ cwd: f.cwd, command: 'next', through: 'prompt-pr' }, f.ports);
  assert.equal(cliNext.exitCode, 0);
  assert.match(cliNext.message, /pdd product start journeys --through prompt-pr/);

  // OPEN prompt PR or prose-only PR (no local stage+branch match, no canonical workflow marker) must NOT satisfy Needs.
  f.state.prs[1] = pr(21, 'OPEN', { body: '<!-- pdd-product: run=phone-1 -->\n<!-- pdd-workflow:run-21:prompt-pr -->' });
  assert.deepEqual((await productNext({ cwd: f.cwd, through: 'prompt-pr' }, f.ports)).ready, []);
  f.state.prs[1] = pr(21, 'MERGED', { body: '<!-- pdd-product: run=phone-1 -->\nPR 1 of this run: the prompt, Story and test cases.' });
  assert.deepEqual((await productNext({ cwd: f.cwd, through: 'prompt-pr' }, f.ports)).ready, []);
  // A merged code PR also satisfies prompt-pr target.
  f.state.prs[1] = pr(21, 'MERGED', { body: '<!-- pdd-product: run=phone-1 -->\n<!-- pdd-workflow:run-21:code -->' });
  assert.deepEqual((await productNext({ cwd: f.cwd, through: 'prompt-pr' }, f.ports)).ready, ['journeys']);

  // Plan-level Through: prompt-pr unlocks journeys by default; CLI --through code overrides back to code-PR requirement.
  writeFileSync(planPath, basePlan.replace('# Coffee pickup: plan', '# Coffee pickup: plan\nThrough: `prompt-pr` (Prompt Space rollout)'));
  assert.equal((await readProduct({ cwd: f.cwd }, f.ports)).through, 'prompt-pr');
  assert.deepEqual((await productNext({ cwd: f.cwd }, f.ports)).ready, ['journeys']);
  assert.deepEqual((await productNext({ cwd: f.cwd, through: 'code' }, f.ports)).ready, []);

  // Through: outside preamble is ignored; invalid or duplicate Through: fails with invalid-product.
  writeFileSync(planPath, `${basePlan}\n## Notes\nThrough: prompt-pr\n`);
  assert.equal((await readProduct({ cwd: f.cwd }, f.ports)).through, undefined);
  for (const bad of ['# Coffee pickup: plan\nThrough: bogus\n', '# Coffee pickup: plan\nThrough:\n', '# Coffee pickup: plan\nThrough: prompt-pr\nThrough: code\n']) {
    writeFileSync(planPath, basePlan.replace('# Coffee pickup: plan', bad.trimEnd()));
    await assert.rejects(readProduct({ cwd: f.cwd }, f.ports), error => error.code === 'invalid-product' && error.message.includes('product/plan.md'));
  }
});

test('#3572: pdd product start forwards --through and --base through catalog, CLI dispatch and startRun, and validates inputs before GitHub calls', async t => {
  assert.equal(parseArgv(['product', 'status', '--through', 'prompt-pr']).options['--through'], 'prompt-pr');
  assert.equal(parseArgv(['product', 'next', '--through', 'prompt-pr']).options['--through'], 'prompt-pr');
  const parsed = parseArgv(['product', 'start', 'phone-1', '--through', 'prompt-pr', '--base', 'release/v1']);
  assert.equal(parsed.local, 'product-start');
  assert.equal(parsed.options['--through'], 'prompt-pr');
  assert.equal(parsed.options['--base'], 'release/v1');

  // CLI dispatch forwards --through and --base only when supplied.
  const stdout = stream(), stderr = stream(), calls = [];
  const deps = { stdout, stderr, cwd: '/repo/sub', packageRoot: '/bundle',
    gitContext: async () => ({ toplevel: '/repo' }),
    product: { runProduct: async args => { calls.push(args); return { exitCode: 0, message: 'OK.' }; } } };
  assert.equal(await runPdd(['product', 'start', 'phone-1', '--through', 'prompt-pr', '--base', 'release/v1'], deps), 0);
  assert.deepEqual(calls, [{ command: 'start', run: 'phone-1', noRun: false, agent: 'codex', through: 'prompt-pr', base: 'release/v1', json: false, cwd: '/repo', packageRoot: '/bundle' }]);

  // productStart forwards explicit --through and --base to startRun and passes --base to planOnBase.
  const f = fixture(t);
  const started = await productStart({ cwd: f.cwd, run: 'phone-1', through: 'prompt-pr', base: 'release/v1' }, f.ports);
  assert.equal(started.exitCode, 0, started.message);
  assert.equal(f.state.baseArgs.baseBranch, 'release/v1');
  assert.deepEqual(f.state.starts, [{ name: 'feature', issue: 81, agent: 'codex', cwd: f.cwd, through: 'prompt-pr', base: 'release/v1' }]);

  // Plan-level Through: prompt-pr is forwarded automatically when CLI omits --through, and overridden by explicit --through code.
  const planPath = join(f.cwd, 'product/plan.md');
  const origPlanText = readFileSync(planPath, 'utf8');
  writeFileSync(planPath, origPlanText.replace('# Coffee pickup: plan', '# Coffee pickup: plan\nThrough: prompt-pr'));
  f.state.starts.length = 0;
  assert.equal((await productStart({ cwd: f.cwd, run: 'server-1' }, f.ports)).exitCode, 0);
  assert.equal(f.state.starts[0].through, 'prompt-pr');
  f.state.starts.length = 0;
  assert.equal((await productStart({ cwd: f.cwd, run: 'barista-1', through: 'code' }, f.ports)).exitCode, 0);
  assert.equal(f.state.starts[0].through, 'code');

  // Plan-level Through: code matches omitting Through: (does not implicitly forward through: 'code' to startRun).
  writeFileSync(planPath, origPlanText.replace('# Coffee pickup: plan', '# Coffee pickup: plan\nThrough: code'));
  f.state.starts.length = 0;
  assert.equal((await productStart({ cwd: f.cwd, run: 'server-1' }, f.ports)).exitCode, 0);
  assert.equal(Object.hasOwn(f.state.starts[0], 'through'), false);

  // Invalid --through or Git-invalid --base refuses before any GitHub call.
  const f2 = fixture(t);
  for (const bad of [
    { through: 'bogus' },
    { base: '' },
    { base: 'HEAD' },
    { base: '@' },
    { base: '--evil' },
    { base: 'refs/heads/main' },
    { base: 'bad branch' },
    { base: 'main~1' },
    { base: 'main^0' },
    { base: 'main..HEAD' },
    { base: '../heads/x' },
    { base: 'a//b' },
    { base: 'foo.lock' },
    { base: 'foo@{0}' },
    { base: 'foo:bar' },
    { base: 'foo?bar' },
    { base: 'foo*bar' },
    { base: 'foo[0]' },
    { base: 'foo\\bar' },
    { base: '.hidden' },
    { base: 'foo.' },
    { base: 'foo/' },
    { base: 'bad\x01name' },
  ]) {
    const refused = await productStart({ cwd: f2.cwd, run: 'phone-1', ...bad }, f2.ports);
    assert.equal(refused.exitCode, 1, JSON.stringify(bad));
    assert.equal(f2.state.commands.length, 0, JSON.stringify(bad));
    assert.equal(f2.state.starts.length, 0, JSON.stringify(bad));
  }
});

test('missing product/map.md returns friendly single-app guidance; bare pdd product prints help; status aligns columns and hides Stale legend when stale is 0', async t => {
  // 1. Single-app repo without product/map.md
  const emptyRepo = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-single-app-')));
  t.after(() => rmSync(emptyRepo, { recursive: true, force: true }));
  await assert.rejects(
    readProduct({ cwd: emptyRepo }),
    error => error.code === 'invalid-product' && error.message.includes('product/map.md'),
  );
  const expectedMissing = [
    'This repository has no multi-part product plan (product/map.md).',
    'Single-app repositories do not need pdd product. Use pdd status instead.',
  ].join('\n');
  for (const input of [
    { command: 'status', cwd: emptyRepo },
    { command: 'next', cwd: emptyRepo },
    { command: 'start', run: 'app-1', cwd: emptyRepo },
  ]) {
    const res = await runProduct(input);
    assert.equal(res.exitCode, 1, input.command);
    assert.equal(res.message, expectedMissing, input.command);
  }

  // 2. Bare `pdd product` prints `pdd product --help` cleanly (exit 0, empty stderr)
  assert.deepEqual(parseArgv(['product']), { commandId: 'help', local: 'help', helpPrefix: ['product'] });
  const bareOut = stream(), bareErr = stream(), helpOut = stream(), helpErr = stream();
  assert.equal(await runPdd(['product'], { stdout: bareOut, stderr: bareErr }), 0);
  assert.equal(await runPdd(['product', '--help'], { stdout: helpOut, stderr: helpErr }), 0);
  assert.equal(bareErr.text, '');
  assert.equal(bareOut.text, helpOut.text);

  // 3. `pdd product status` aligns table columns and omits Stale legend when stale count is 0, showing it only when stale > 0
  const f = fixture(t);
  const cleanRes = await runProduct({ command: 'status', cwd: f.cwd }, f.ports);
  assert.equal(cleanRes.exitCode, 0);
  assert.equal(cleanRes.message.includes('Stale = passed on older files'), false, 'omit Stale legend when stale === 0');
  const cleanLines = cleanRes.message.split('\n');
  const headerIdx = cleanLines.findIndex(line => line.startsWith('Part') && line.includes('Stories pass'));
  assert.ok(headerIdx >= 0, cleanRes.message);
  const headerLine = cleanLines[headerIdx];
  const phoneLine = cleanLines[headerIdx + 1];
  const journeysLine = cleanLines[headerIdx + 4];
  assert.equal(phoneLine.indexOf('0 of 4'), headerLine.indexOf('Stories pass'));
  assert.equal(journeysLine.indexOf('0 of 1'), headerLine.indexOf('Stories pass'));

  // With one stale Story, the Stale legend appears
  f.state.issues = [issue('phone-1')];
  f.state.runs = [{ number: 81, state: 'running', rows: [{ story: 'P02-order', pass: true, current: false }] }];
  const staleRes = await runProduct({ command: 'status', cwd: f.cwd }, f.ports);
  assert.equal(staleRes.exitCode, 0);
  assert.equal(staleRes.message.includes('Stale = passed on older files; a contract or prompt changed since.'), true);
});
