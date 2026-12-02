import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readFileSync, realpathSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Readable } from 'node:stream';
import * as seam from '../src/runtime-seam.mjs';
import { fakeRuntime, harbor, portsFor } from './helpers/runtime-fake.mjs';

const OPEN_TRY_ID = '11111111-1111-4111-8111-111111111111';
const PROGRAM_TRY_ID = '22222222-2222-4222-8222-222222222222';

test('#3755: Story --fresh without --new stops an already-open Try and starts a fresh session instead of exiting 2', async t => {
  const setup = harbor(t);
  const stoppedIds = [];
  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.command === 'lint') return { status: 200, json: f.lint(entry.request.requestId) };
    if (entry.method === 'POST' && entry.command === 'try') {
      const job = f.tryJob(entry.request.requestId);
      f.jobs.set(entry.request.requestId, job);
      return { status: 200, json: job };
    }
    if (entry.method === 'DELETE') {
      const tryId = entry.url.split('/').at(-1);
      stoppedIds.push(tryId);
      const stopId = entry.headers['x-request-id'] || OPEN_TRY_ID;
      const stopAnswer = f.stopJob(stopId, tryId);
      f.jobs.set(stopId, stopAnswer);
      return { status: 200, json: stopAnswer };
    }
    if (entry.method === 'GET' && f.jobs.has(entry.url.split('/').at(-1))) {
      return { status: 200, json: f.jobs.get(entry.url.split('/').at(-1)) };
    }
    return { status: 200, json: f.tryJob(entry.url.split('/').at(-1)) };
  });
  const env = { HOME: setup.home, PDD_RUNTIME_URL: fake.origin, PDD_STATE_DIR: setup.state };

  // 1. Open an initial Story Try.
  const firstPorts = portsFor(env, { stdin: Readable.from([]), openUrl: async () => false });
  const firstCode = await seam.simulate(
    { words: ['place-order'], options: { '--no-wait': true }, cwd: setup.repo },
    firstPorts.ports,
  );
  assert.equal(firstCode, 0, firstPorts.ports.stderr.text);

  const tryPostsBefore = fake.posts.filter(p => p.command === 'try').length;
  assert.ok(tryPostsBefore >= 1, 'initial Story Try must have been created');

  // 2. Re-running with `--fresh` ALONE (no `--new`) must NOT exit 2 demanding `--new`:
  //    it must imply `--new`, stop the open Try, and launch a fresh session with `fresh: true`.
  const callerOpts = { '--fresh': true, '--no-wait': true };
  const freshPorts = portsFor(env, { stdin: Readable.from([]), openUrl: async () => false });
  const freshCode = await seam.runTry(
    { words: ['place-order'], options: callerOpts, cwd: setup.repo },
    freshPorts.ports,
  );
  assert.equal(freshCode, 0, `expected --fresh alone to replace open Story Try cleanly: stderr=${freshPorts.ports.stderr.text}`);
  assert.doesNotMatch(freshPorts.ports.stderr.text, /applies only to a new Try/);
  assert.equal(callerOpts['--new'], undefined, 'runTry must not mutate caller options object');

  const tryPostsAfter = fake.posts.filter(p => p.command === 'try');
  assert.equal(tryPostsAfter.length, tryPostsBefore + 1, '--fresh alone must dispatch a new POST /v1/try');
  assert.equal(tryPostsAfter.at(-1).request.fresh, true, 'replacement Try must forward fresh: true');
  assert.equal(stoppedIds.length, 1, '--fresh alone must stop the previously open Try first');
});

test('#3755: --product --fresh without --new implies --new for open product Tries while preserving --fresh validation guards', async t => {
  const setup = harbor(t);
  const realRoot = realpathSync(setup.repo);
  const repoKey = createHash('sha256').update(realRoot).digest('hex').slice(0, 16);
  const reposDir = join(setup.state, 'repos');
  mkdirSync(reposDir, { recursive: true });
  writeFileSync(
    join(reposDir, `${repoKey}.json`),
    `${JSON.stringify({
      root: realRoot,
      last_batch: null,
      tries: {
        'tests/place-order.json': {
          id: OPEN_TRY_ID,
          story: 'place-order',
          storyPath: 'user_stories/place-order.md',
          product_setup: { parts: null, journey: null },
        },
      },
    }, null, 2)}\n`,
  );

  // 1. --product --fresh without --new forwards both --fresh and implied --new to runtimeRunTry.
  let capturedInput = null;
  const prodPorts = portsFor(
    { HOME: setup.home, PDD_STATE_DIR: setup.state },
    {
      runTry: async input => {
        capturedInput = input;
        return 0;
      },
    },
  );
  const prodCode = await seam.simulate(
    { words: ['place-order'], fresh: true, options: { '--product': true, '--no-wait': true }, cwd: setup.repo },
    prodPorts.ports,
  );
  assert.equal(prodCode, 0, prodPorts.ports.stderr.text);
  assert.equal(capturedInput?.options?.['--fresh'], true);
  assert.equal(capturedInput?.options?.['--new'], true);

  // 2. Direct .prompt.md target with --fresh does NOT inject --new (direct CLI handles --fresh itself).
  let directCaptured = null;
  const directPorts = portsFor(
    { HOME: setup.home, PDD_STATE_DIR: setup.state },
    {
      runTry: async input => {
        directCaptured = input;
        return 0;
      },
    },
  );
  const directCode = await seam.runTry(
    { words: ['prompts/place-order.prompt.md', 'arg1'], options: { '--fresh': true }, cwd: setup.repo },
    directPorts.ports,
  );
  assert.equal(directCode, 0, directPorts.ports.stderr.text);
  assert.equal(directCaptured?.options?.['--fresh'], true);
  assert.equal(directCaptured?.options?.['--new'], undefined);

  // 3. Invalid --fresh mixes (--fresh=value, --fresh --stop, --fresh --save-last) still exit 2 fail-closed.
  for (const badOpts of [
    { '--fresh': 'yes' },
    { '--fresh': true, '--stop': true },
    { '--fresh': true, '--save-last': true },
  ]) {
    let called = false;
    const badPorts = portsFor(
      { HOME: setup.home, PDD_STATE_DIR: setup.state },
      { runTry: async () => { called = true; return 0; } },
    );
    const badCode = await seam.runTry({ words: ['place-order'], options: badOpts, cwd: setup.repo }, badPorts.ports);
    assert.equal(badCode, 2, `expected exit 2 for ${JSON.stringify(badOpts)}`);
    assert.equal(called, false);
  }
});

test('#3755: standalone runProgramTry --fresh (--page / app-map.json) implies --new after prompt edits while direct CLI --fresh does not inject --new', async t => {
  const setup = harbor(t, repo => {
    writeFileSync(
      join(repo, 'prompts', 'counter.prompt.md'),
      '# Counter Screen\n\nRender an interactive counter screen with `<main>` HTML and a `+1` button.\n',
    );
    writeFileSync(
      join(repo, 'prompts', 'tipjar.prompt.md'),
      '# tipjar\n\nCommand-line CLI program reading `argv` and writing `stdout` and `exit_code`.\n',
    );
    writeFileSync(
      join(repo, 'app-map.json'),
      `${JSON.stringify({
        schema_version: 'pdd.app-map.v1',
        name: 'Counter',
        initial_screen: 'main',
        screens: [{ id: 'main', title: 'Counter', source: 'operation', prompt_path: 'prompts/counter.prompt.md', operation: 'render' }],
      }, null, 2)}\n`,
    );
  });
  const stoppedIds = [];
  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.command === 'lint') return { status: 200, json: f.lint(entry.request.requestId) };
    if (entry.method === 'POST' && entry.command === 'try') {
      const job = f.tryJob(entry.request.requestId);
      f.jobs.set(entry.request.requestId, job);
      return { status: 200, json: job };
    }
    if (entry.method === 'DELETE') {
      const tryId = entry.url.split('/').at(-1);
      stoppedIds.push(tryId);
      const stopId = entry.headers['x-request-id'] || PROGRAM_TRY_ID;
      const stopAnswer = f.stopJob(stopId, tryId);
      f.jobs.set(stopId, stopAnswer);
      return { status: 200, json: stopAnswer };
    }
    if (entry.method === 'GET' && entry.url.includes('/world')) {
      return { status: 200, json: { version: '00000000000000000000000000000001:1', world: {} } };
    }
    if (entry.method === 'GET' && entry.url.includes('/model')) {
      return { status: 200, json: { app_map: true, entries: [] } };
    }
    if (entry.method === 'GET' && f.jobs.has(entry.url.split('/').at(-1))) {
      return { status: 200, json: f.jobs.get(entry.url.split('/').at(-1)) };
    }
    return { status: 200, json: f.tryJob(entry.url.split('/').at(-1)) };
  });
  const env = { HOME: setup.home, PDD_RUNTIME_URL: fake.origin, PDD_STATE_DIR: setup.state };

  // 1. Open an initial standalone program Try on prompts/counter.prompt.md --page.
  const openPorts = portsFor(env, { stdin: Readable.from([]), openUrl: async () => false });
  const openCode = await seam.runTry(
    { words: ['prompts/counter.prompt.md'], options: { '--page': true, '--no-open': true, '--no-wait': true }, cwd: setup.repo },
    openPorts.ports,
  );
  assert.equal(openCode, 0, openPorts.ports.stderr.text);
  const postsBefore = fake.posts.filter(p => p.command === 'try').length;

  // 2. Edit the prompt and re-run with `--fresh` ALONE (no `--new`): must stop old Try and start a fresh one, not exit 4.
  writeFileSync(
    join(setup.repo, 'prompts', 'counter.prompt.md'),
    '# Counter Screen\n\nRender an updated counter screen with `<main>` HTML and `+1` / `Reset` buttons.\n',
  );
  const freshPorts = portsFor(env, { stdin: Readable.from([]), openUrl: async () => false });
  const freshCode = await seam.runTry(
    { words: ['prompts/counter.prompt.md'], options: { '--page': true, '--fresh': true, '--no-open': true, '--no-wait': true }, cwd: setup.repo },
    freshPorts.ports,
  );
  assert.equal(freshCode, 0, `expected standalone --page --fresh after edit to exit 0: stderr=${freshPorts.ports.stderr.text}`);
  assert.equal(stoppedIds.length, 1, 'standalone --page --fresh must stop the previously open program Try');
  const tryPostsAfter = fake.posts.filter(p => p.command === 'try');
  assert.equal(tryPostsAfter.length, postsBefore + 1);
  assert.equal(tryPostsAfter.at(-1).request.fresh, true);

  // 3. `app-map.json --fresh` implies `--new` when an open program record exists for it (and leaves fresh runs without an open record unchanged);
  //    bare CLI prompt `tipjar.prompt.md --fresh` does NOT inject `--new`.
  let mapFreshNoRecord = null;
  const mapFreshPorts = portsFor(env, { runTry: async input => { mapFreshNoRecord = input; return 0; } });
  assert.equal(await seam.runTry({ words: ['app-map.json'], options: { '--fresh': true }, cwd: setup.repo }, mapFreshPorts.ports), 0);
  assert.equal(mapFreshNoRecord?.options?.['--fresh'], true);
  assert.equal(mapFreshNoRecord?.options?.['--new'], undefined);

  const realRoot = realpathSync(setup.repo);
  const programsDir = join(setup.state, 'programs');
  mkdirSync(programsDir, { recursive: true });
  const mapHash = createHash('sha256').update(`${realRoot}\0prompts/counter.prompt.md`).digest('hex');
  writeFileSync(
    join(programsDir, `${mapHash}.json`),
    `${JSON.stringify({ id: PROGRAM_TRY_ID, root: realRoot, entry: 'prompts/counter.prompt.md', app_map: 'app-map.json' }, null, 2)}\n`,
  );
  let mapCaptured = null;
  const mapPorts = portsFor(env, { runTry: async input => { mapCaptured = input; return 0; } });
  assert.equal(await seam.runTry({ words: ['app-map.json'], options: { '--fresh': true }, cwd: setup.repo }, mapPorts.ports), 0);
  assert.equal(mapCaptured?.options?.['--new'], true);

  let cliCaptured = null;
  const cliPorts = portsFor(env, { runTry: async input => { cliCaptured = input; return 0; } });
  assert.equal(await seam.runTry({ words: ['prompts/tipjar.prompt.md'], options: { '--fresh': true }, cwd: setup.repo }, cliPorts.ports), 0);
  assert.equal(cliCaptured?.options?.['--new'], undefined, 'bare CLI prompt --fresh must not inject --new into runDirectProgram');
});

test('#3755: --stop <PROMPT.md|app-map.json> targets exact standalone program Try ahead of Story prompt dependencies and supports app-map.json', async t => {
  const setup = harbor(t, repo => {
    writeFileSync(
      join(repo, 'app-map.json'),
      `${JSON.stringify({
        schema_version: 'pdd.app-map.v1',
        name: 'Orders',
        initial_screen: 'main',
        screens: [{ id: 'main', title: 'Orders', source: 'operation', prompt_path: 'prompts/place-order.prompt.md', operation: 'place_order' }],
      }, null, 2)}\n`,
    );
  });
  const realRoot = realpathSync(setup.repo);
  const stoppedIds = [];
  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.method === 'DELETE') {
      const tryId = entry.url.split('/').at(-1);
      stoppedIds.push(tryId);
      const stopId = entry.headers['x-request-id'] || OPEN_TRY_ID;
      const stopAnswer = f.stopJob(stopId, tryId);
      f.jobs.set(stopId, stopAnswer);
      return { status: 200, json: stopAnswer };
    }
    return { status: 200, json: f.tryJob(entry.url.split('/').at(-1)) };
  });
  const env = { HOME: setup.home, PDD_RUNTIME_URL: fake.origin, PDD_STATE_DIR: setup.state };

  const repoKey = createHash('sha256').update(realRoot).digest('hex').slice(0, 16);
  const reposDir = join(setup.state, 'repos');
  const programsDir = join(setup.state, 'programs');
  mkdirSync(reposDir, { recursive: true });
  mkdirSync(programsDir, { recursive: true });
  const repoFile = join(reposDir, `${repoKey}.json`);
  const programHash = createHash('sha256').update(`${realRoot}\0prompts/place-order.prompt.md`).digest('hex');
  const programFile = join(programsDir, `${programHash}.json`);

  const writeOpenRecords = () => {
    writeFileSync(
      repoFile,
      `${JSON.stringify({
        root: realRoot,
        tries: {
          'tests/place-order.json': {
            id: OPEN_TRY_ID,
            story: 'place-order',
            storyPath: 'user_stories/place-order.md',
            origin: fake.origin,
            login: 'octocat',
            prompt_hashes: { 'prompts/place-order.prompt.md': 'abc123' },
          },
        },
      }, null, 2)}\n`,
    );
    writeFileSync(
      programFile,
      `${JSON.stringify({
        id: PROGRAM_TRY_ID,
        root: realRoot,
        entry: 'prompts/place-order.prompt.md',
        app_map: 'app-map.json',
        origin: fake.origin,
        login: 'octocat',
      }, null, 2)}\n`,
    );
  };

  // 1. With BOTH a standalone program Try and a Story Try using the prompt, `--stop prompts/place-order.prompt.md`
  //    must stop the standalone program Try (PROGRAM_TRY_ID), leaving the Story Try (OPEN_TRY_ID) untouched.
  writeOpenRecords();
  const stopPromptPorts = portsFor(env);
  const stopPromptCode = await seam.runTry(
    { words: ['prompts/place-order.prompt.md'], options: { '--stop': true }, cwd: setup.repo },
    stopPromptPorts.ports,
  );
  assert.equal(stopPromptCode, 0, stopPromptPorts.ports.stderr.text);
  assert.deepEqual(stoppedIds, [PROGRAM_TRY_ID]);
  const repoAfterPromptStop = JSON.parse(readFileSync(repoFile, 'utf8'));
  assert.equal(repoAfterPromptStop.tries['tests/place-order.json']?.id, OPEN_TRY_ID, 'Story Try must remain open');

  // 2. `--stop app-map.json` must resolve and stop the standalone program Try carrying `app_map: "app-map.json"`.
  stoppedIds.length = 0;
  writeOpenRecords();
  const stopMapPorts = portsFor(env);
  const stopMapCode = await seam.runTry(
    { words: ['app-map.json'], options: { '--stop': true }, cwd: setup.repo },
    stopMapPorts.ports,
  );
  assert.equal(stopMapCode, 0, stopMapPorts.ports.stderr.text);
  assert.deepEqual(stoppedIds, [PROGRAM_TRY_ID]);
  assert.equal(existsSync(programFile) ? JSON.parse(readFileSync(programFile, 'utf8')) : null, null);

  // 3. When no standalone program Try is open, `--stop prompts/place-order.prompt.md` falls back to the Story Try.
  stoppedIds.length = 0;
  const stopFallbackPorts = portsFor(env);
  const stopFallbackCode = await seam.runTry(
    { words: ['prompts/place-order.prompt.md'], options: { '--stop': true }, cwd: setup.repo },
    stopFallbackPorts.ports,
  );
  assert.equal(stopFallbackCode, 0, stopFallbackPorts.ports.stderr.text);
  assert.deepEqual(stoppedIds, [OPEN_TRY_ID]);
});
