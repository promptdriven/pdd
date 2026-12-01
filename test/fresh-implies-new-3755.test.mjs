import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, realpathSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Readable } from 'node:stream';
import * as seam from '../src/runtime-seam.mjs';
import { fakeRuntime, harbor, portsFor } from './helpers/runtime-fake.mjs';

const OPEN_TRY_ID = '11111111-1111-4111-8111-111111111111';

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
