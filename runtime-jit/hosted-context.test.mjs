import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  buildHostedEmbedOpenUrl,
  watchTryClosedFromWebsite,
  storyTitleForScenario,
  withJobContextHeaders,
} from './hosted-context.mjs';

test('buildHostedEmbedOpenUrl wraps hosted runtime URLs into /account?tab=interpreter#s=...', () => {
  const wrapped = buildHostedEmbedOpenUrl('https://runtime.promptdriven.ai/s/tok_abc123/', {
    env: {},
    repoSlug: 'promptdriven/sample-pdd-app',
    label: 'big_job',
  });
  assert.equal(
    wrapped,
    'https://pdd.dev/account?tab=interpreter#s=tok_abc123&repo=promptdriven%2Fsample-pdd-app&label=big_job',
  );

  // --direct escape hatch preserves raw URL
  const direct = buildHostedEmbedOpenUrl('https://runtime.promptdriven.ai/s/tok_abc123/', {
    direct: true,
    env: {},
  });
  assert.equal(direct, 'https://runtime.promptdriven.ai/s/tok_abc123/');

  // Loopback test URL stays raw unless PDD_WEB_ORIGIN is explicitly configured
  const loopbackRaw = buildHostedEmbedOpenUrl('http://127.0.0.1:4567/s/tok_page_123/', {
    env: {},
  });
  assert.equal(loopbackRaw, 'http://127.0.0.1:4567/s/tok_page_123/');

  const loopbackExplicit = buildHostedEmbedOpenUrl('http://127.0.0.1:18788/s/tok_page_123/', {
    env: { PDD_WEB_ORIGIN: 'http://localhost:3000' },
    repoSlug: 'sample-pdd-app',
    label: 'greet',
  });
  assert.equal(
    loopbackExplicit,
    'http://localhost:3000/account?tab=interpreter#s=tok_page_123&repo=sample-pdd-app&label=greet',
  );
});

test('watchTryClosedFromWebsite reports a session the owner ended from the website', async () => {
  const calls = [];
  const fake = async (url, init = {}) => {
    calls.push({ url: String(url), auth: init.headers?.Authorization ?? init.headers?.authorization });
    if (String(url).endsWith('/tests')) return { status: 410, json: async () => ({}) };
    return { status: 200, json: async () => ({ ended_by: 'website' }) };
  };
  const watch = watchTryClosedFromWebsite(fake);
  assert.equal(await watch.closedFromWebsite(), false);
  await watch.fetch('https://runtime.example/v1/try/abc-123/tests', { headers: { Authorization: 'Bearer t' } });
  assert.equal(await watch.closedFromWebsite(), true);
  assert.deepEqual(calls.at(-1), { url: 'https://runtime.example/v1/runs/abc-123', auth: 'Bearer t' });
});

test('watchTryClosedFromWebsite stays quiet for other ends and live sessions', async () => {
  const live = watchTryClosedFromWebsite(async () => ({ status: 200, json: async () => ({ tests: [] }) }));
  await live.fetch('https://runtime.example/v1/try/abc/tests');
  assert.equal(await live.closedFromWebsite(), false);

  const expired = watchTryClosedFromWebsite(async (url) => (String(url).endsWith('/tests')
    ? { status: 410, json: async () => ({}) }
    : { status: 200, json: async () => ({ state: 'passed' }) }));
  await expired.fetch('https://runtime.example/v1/try/abc/tests');
  assert.equal(await expired.closedFromWebsite(), false);
});


test('storyTitleForScenario reads the story heading for a scenario or seed', () => {
  const root = mkdtempSync(join(tmpdir(), 'pdd-story-'));
  try {
    mkdirSync(join(root, 'user_stories'));
    writeFileSync(join(root, 'user_stories', 'big_job.md'), '# Story: Run a 3-stage pipeline\n\n## Acceptance criteria\n');
    writeFileSync(join(root, 'user_stories', 'plain.md'), 'intro\n#  Café   menu \n');
    assert.equal(storyTitleForScenario(root, 'tests/runtime/big_job.json'), 'Run a 3-stage pipeline');
    assert.equal(storyTitleForScenario(root, 'user_stories/plain.md'), 'Café menu');
    assert.equal(storyTitleForScenario(root, 'tests/runtime/missing.json'), '');
    assert.equal(storyTitleForScenario(root, '../etc/passwd'), '');
    assert.equal(storyTitleForScenario(root, null), '');
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('withJobContextHeaders labels job submits and leaves other requests alone', async () => {
  const root = mkdtempSync(join(tmpdir(), 'pdd-ctx-'));
  try {
    mkdirSync(join(root, 'user_stories'));
    writeFileSync(join(root, 'user_stories', 'greet.md'), '# Story: Greet a caller\n');
    const seen = [];
    const fetch = withJobContextHeaders(async (url, init) => { seen.push({ url, headers: init.headers }); return { status: 202 }; }, { cwd: root });
    const form = new FormData();
    form.set('request', new Blob([JSON.stringify({ seed: 'tests/runtime/greet.json' })], { type: 'application/json' }), 'request.json');
    await fetch('https://runtime.example/v1/try', { method: 'POST', body: form, headers: { Authorization: 'Bearer t' } });
    await fetch('https://runtime.example/v1/check', { method: 'POST', body: JSON.stringify({ scenario: 'tests/runtime/greet.json' }) });
    await fetch('https://runtime.example/v1/runs/abc', { method: 'GET', headers: { Accept: 'x' } });
    assert.equal(seen[0].headers['X-PDD-Story-Title'], 'Greet%20a%20caller');
    assert.equal(seen[0].headers.Authorization, 'Bearer t');
    assert.equal(seen[1].headers['X-PDD-Story-Title'], 'Greet%20a%20caller');
    assert.equal(seen[2].headers['X-PDD-Story-Title'], undefined);
    assert.deepEqual(seen[2].headers, { Accept: 'x' });
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
