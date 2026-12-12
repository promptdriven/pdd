import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  buildHostedEmbedOpenUrl,
  parseAgentJsonlTurns,
  scanLocalAgentTurns,
  syncLocalAgentTurnsBestEffort,
  watchTryClosedFromWebsite,
  storyTitleForScenario,
  withJobContextHeaders,
} from './agent-timing.mjs';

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

test('parseAgentJsonlTurns classifies prompt vs code turns and ignores 2-day offline gaps', () => {
  const jsonl = [
    JSON.stringify({ type: 'user', uuid: 'u1', timestamp: '2026-12-10T10:00:00Z' }),
    JSON.stringify({
      type: 'tool_use',
      timestamp: '2026-12-10T10:01:00Z',
      input: { file_path: 'prompts/pipeline.prompt.md' },
    }),
    JSON.stringify({
      type: 'assistant',
      timestamp: '2026-12-10T10:02:30Z',
      message: { usage: { input_tokens: 1500, output_tokens: 200 } },
    }),
    JSON.stringify({ type: 'user', uuid: 'u2', timestamp: '2026-12-12T10:00:00Z' }),
    JSON.stringify({
      type: 'tool_use',
      timestamp: '2026-12-12T10:01:00Z',
      input: { file_path: 'src/pipeline.ts' },
    }),
    JSON.stringify({
      type: 'assistant',
      timestamp: '2026-12-12T10:04:00Z',
      message: { usage: { input_tokens: 3000, output_tokens: 500 } },
    }),
  ].join('\n');

  const turns = parseAgentJsonlTurns(jsonl, {
    agent: 'claude-code',
    sessionId: 'claude:sess1',
    repoSlug: 'sample-pdd-app',
  });
  assert.equal(turns.length, 2);
  assert.equal(turns[0].phase, 'prompt');
  assert.equal(turns[0].duration_seconds, 150);
  assert.equal(turns[1].phase, 'code');
  assert.equal(turns[1].duration_seconds, 240);
});

test('scanLocalAgentTurns handles 10 parallel terminals with unique session_id/turn_id deduplication', () => {
  const tmpHome = mkdtempSync(join(tmpdir(), 'pdd-timing-home-'));
  const fakeRepo = join(tmpHome, 'work', 'my-app');
  mkdirSync(fakeRepo, { recursive: true });
  try {
    const encoded = fakeRepo.replace(/[\\/]/g, '-');
    const claudeProj = join(tmpHome, '.claude', 'projects', encoded);
    mkdirSync(claudeProj, { recursive: true });

    for (let i = 1; i <= 10; i++) {
      const lines = [
        JSON.stringify({ type: 'user', uuid: `turn-${i}`, timestamp: '2026-12-11T15:00:00Z' }),
        JSON.stringify({ type: 'tool_use', timestamp: '2026-12-11T15:01:00Z', input: { file_path: 'prompts/app.prompt.md' } }),
        JSON.stringify({ type: 'assistant', timestamp: '2026-12-11T15:05:00Z' }),
      ].join('\n');
      writeFileSync(join(claudeProj, `parallel-${i}.jsonl`), lines);
    }

    const turns = scanLocalAgentTurns(fakeRepo, {
      repoSlug: 'my-app',
      homeDir: tmpHome,
      nowMs: Date.now(),
    });
    assert.equal(turns.length, 10);
    const uniqueSessions = new Set(turns.map(t => t.session_id));
    assert.equal(uniqueSessions.size, 10);
    for (const t of turns) {
      assert.equal(t.phase, 'prompt');
      assert.equal(t.duration_seconds, 300);
    }
  } finally {
    rmSync(tmpHome, { recursive: true, force: true });
  }
});

test('syncLocalAgentTurnsBestEffort respects PDD_TELEMETRY=0 opt-out', async () => {
  let called = false;
  const res = await syncLocalAgentTurnsBestEffort({
    cwd: process.cwd(),
    env: { PDD_TELEMETRY: '0' },
    ghToken: 'gho_dummy',
    fetchFn: async () => {
      called = true;
      return { ok: true };
    },
  });
  assert.equal(res.skipped, true);
  assert.equal(called, false);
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
