import test from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, mkdtempSync, mkdirSync, symlinkSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  allowedWebOrigin,
  billingOpenUrl,
  buildHostedEmbedOpenUrl,
  finishTryExit,
  isRepoMetadataOptedOut,
  openerCommand,
  slugFromRemote,
  storyLabel,
  storyPathForScenario,
  tarPaths,
  watchTryClosedFromWebsite,
  storyTitleForScenario,
  withJobContextHeaders,
} from './hosted-context.mjs';

const billingUrl = 'https://promptdriven.ai/account?tab=billing';

test('billing accepts only the canonical HTTPS destination', () => {
  const terminal = { stdoutIsTTY: true, stderrIsTTY: true, env: {} };
  assert.equal(billingOpenUrl(billingUrl, terminal), billingUrl);
  assert.equal(billingOpenUrl(billingUrl, { stdoutIsTTY: true, stderrIsTTY: true }), null);
  for (const url of [
    'http://promptdriven.ai/account?tab=billing',
    'https://promptdriven.ai:8443/account?tab=billing',
    'https://promptdriven.ai.example/account?tab=billing',
    'https://example.org/account?tab=billing',
    'https://promptdriven.ai@example.org/account?tab=billing',
    'https://example@promptdriven.ai/account?tab=billing',
    'https://promptdriven.ai/account?tab=interpreter',
    'https://promptdriven.ai/s/example',
    `${billingUrl}&next=https://example.org`,
    `${billingUrl}#example`,
    'javascript:alert(1)',
    'file:///example',
    '/account?tab=billing',
    null,
  ]) {
    assert.equal(billingOpenUrl(url, terminal), null, String(url));
  }
});

test('billing requires both TTYs and every browser guard to permit opening', () => {
  for (let mask = 0; mask < 256; mask++) {
    const env = {};
    for (const [i, name] of ['CI', 'CODEX_THREAD_ID', 'CLAUDECODE', 'PDD_NO_OPEN'].entries()) {
      env[name] = mask & (1 << (i + 4)) ? '1' : '';
    }
    const context = {
      stdoutIsTTY: !(mask & 1),
      stderrIsTTY: !(mask & 2),
      options: { '--json': Boolean(mask & 4), '--no-open': Boolean(mask & 8) },
      env,
    };
    assert.equal(billingOpenUrl(billingUrl, context), mask === 0 ? billingUrl : null, `mask ${mask}`);
  }
  for (const env of [
    { PDD_NONINTERACTIVE: '1' },
    { ANTIGRAVITY_AGENT: '1' },
    { GEMINI_CLI_SESSION: 'sess-1' },
    { GEMINI_CLI_SESSION_ID: 'sess-2' },
  ]) {
    assert.equal(
      billingOpenUrl(billingUrl, { stdoutIsTTY: true, stderrIsTTY: true, options: {}, env }),
      null,
      JSON.stringify(env),
    );
  }
  for (const falsy of ['', '0', 'false', 'FALSE', 'no', 'off']) {
    assert.equal(
      billingOpenUrl(billingUrl, {
        stdoutIsTTY: true,
        stderrIsTTY: true,
        options: {},
        env: { PDD_NONINTERACTIVE: falsy, CI: falsy, ANTIGRAVITY_AGENT: falsy, GEMINI_CLI_SESSION_ID: falsy },
      }),
      billingUrl,
      `falsy=${falsy}`,
    );
  }
});

/** A minimal ustar archive holding `paths` (empty files). */
function makeTar(paths) {
  const blocks = [];
  for (const path of paths) {
    const header = Buffer.alloc(512);
    header.write(path, 0, 'utf8');
    header.write('0000644\0', 100);
    header.write('00000000000\0', 124);
    header.write('0', 156);
    header.write('ustar\0', 257);
    header.write('00', 263);
    blocks.push(header);
  }
  blocks.push(Buffer.alloc(1024));
  return Buffer.concat(blocks);
}

test('by default the hosted session link opens directly', () => {
  const direct0 = buildHostedEmbedOpenUrl('https://runtime.promptdriven.ai/s/tok_abc123/', {
    env: {},
    repoSlug: 'promptdriven/sample-pdd-app',
    label: 'big_job',
  });
  assert.equal(direct0, 'https://runtime.promptdriven.ai/s/tok_abc123/');
});

test('buildHostedEmbedOpenUrl wraps hosted runtime URLs only for a trusted PDD_WEB_ORIGIN', () => {
  const wrapped = buildHostedEmbedOpenUrl('https://runtime.promptdriven.ai/s/tok_abc123/', {
    env: { PDD_WEB_ORIGIN: 'https://promptdriven.ai' },
    repoSlug: 'promptdriven/sample-pdd-app',
    label: 'big_job',
  });
  assert.equal(
    wrapped,
    'https://promptdriven.ai/account?tab=interpreter#s=tok_abc123&repo=promptdriven%2Fsample-pdd-app&label=big_job',
  );

  // --direct escape hatch preserves raw URL
  const direct = buildHostedEmbedOpenUrl('https://runtime.promptdriven.ai/s/tok_abc123/', {
    direct: true,
    env: { PDD_WEB_ORIGIN: 'https://promptdriven.ai' },
  });
  assert.equal(direct, 'https://runtime.promptdriven.ai/s/tok_abc123/');

  // Loopback test URL stays raw unless PDD_WEB_ORIGIN is explicitly configured
  const loopbackRaw = buildHostedEmbedOpenUrl('http://127.0.0.1:4567/s/tok_page_123/', {
    env: {},
  });
  assert.equal(loopbackRaw, 'http://127.0.0.1:4567/s/tok_page_123/');

  const loopbackExplicit = buildHostedEmbedOpenUrl('http://127.0.0.1:18788/s/tok_page_123/', {
    env: { PDD_WEB_ORIGIN: 'http://localhost:3000' },
    repoSlug: 'promptdriven/sample-pdd-app',
    label: 'greet',
  });
  assert.equal(
    loopbackExplicit,
    'http://localhost:3000/account?tab=interpreter#s=tok_page_123&repo=promptdriven%2Fsample-pdd-app&label=greet',
  );
});

test('the browser handoff label is only the story name and the web origin must be trusted', () => {
  assert.equal(storyLabel('/Users/ana/work/app/user_stories/greet.md'), 'greet');
  assert.equal(storyLabel('C:\\work\\app\\tests\\runtime\\big_job.json'), 'big_job');
  const wrapped = buildHostedEmbedOpenUrl('https://runtime.promptdriven.ai/s/tok_abc123/', {
    env: { PDD_WEB_ORIGIN: 'https://evil.example' },
    repoSlug: 'not a slug',
    label: '/Users/ana/work/app/user_stories/greet.md',
  });
  // An untrusted origin is ignored: the session link opens directly.
  assert.equal(wrapped, 'https://runtime.promptdriven.ai/s/tok_abc123/');
  const trusted = buildHostedEmbedOpenUrl('https://runtime.promptdriven.ai/s/tok_abc123/', {
    env: { PDD_WEB_ORIGIN: 'https://promptdriven.ai' },
    repoSlug: 'not a slug',
    label: '/Users/ana/work/app/user_stories/greet.md',
  });
  assert.equal(trusted, 'https://promptdriven.ai/account?tab=interpreter#s=tok_abc123&label=greet');
  assert.equal(allowedWebOrigin('https://pdd.dev'), '');
  assert.equal(allowedWebOrigin('https://promptdriven.ai:8443'), '');
  assert.equal(allowedWebOrigin('https://promptdriven.ai:443'), 'https://promptdriven.ai');
  assert.equal(allowedWebOrigin('https://staging.promptdriven.ai/'), 'https://staging.promptdriven.ai');
  assert.equal(allowedWebOrigin('http://127.0.0.1:3000'), 'http://127.0.0.1:3000');
  assert.equal(allowedWebOrigin('http://promptdriven.ai'), '');
  assert.equal(allowedWebOrigin('https://promptdriven.ai.evil.example'), '');
  assert.equal(allowedWebOrigin('https://promptdriven.ai/path'), '');
  // An untrusted origin does not turn on wrapping for a local runtime.
  const local = buildHostedEmbedOpenUrl('http://127.0.0.1:4567/s/tok_page_123/', { env: { PDD_WEB_ORIGIN: 'https://evil.example' } });
  assert.equal(local, 'http://127.0.0.1:4567/s/tok_page_123/');
});

test('repo names come only from a GitHub origin, without secrets', () => {
  assert.equal(slugFromRemote('https://github.com/promptdriven/pdd.git'), 'promptdriven/pdd');
  assert.equal(slugFromRemote('git@github.com:promptdriven/pdd_cloud.git'), 'promptdriven/pdd_cloud');
  assert.equal(slugFromRemote('ssh://git@github.com/o/r'), 'o/r');
  assert.equal(slugFromRemote('https://x-access-token:secret@github.com/o/r.git?token=abc#x'), 'o/r');
  assert.equal(slugFromRemote('/srv/git/team/project.git'), '');
  assert.equal(slugFromRemote('file:///srv/git/team/project'), '');
  assert.equal(slugFromRemote('https://gitlab.com/o/r'), '');
  assert.equal(slugFromRemote('https://github.com/o/r/tree/main'), '');
});

test('the Try exit code stays unless the session was closed from the website', () => {
  assert.deepEqual(finishTryExit(4, false), { code: 4, message: '' });
  assert.deepEqual(finishTryExit(0, false), { code: 0, message: '' });
  assert.deepEqual(finishTryExit(4, true), { code: 0, message: 'This session was closed from the website.\n' });
});

test('the browser opener fits each platform', () => {
  assert.deepEqual(openerCommand('https://x/a?b=1&c=2', 'darwin'), { cmd: 'open', args: ['https://x/a?b=1&c=2'] });
  assert.deepEqual(openerCommand('https://x/a?b=1&c=2', 'linux'), { cmd: 'xdg-open', args: ['https://x/a?b=1&c=2'] });
  assert.deepEqual(openerCommand('https://x/a?b=1&c=2', 'win32'), { cmd: 'cmd', args: ['/c', 'start', '""', '"https://x/a?b=1&c=2"'] });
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

test('the closed-from-website lookup gives up after its timeout', async () => {
  const hang = watchTryClosedFromWebsite((url) => (String(url).endsWith('/tests')
    ? Promise.resolve({ status: 410, json: async () => ({}) })
    : new Promise(() => {})), { timeoutMs: 50 });
  await hang.fetch('https://runtime.example/v1/try/abc/tests');
  const started = Date.now();
  assert.equal(await hang.closedFromWebsite(), false);
  assert.ok(Date.now() - started < 1000);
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
    // Standard check tests map to the same story file.
    assert.equal(storyTitleForScenario(root, 'tests/big_job.json'), 'Run a 3-stage pipeline');
    // Only the first 4 KiB is read.
    writeFileSync(join(root, 'user_stories', 'late.md'), `${'x\n'.repeat(3000)}# Story: Too late\n`);
    assert.equal(storyTitleForScenario(root, 'tests/runtime/late.json'), '');
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('storyTitleForScenario never follows a link out of the repository', () => {
  const base = mkdtempSync(join(tmpdir(), 'pdd-story-link-'));
  try {
    const root = join(base, 'repo');
    const outside = join(base, 'outside');
    mkdirSync(join(root, 'user_stories'), { recursive: true });
    mkdirSync(outside);
    writeFileSync(join(outside, 'secret.md'), '# Story: Outside secret\n');
    symlinkSync(join(outside, 'secret.md'), join(root, 'user_stories', 'leak.md'));
    assert.equal(storyTitleForScenario(root, 'tests/runtime/leak.json'), '');
    rmSync(join(root, 'user_stories'), { recursive: true });
    symlinkSync(outside, join(root, 'user_stories'));
    assert.equal(storyTitleForScenario(root, 'tests/runtime/secret.json'), '');
  } finally {
    rmSync(base, { recursive: true, force: true });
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
    form.set('source', new Blob([makeTar(['user_stories/greet.md', 'prompts/greet.prompt.md'])]), 'source.tar');
    await fetch('https://runtime.example/v1/try', { method: 'POST', body: form, headers: { Authorization: 'Bearer t' } });
    // Tree upload first, then a submit that names the source by its sha.
    await fetch('https://runtime.example/v1/trees', { method: 'POST', body: JSON.stringify({ source_sha256: 'abc', files: { 'user_stories/greet.md': {} } }) });
    seen.pop();
    await fetch('https://runtime.example/v1/check', { method: 'POST', body: JSON.stringify({ scenario: 'tests/runtime/greet.json', source_sha256: 'abc' }) });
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

test('the story title goes only with a story file the job uploads', async () => {
  const root = mkdtempSync(join(tmpdir(), 'pdd-upl-'));
  try {
    mkdirSync(join(root, 'user_stories'));
    writeFileSync(join(root, 'user_stories', 'greet.md'), '# Story: Greet a caller\n');
    const seen = [];
    const fetch = withJobContextHeaders(async (url, init) => { seen.push(init.headers ?? {}); return { status: 202 }; }, { cwd: root });
    const form = new FormData();
    form.set('request', new Blob([JSON.stringify({ seed: 'tests/runtime/greet.json' })]), 'request.json');
    form.set('source', new Blob([makeTar(['prompts/greet.prompt.md'])]), 'source.tar');
    await fetch('https://runtime.example/v1/try', { method: 'POST', body: form });
    assert.equal(seen[0]['X-PDD-Story-Title'], undefined, 'excluded from the upload');
    await fetch('https://runtime.example/v1/check', { method: 'POST', body: JSON.stringify({ scenario: 'tests/runtime/greet.json', source_sha256: 'unknown' }) });
    assert.equal(seen[1]['X-PDD-Story-Title'], undefined, 'no file list known');
    await fetch('https://runtime.example/v1/sources', { method: 'POST', headers: { 'X-Source-Sha256': 'def' }, body: new Blob([makeTar(['./user_stories/greet.md'])]) });
    await fetch('https://runtime.example/v1/check', { method: 'POST', body: JSON.stringify({ scenario: 'tests/runtime/greet.json', source_sha256: 'def' }) });
    assert.equal(seen[3]['X-PDD-Story-Title'], 'Greet%20a%20caller');
    assert.deepEqual([...tarPaths(makeTar(['a/b.md', 'c.txt']))], ['a/b.md', 'c.txt']);
    assert.equal(tarPaths(Buffer.from('not a tar')).size, 0);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('story files for recorded tests and scoped story seeds', () => {
  assert.equal(storyPathForScenario('tests/A.recorded.json'), 'user_stories/A.md');
  assert.equal(storyPathForScenario('tests/runtime/big_job.recorded.json'), 'user_stories/big_job.md');
  assert.equal(storyPathForScenario('tests/A.json'), 'user_stories/A.md');
  assert.equal(storyPathForScenario('user_stories/billing/A.md'), 'user_stories/billing/A.md');
  assert.equal(storyPathForScenario('greet'), 'user_stories/greet.md');
  assert.equal(storyPathForScenario('../x.md'), '');
  assert.equal(storyPathForScenario('tests/runtime/sub/x.json'), '');
  const root = mkdtempSync(join(tmpdir(), 'pdd-scope-'));
  try {
    mkdirSync(join(root, 'user_stories', 'billing'), { recursive: true });
    writeFileSync(join(root, 'user_stories', 'billing', 'A.md'), '# Story: Pay a bill\n');
    writeFileSync(join(root, 'user_stories', 'A.md'), '# Story: Plain A\n');
    assert.equal(storyTitleForScenario(root, 'user_stories/billing/A.md'), 'Pay a bill');
    assert.equal(storyTitleForScenario(root, 'tests/A.recorded.json'), 'Plain A');
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('a successful hosted check submit leaves the marker for agent timing; nothing else does', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-marker-'));
  try {
    const marker = join(dir, 'pdd-hosted-check-abc.flag');
    const env = { PDD_HOSTED_CHECK_MARKER: marker };
    let status = 500;
    const fetch = withJobContextHeaders(async () => ({ status }), { cwd: dir, env });
    await fetch('https://runtime.example/v1/check', { method: 'POST', body: '{}' });
    assert.equal(existsSync(marker), false, 'a failed submit is not a hosted check');
    status = 202;
    await fetch('https://runtime.example/v1/try', { method: 'POST', body: '{}' });
    assert.equal(existsSync(marker), false, 'a Try is not a check');
    await fetch('https://runtime.example/v1/check', { method: 'POST', body: '{}' });
    assert.equal(existsSync(marker), true);
    const other = join(dir, 'elsewhere.txt');
    const fetch2 = withJobContextHeaders(async () => ({ status: 202 }), { cwd: dir, env: { PDD_HOSTED_CHECK_MARKER: other } });
    await fetch2('https://runtime.example/v1/check', { method: 'POST', body: '{}' });
    assert.equal(existsSync(other), false, 'only a pdd marker file name is written');
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('withJobContextHeaders forwards bridge repo metadata on check, try, and try call and honors opt-out', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-meta-'));
  try {
    const seen = [];
    const meta = {
      opt_out: false,
      repo_slug: 'example-org/demo-app',
      project_id: 'sha256:' + 'a'.repeat(64),
    };
    const fetch = withJobContextHeaders(
      async (url, init) => { seen.push({ url, headers: init?.headers ?? {} }); return { status: 202 }; },
      { cwd: dir, env: {}, repoMetadata: meta },
    );
    await fetch('https://runtime.example/v1/check', { method: 'POST', body: '{}' });
    await fetch('https://runtime.example/v1/try', { method: 'POST', body: '{}' });
    await fetch('https://runtime.example/v1/try/run-1/call', { method: 'POST', body: '{}' });
    await fetch('https://runtime.example/v1/runs/run-1', { method: 'GET', headers: { Accept: 'application/json' } });
    for (const idx of [0, 1, 2]) {
      assert.equal(seen[idx].headers['X-PDD-Repo-Slug'], 'example-org/demo-app');
      assert.equal(seen[idx].headers['X-PDD-Project-Id'], meta.project_id);
    }
    assert.equal(seen[3].headers['X-PDD-Repo-Slug'], undefined);
    assert.equal(seen[3].headers['X-PDD-Project-Id'], undefined);

    // Local-only bridge metadata omits X-PDD-Repo-Slug while sending opaque X-PDD-Project-Id.
    const localSeen = [];
    const localFetch = withJobContextHeaders(
      async (_url, init) => { localSeen.push(init?.headers ?? {}); return { status: 202 }; },
      { cwd: dir, env: {}, repoMetadata: { opt_out: false, repo_slug: null, project_id: meta.project_id } },
    );
    await localFetch('https://runtime.example/v1/check', { method: 'POST', body: '{}' });
    assert.equal(localSeen[0]['X-PDD-Repo-Slug'], undefined);
    assert.equal(localSeen[0]['X-PDD-Project-Id'], meta.project_id);

    // Opt-out via bridge flag, PDD_NO_REPO_METADATA=1, or PDD_TELEMETRY=0 suppresses both headers.
    for (const cfg of [
      { env: {}, repoMetadata: { opt_out: true, repo_slug: 'example-org/demo-app', project_id: meta.project_id } },
      { env: { PDD_NO_REPO_METADATA: '1' }, repoMetadata: meta },
      { env: { PDD_TELEMETRY: '0' }, repoMetadata: meta },
      { env: { PDD_TELEMETRY: 'off' }, repoMetadata: null },
    ]) {
      assert.equal(isRepoMetadataOptedOut(cfg.env, cfg.repoMetadata), true);
      const out = [];
      const f = withJobContextHeaders(
        async (_url, init) => { out.push(init?.headers ?? {}); return { status: 202 }; },
        { cwd: dir, env: cfg.env, repoMetadata: cfg.repoMetadata },
      );
      await f('https://runtime.example/v1/check', { method: 'POST', body: '{}' });
      await f('https://runtime.example/v1/try', { method: 'POST', body: '{}' });
      await f('https://runtime.example/v1/try/run-1/call', { method: 'POST', body: '{}' });
      for (const h of out) {
        assert.equal(h['X-PDD-Repo-Slug'], undefined);
        assert.equal(h['X-PDD-Project-Id'], undefined);
      }
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
