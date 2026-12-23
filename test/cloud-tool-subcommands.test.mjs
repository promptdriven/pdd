import './helpers/test-net-guard.mjs';
import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:http';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../', import.meta.url));
const debugDir = resolve(root, process.env.CARGO_TARGET_DIR ?? 'target', 'debug');
const nativeDir = process.env.PDD_TEST_NATIVE_DIR
  ?? (existsSync(join(debugDir, 'pdd')) ? debugDir : null);

async function fixture(t) {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-cloud-tools-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const home = join(cwd, 'home');
  mkdirSync(home);
  const leases = [];
  const releases = [];
  const server = createServer(async (request, response) => {
    const origin = `http://127.0.0.1:${server.address().port}`;
    response.setHeader('content-type', 'application/json');
    if (request.url === '/v1/accounts/lease') {
      let body = '';
      for await (const chunk of request) body += chunk;
      const input = JSON.parse(body);
      leases.push(input);
      const id = `lse_fake_${leases.length}`;
      response.end(JSON.stringify({
        state: 'leased',
        account: { account_id: 'fake-seat', label: 'team', provider: input.provider, state: 'ready' },
        lease: {
          lease_id: id, expires_at: '2099-01-01T00:00:00Z', delivery_mode: 'gateway_grant',
          gateway_bearer_token: 'pddg_synthetic_fixture',
          auto_rotate: input.auto_rotate, codex_gateway_url: `${origin}/v1/codex-gateway`,
          anthropic_base_url: `${origin}/v1/claude-gateway/${id}`,
          agy_gateway_url: `${origin}/v1/agy-gateway/${id}`,
        },
      }));
    } else if (request.url.endsWith('/release')) {
      releases.push(request.url);
      response.end('{"revoked":true}');
    } else {
      response.end('{"accounts":[]}');
    }
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  t.after(() => new Promise(resolve => server.close(resolve)));

  const fake = join(cwd, 'fake-tool');
  writeFileSync(fake, `#!${process.execPath}
const args = process.argv.slice(2);
const length = Number(process.env.FAKE_ARG_COUNT);
console.log(JSON.stringify(length ? args.slice(-length) : args));
process.exitCode = 37;
if (args.includes('--fixture-wait')) setInterval(() => {}, 1000);
`, { mode: 0o700 });
  const env = {
    PATH: process.env.PATH, HOME: home, PDD_STATE_DIR: join(cwd, 'state'),
    PDD_CODEX_BIN: fake, PDD_CODEX_WARM_LEASE_GRACE_SECONDS: '0', PDD_CLAUDE_BIN: fake, PDD_AGY_BIN: fake, PDD_NO_UPDATE_CHECK: '1',
    PDD_ACCOUNTS_URL: `http://127.0.0.1:${server.address().port}`, PDD_TOKEN: 'synthetic-fixture-auth',
  };
  function run(command, args, count = 0) {
    const entry = join(root, 'bin', `${command}.mjs`);
    const childEnv = { ...env, FAKE_ARG_COUNT: String(count), PDD_NATIVE_BIN_DIR: nativeDir };
    return new Promise(resolve => {
      execFile(process.execPath, [entry, ...args], { cwd, env: childEnv, timeout: 15000 },
        (error, stdout, stderr) => resolve({ code: error ? error.code : 0, signal: error?.signal, stdout, stderr }));
    });
  }
  return { run, leases, releases };
}

test('Cloud tool subcommands through the npm launcher', {
  skip: process.platform === 'win32' || !nativeDir,
}, async t => {
  const { run, leases, releases } = await fixture(t);
  for (const tool of ['codex', 'claude', 'agy']) {
    for (const flag of ['--help', '--version']) {
      const result = await run('pdd', [tool, flag]);
      assert.equal(result.code, 37, result.stderr);
      assert.deepEqual(JSON.parse(result.stdout), [flag]);
    }
    const beforeHelp = leases.length;
    const help = await run('pdd', [tool, '--pdd-help', 'exec']);
    assert.equal(help.code, 0, help.stderr);
    assert.match(help.stdout, /--account/);
    assert.equal(leases.length, beforeHelp);
    const invalid = await run('pdd', [tool, '--account=']);
    assert.equal(invalid.code, 2);
    assert.equal(leases.length, beforeHelp);

    for (const [prefix, tail, pin] of [
      [['--account', 'team'], ['--', 'literal prompt', '--pdd-help', ''], 'team'],
      [['--account=team'], ['exec', 'a b', '--', '--pdd-help'], 'team'],
      [[], ['exec', '--account=literal', '--pdd-help', '--', ''], null],
    ]) {
      const before = leases.length;
      const result = await run('pdd', [tool, ...prefix, ...tail], tail.length);
      assert.equal(result.code, 37, result.stderr);
      assert.deepEqual(JSON.parse(result.stdout), tail);
      assert.equal(leases.length, before + 1);
      assert.equal(leases.at(-1).provider, tool);
      assert.equal(leases.at(-1).preferred_label, pin);
      assert.equal(leases.at(-1).auto_rotate, pin === null);
    }

    const legacy = await run(`pdd-${tool}`, ['--account=team', '--', 'literal prompt'], 1);
    assert.equal(legacy.code, 37, legacy.stderr);
    assert.deepEqual(JSON.parse(legacy.stdout), ['literal prompt']);
    assert.equal(leases.at(-1).preferred_label, 'team');
  }
  assert.equal(releases.length, leases.length);
  const update = await run('pdd', ['update', '--main', '--help']);
  const upgrade = await run('pdd', ['upgrade', '--main', '--help']);
  assert.equal(update.code, 0, update.stderr);
  assert.deepEqual(upgrade, update);
  const help = await run('pdd', ['--help']);
  assert.equal(help.code, 0);
  for (const tool of ['codex', 'claude', 'agy']) assert.ok(help.stdout.includes(`pdd ${tool} [ARGS...]`));
  assert.doesNotMatch(help.stdout, /\bpdd upgrade\b/);
});
