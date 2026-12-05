import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:http';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { setTimeout as delay } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { parseArgv } from '../src/argument-parser.mjs';

const root = fileURLToPath(new URL('../', import.meta.url));
const nativeDir = process.env.PDD_TEST_NATIVE_DIR;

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
    PDD_CODEX_BIN: fake, PDD_CLAUDE_BIN: fake, PDD_AGY_BIN: fake, PDD_NO_UPDATE_CHECK: '1',
    PDD_ACCOUNTS_URL: `http://127.0.0.1:${server.address().port}`, PDD_TOKEN: 'synthetic-fixture-auth',
  };
  function run(mode, command, args, count = 0, onChild = () => {}) {
    const entry = join(root, 'bin', `${command}.mjs`);
    const binary = mode === 'native' ? join(nativeDir, command) : process.execPath;
    const argv = mode === 'native' ? args : [entry, ...args];
    const childEnv = { ...env, FAKE_ARG_COUNT: String(count), PDD_USE_JS: mode === 'js' ? '1' : '0' };
    if (mode === 'npm-native') {
      childEnv.PDD_NATIVE_BIN_DIR = nativeDir;
      childEnv.PDD_REQUIRE_RUST = '1';
    }
    return new Promise(resolve => {
      const child = execFile(binary, argv, { cwd, env: childEnv, timeout: 15000 },
        (error, stdout, stderr) => resolve({ code: error ? error.code : 0, signal: error?.signal, stdout, stderr }));
      onChild(child);
    });
  }
  return { run, leases, releases };
}

for (const mode of ['js', 'native', 'npm-native']) {
  test(`Cloud tool subcommands through ${mode}`, {
    skip: mode !== 'js' && !nativeDir ? 'set PDD_TEST_NATIVE_DIR to the directory of the built binaries' : false,
  }, async t => {
    const { run, leases, releases } = await fixture(t);
    for (const tool of mode === 'js' ? ['codex', 'claude'] : ['codex', 'claude', 'agy']) {
      for (const flag of ['--help', '--version']) {
        const result = await run(mode, 'pdd', [tool, flag]);
        assert.equal(result.code, 37, result.stderr);
        assert.deepEqual(JSON.parse(result.stdout), [flag]);
      }
      const beforeHelp = leases.length;
      const help = await run(mode, 'pdd', [tool, '--pdd-help', 'exec']);
      assert.equal(help.code, 0, help.stderr);
      assert.match(help.stdout, /--account/);
      assert.equal(leases.length, beforeHelp);
      const invalid = await run(mode, 'pdd', [tool, '--account=']);
      assert.equal(invalid.code, 2);
      assert.equal(leases.length, beforeHelp);

      for (const [prefix, tail, pin] of [
        [['--account', 'team'], ['--', 'literal prompt', '--pdd-help', ''], 'team'],
        [['--account=team'], ['exec', 'a b', '--', '--pdd-help'], 'team'],
        [[], ['exec', '--account=literal', '--pdd-help', '--', ''], null],
      ]) {
        const before = leases.length;
        const result = await run(mode, 'pdd', [tool, ...prefix, ...tail], tail.length);
        assert.equal(result.code, 37, result.stderr);
        assert.deepEqual(JSON.parse(result.stdout), tail);
        assert.equal(leases.length, before + 1);
        assert.equal(leases.at(-1).provider, tool);
        assert.equal(leases.at(-1).preferred_label, pin);
        assert.equal(leases.at(-1).auto_rotate, pin === null);
      }

      const legacy = await run(mode, `pdd-${tool}`, ['--account=team', '--', 'literal prompt'], 1);
      assert.equal(legacy.code, 37, legacy.stderr);
      assert.deepEqual(JSON.parse(legacy.stdout), ['literal prompt']);
      assert.equal(leases.at(-1).preferred_label, 'team');
    }
    assert.equal(releases.length, leases.length);
    const update = await run(mode, 'pdd', ['update', '--main', '--help']);
    const upgrade = await run(mode, 'pdd', ['upgrade', '--main', '--help']);
    assert.equal(update.code, 0, update.stderr);
    assert.deepEqual(upgrade, update);
    const help = await run(mode, 'pdd', ['--help']);
    assert.equal(help.code, 0);
    for (const tool of ['codex', 'claude', 'agy']) assert.ok(help.stdout.includes(`pdd ${tool} [ARGS...]`));
    assert.doesNotMatch(help.stdout, /\bpdd upgrade\b/);
  });
}

test('tool routes preserve every token while the Accounts Codex route keeps its protocol', () => {
  const samples = ['--', '--help', '--version', '--account', '--account=team', '--pdd-help', '', 'resume', 'a b'];
  for (const tool of ['codex', 'claude', 'agy']) {
    for (const first of samples) for (const second of samples) {
      const tail = [first, second];
      const plan = parseArgv([tool, ...tail]);
      assert.equal(plan.commandId, tool);
      assert.deepEqual(plan.operands, tail);
    }
  }
  const help = parseArgv(['accounts', 'codex', '--help']);
  assert.equal(help.local, 'help');
  const accounts = parseArgv(['accounts', 'codex', '--', '--', 'resume']);
  assert.equal(accounts.commandId, 'accounts.codex');
  assert.deepEqual(accounts.operands, ['--', 'resume']);
});

test('native pdd agy releases the lease after the wrapper is killed', {
  skip: !nativeDir || process.platform !== 'linux' ? 'needs the built native pdd on Linux' : false,
}, async t => {
  const { run, leases, releases } = await fixture(t);
  const result = await run('native', 'pdd', ['agy', '--fixture-wait'], 0, child => {
    child.stdout.once('data', () => child.kill('SIGKILL'));
  });
  assert.equal(result.signal, 'SIGKILL');
  assert.equal(leases.length, 1);

  const deadline = Date.now() + 5000;
  while (releases.length === 0 && Date.now() < deadline) await delay(20);
  assert.equal(releases.length, 1);
});
