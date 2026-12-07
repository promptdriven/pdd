import test from 'node:test';
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

// scripts/vm-suite.sh and scripts/vm-suite-lock.sh with fake git, gh, cargo, npm and node on PATH.
// flock and timeout are the real coreutils ones (Linux, as on the VM and in CI).
const script = fileURLToPath(new URL('../scripts/vm-suite.sh', import.meta.url));
const lockScript = fileURLToPath(new URL('../scripts/vm-suite-lock.sh', import.meta.url));
const skip = spawnSync('sh', ['-c', 'command -v flock && command -v timeout']).status === 0 ? false : 'needs flock and timeout';
const sha = 'a'.repeat(40);
const cargoOk = 'test result: ok. 5 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out\n'
  + 'test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n';
const tap = 'TAP version 13\n    # pass 99\n# tests 4\n# suites 0\n# pass 3\n# fail 0\n# cancelled 0\n# skipped 1\n# todo 0\n';
const verdict = 'Verdict: pass (pass=20, fail=0, not-proved=0)\n';

function fakes(t, scenario = {}) {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-vm-suite-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const bin = join(dir, 'bin');
  const home = join(dir, 'home');
  mkdirSync(bin);
  mkdirSync(home);
  writeFileSync(join(dir, 'scenario.json'), JSON.stringify(scenario));
  const fake = `#!${process.execPath}
const { appendFileSync, mkdirSync, readFileSync, writeFileSync } = require('node:fs');
const { basename, join } = require('node:path');
const name = basename(process.argv[1]), args = process.argv.slice(2);
const s = JSON.parse(readFileSync(${JSON.stringify(join(dir, 'scenario.json'))}, 'utf8'));
const env = process.env;
appendFileSync(${JSON.stringify(join(dir, 'events'))}, JSON.stringify({ name, args, cwd: process.cwd(),
  home: env.HOME, token: env.GH_TOKEN ?? null, target: env.CARGO_TARGET_DIR ?? null }) + '\\n');
const key = name + ' ' + args[0];
if (s.sleep?.[key]) Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, s.sleep[key]);
const out = (text, code = 0) => { process.stdout.write(text ?? ''); process.exit(s.exit?.[key] ?? code); };
const after = flag => args[args.indexOf(flag) + 1];
if (name === 'git') {
  if (args[0] === 'init') mkdirSync(args.at(-1), { recursive: true });
  if (args[0] === 'rev-parse') out(\`\${s.head ?? '${sha}'}\\n\`);
  if (args[0] === 'status') out(s.dirty ? ' M Cargo.toml\\n' : '');
  out('');
}
if (name === 'cargo' && args[0] === 'test') out(s.cargoTest ?? ${JSON.stringify(cargoOk)});
if (name === 'cargo' && args[0] === 'build') {
  const release = join(env.CARGO_TARGET_DIR, 'release');
  mkdirSync(release, { recursive: true });
  for (const b of ['pdd', 'pdd-codex', 'pdd-claude', 'pdd-agy']) writeFileSync(join(release, b), '');
}
if (name === 'npm' && args[0] === 'run') out(s.tap ?? ${JSON.stringify(tap)});
if (name === 'npm' && args[0] === 'pack') writeFileSync(join(after('--pack-destination'), args[1] === '--ignore-scripts' ? 'cand.tgz' : 'base.tgz'), '');
if (name === 'node' && args[0] === 'scripts/stage-native-packages.mjs') {
  mkdirSync(join(after('--out-dir'), 'npm-platform'), { recursive: true });
  writeFileSync(join(after('--out-dir'), 'npm-platform', 'platform.tgz'), '');
}
if (name === 'node' && args[0] === 'scripts/evidence/with-local-native.mjs') {
  mkdirSync(join(args[2], '..'), { recursive: true });
  writeFileSync(args[2], '');
}
if (name === 'node' && args[0] === 'scripts/evidence-run.mjs') out(s.verdict ?? ${JSON.stringify(verdict)});
out(name === 'gh' ? '{}\\n' : '');
`;
  for (const name of ['git', 'gh', 'cargo', 'npm', 'node']) writeFileSync(join(bin, name), fake, { mode: 0o755 });
  const env = {
    PATH: `${bin}:${process.env.PATH}`, HOME: home, TMPDIR: dir, GH_TOKEN: 'caller-token',
    PDD_VM_SUITE_LOCK: join(dir, 'fullsuite.lock'), PDD_VM_SUITE_TARGET_DIR: join(dir, 'target'),
  };
  const events = () => {
    try { return readFileSync(join(dir, 'events'), 'utf8').trim().split('\n').map(JSON.parse); } catch { return []; }
  };
  return { dir, env, events };
}

function run(t, scenario = {}, argument = sha) {
  const fake = fakes(t, scenario);
  const result = spawnSync('bash', [script, argument], { cwd: fake.dir, encoding: 'utf8', timeout: 30000, env: { ...fake.env, ...scenario.env } });
  assert.ifError(result.error);
  const events = fake.events();
  const posts = events.filter(e => e.name === 'gh');
  const ran = events.filter(e => e.name !== 'git' && e.name !== 'gh').map(e => `${e.name} ${e.args[0]}`);
  return { ...result, ...fake, events, posts, ran };
}

function expectStatus(result, state, description) {
  assert.equal(result.posts.length, 1, result.stdout + result.stderr);
  assert.deepEqual(result.posts[0].args, [
    'api', '--method', 'POST', `repos/promptdriven/pdd/statuses/${sha}`,
    '-f', 'context=vm-suite', '-f', `state=${state}`, '-f', `description=${description}`,
  ]);
  assert.equal(result.posts[0].token, 'caller-token');
}

test('vm-suite runs every step in a clean env and posts the summed counts', { skip }, t => {
  const result = run(t);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  assert.deepEqual(result.ran, [
    'cargo fmt', 'cargo clippy', 'cargo test', 'npm ci', 'npm run', 'cargo build',
    'node scripts/stage-native-packages.mjs', 'npm pack', 'node scripts/evidence/with-local-native.mjs', 'npm pack',
    'node scripts/evidence-run.mjs',
  ]);
  // cargo 7 + 1 ignored, TAP 3 + 1 skipped, evidence 20, and fmt, clippy, npm ci, packaging as one each.
  expectStatus(result, 'success', '34/36, 0 failed');
  const steps = result.events.filter(e => e.name !== 'git' && e.name !== 'gh');
  for (const step of steps) {
    assert.equal(step.token, null, `${step.name} must not see the caller token`);
    assert.match(step.home, /pdd-vm-suite\.\w+\/home$/);
    assert.match(step.cwd, /pdd-vm-suite\.\w+\/checkout$/);
    assert.equal(step.target, join(result.dir, 'target'));
  }
  assert.deepEqual(steps.find(e => e.name === 'cargo' && e.args[0] === 'clippy').args.slice(-2), ['-D', 'warnings']);
  const history = readFileSync(join(result.dir, 'fullsuite.lock.history'), 'utf8');
  assert.match(history, /^started \d\d:\d\d:\d\d in .*\nfinished \d\d:\d\d:\d\d exit 0 in /);
});

test('vm-suite keeps going after a failed step and posts failure', { skip }, t => {
  for (const [scenario, description, missing] of [
    [{ exit: { 'cargo clippy': 101 } }, '33/36, 1 failed', null],
    [{ cargoTest: 'test result: FAILED. 5 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out\n', exit: { 'cargo test': 101 } }, '32/35, 2 failed', null],
    [{ exit: { 'npm ci': 1 } }, '30/32, 1 failed', 'npm run'],
    [{ exit: { 'cargo build': 101 } }, '13/16, 1 failed', 'node scripts/evidence-run.mjs'],
    [{ verdict: 'Verdict: not-proved (no red control) (pass=20, fail=0, not-proved=0)\n', exit: { 'node scripts/evidence-run.mjs': 3 } }, '34/37, 1 failed', null],
    [{ tap: tap.replace('# fail 0', '# fail 2').replace('# tests 4', '# tests 6') }, '34/38, 2 failed', null],
  ]) {
    const result = run(t, scenario);
    assert.equal(result.status, 1, JSON.stringify(scenario));
    expectStatus(result, 'failure', description);
    assert.ok(result.ran.includes('node scripts/evidence-run.mjs') || missing === 'node scripts/evidence-run.mjs');
    if (missing) assert.ok(!result.ran.includes(missing), `${missing} must not run`);
  }
});

test('vm-suite posts failure with the suite exit when the lock stops a slow suite', { skip }, t => {
  const result = run(t, { sleep: { 'cargo test': 5000 }, env: { PDD_VM_SUITE_TIMEOUT_MIN: '0.03' } });
  assert.equal(result.status, 1);
  // fmt and clippy finished; the timeout stopped cargo test before it wrote a result.
  expectStatus(result, 'failure', '2/3, 1 failed (suite exit 124)');
  assert.ok(!result.ran.includes('npm ci'));
});

test('vm-suite never runs or posts for a bad argument, a different commit or a dirty checkout', { skip }, t => {
  for (const argument of ['main', sha.slice(1), `${sha}0`]) {
    const result = run(t, {}, argument);
    assert.equal(result.status, 2);
    assert.match(result.stderr, /Usage: scripts\/vm-suite\.sh <full commit SHA>/);
    assert.deepEqual(result.events, []);
  }
  for (const scenario of [{ head: 'b'.repeat(40) }, { dirty: true }, { exit: { 'git fetch': 128 } }]) {
    const result = run(t, scenario);
    assert.notEqual(result.status, 0);
    assert.deepEqual(result.ran, []);
    assert.deepEqual(result.posts, []);
  }
});

test('vm-suite surfaces a GitHub status API failure', { skip }, t => {
  const result = run(t, { exit: { 'gh api': 7 } });
  assert.equal(result.status, 7);
  assert.equal(result.posts.length, 1);
});

function lock(t, dir, suite, extra = {}) {
  return spawn('bash', [lockScript], {
    cwd: dir, env: { PATH: process.env.PATH, HOME: dir, SUITE: suite, PDD_VM_SUITE_LOCK: join(dir, 'l.lock'), ...extra },
  });
}
const done = child => new Promise(resolve => {
  let out = '';
  child.stdout.on('data', d => { out += d; });
  child.stderr.on('data', d => { out += d; });
  child.on('close', code => resolve({ code, out }));
});

test('the lock runs one suite at a time and returns its exit code', { skip }, async t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-vm-lock-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const first = done(lock(t, dir, `echo A >> ${dir}/order; sleep 1; echo A >> ${dir}/order; exit 3`));
  while (!existsSync(join(dir, 'order'))) await new Promise(resolve => setTimeout(resolve, 20));
  const second = done(lock(t, dir, `echo B >> ${dir}/order; echo B >> ${dir}/order`));
  const [a, b] = await Promise.all([first, second]);
  assert.equal(a.code, 3);
  assert.equal(b.code, 0);
  assert.equal(readFileSync(join(dir, 'order'), 'utf8'), 'A\nA\nB\nB\n');
  assert.match(a.out, /^queued \d\d:\d\d:\d\d in .*\nstarted .*\nfinished \d\d:\d\d:\d\d exit 3 in /);
  const history = readFileSync(join(dir, 'l.lock.history'), 'utf8').trim().split('\n');
  assert.deepEqual(history.map(line => line.split(' ')[0]), ['started', 'finished', 'started', 'finished']);
});

test('the lock stops a suite that runs too long, and checks its inputs', { skip }, async t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-vm-lock-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const slow = await done(lock(t, dir, `sleep 30 & echo $! > ${dir}/bg.pid; wait`, { PDD_VM_SUITE_TIMEOUT_MIN: '0.02' }));
  assert.equal(slow.code, 124);
  // The whole process group stops, including the background child.
  const bg = Number(readFileSync(join(dir, 'bg.pid'), 'utf8'));
  await new Promise(resolve => setTimeout(resolve, 200));
  assert.throws(() => process.kill(bg, 0), { code: 'ESRCH' });
  assert.match(slow.out, /finished \d\d:\d\d:\d\d exit 124 in /);
  assert.equal((await done(lock(t, dir, ' '))).code, 2);
  assert.equal((await done(lock(t, dir, ' ', { PDD_VM_SUITE_LOCK: 'relative.lock' }))).code, 1);
  assert.equal((await done(lock(t, dir, 'exit 9', { PDD_VM_SUITE_LOCK: join(dir, 'missing', 'l.lock') }))).code, 1);
  const check = spawnSync('bash', [lockScript, '--check'], { cwd: dir, env: { PATH: process.env.PATH, HOME: dir }, encoding: 'utf8' });
  assert.equal(check.status, 0);
  assert.equal(check.stdout, '');
});
