import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { chmodSync, copyFileSync, existsSync, linkSync, mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import test from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { findNative, problemMessage, reinstallCommand } from '../bin/launcher.mjs';

const bin = fileURLToPath(new URL('../bin/', import.meta.url));
const root = resolve(fileURLToPath(new URL('..', import.meta.url)));
const COMMANDS = ['pdd', 'pdd-codex', 'pdd-claude', 'pdd-agy'];
const win32 = process.platform === 'win32';
const nativeStub = fileURLToPath(new URL('./fixtures/npm-launcher-native-stub.mjs', import.meta.url));
// The Windows native fixture is node, which handles --version before any preload.
const versionArg = win32 ? 'version' : '--version';

function tempDir(t, prefix) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), prefix)));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function writeExec(file, body) {
  mkdirSync(join(file, '..'), { recursive: true });
  writeFileSync(file, body);
  chmodSync(file, 0o755);
}

// A fake native program: prints its name, arguments and the launcher variables, then exits.
// Windows only starts executable images, so there it is a hardlink of the node
// executable and a preloaded stub module prints the same lines (see launch).
function nativeStubFile(dir, name) {
  const base = join(dir, '.native-stub.exe');
  if (!existsSync(base)) copyFileSync(process.execPath, base);
  const file = join(dir, `${name}.exe`);
  try {
    linkSync(base, file);
  } catch {
    copyFileSync(base, file);
  }
}

function fakeNative(dir, name, exitCode = 0) {
  mkdirSync(dir, { recursive: true });
  if (win32) {
    nativeStubFile(dir, name);
    writeFileSync(join(dir, `${name}.exit`), String(exitCode));
    return;
  }
  writeExec(join(dir, name), `#!/bin/sh
echo "${name} $*"
echo "launcher=$PDD_LAUNCHER root=$PDD_PACKAGE_ROOT agy_pid=$PDD_AGY_LAUNCHER_PID node=$PDD_NODE_EXEC_PATH"
exit ${exitCode}
`);
}

function launch(file, args, env, platform) {
  const preload = platform
    ? ['--import', `data:text/javascript,${encodeURIComponent(`Object.defineProperties(process, { platform: { value: "${platform[0]}" }, arch: { value: "${platform[1]}" } });`)}`]
    : [];
  const nodeOptions = win32
    ? { NODE_OPTIONS: [process.env.NODE_OPTIONS, `--import ${pathToFileURL(nativeStub).href}`].filter(Boolean).join(' ') }
    : {};
  return spawnSync(process.execPath, [...preload, join(bin, file), ...args], {
    env: { PATH: process.env.PATH, HOME: process.env.HOME, ...nodeOptions, ...env },
    encoding: 'utf8',
  });
}

test('each command runs its native program with the same arguments and returns its exit code', t => {
  const dir = tempDir(t, 'pdd-launch-found-');
  for (const [i, command] of COMMANDS.entries()) {
    const code = [0, 3, 42, 0][i];
    fakeNative(dir, command, code);
    const result = launch(`${command}.mjs`, ['status', '--json', 'a b'], { PDD_NATIVE_BIN_DIR: dir, PDD_USE_JS: '1' });
    assert.equal(result.status, code, result.stderr);
    assert.equal(result.stderr, '');
    const [argsLine, envLine] = result.stdout.split('\n');
    assert.equal(argsLine, `${command} status --json a b`);
    assert.ok(envLine.startsWith('launcher=npm-native '), envLine);
    assert.ok(envLine.includes(`root=${root} `), envLine);
    assert.ok(envLine.endsWith(`node=${process.execPath}`), envLine);
    assert.match(envLine, command === 'pdd-agy' ? /agy_pid=\d+ / : /agy_pid= /);
  }
});

test('pdd agy passes the launcher process id; other pdd commands do not', t => {
  const dir = tempDir(t, 'pdd-launch-agy-');
  fakeNative(dir, 'pdd');
  assert.match(launch('pdd.mjs', ['agy', '--pdd-help'], { PDD_NATIVE_BIN_DIR: dir }).stdout, /agy_pid=\d+ /);
  assert.match(launch('pdd.mjs', ['status'], { PDD_NATIVE_BIN_DIR: dir }).stdout, /agy_pid= /);
  // A value inherited from a parent pdd agy is dropped for other commands and replaced for agy.
  for (const command of ['pdd-codex', 'pdd-claude']) fakeNative(dir, command);
  for (const [file, args] of [['pdd.mjs', ['status']], ['pdd-codex.mjs', []], ['pdd-claude.mjs', []]]) {
    assert.match(launch(file, args, { PDD_NATIVE_BIN_DIR: dir, PDD_AGY_LAUNCHER_PID: '424242' }).stdout, /agy_pid= /, file);
  }
  const agy = launch('pdd.mjs', ['agy'], { PDD_NATIVE_BIN_DIR: dir, PDD_AGY_LAUNCHER_PID: '424242' }).stdout;
  assert.match(agy, /agy_pid=\d+ /);
  assert.doesNotMatch(agy, /agy_pid=424242 /);
});

test('PDD_NATIVE_BIN selects the pdd program and inherited launcher variables are replaced', t => {
  const dir = tempDir(t, 'pdd-launch-bin-');
  fakeNative(dir, 'custom-pdd', 5);
  const result = launch('pdd.mjs', [versionArg], {
    PDD_NATIVE_BIN: join(dir, win32 ? 'custom-pdd.exe' : 'custom-pdd'), PDD_LAUNCHER: 'pypi-native', PDD_PACKAGE_ROOT: '/other/install',
    PDD_NODE_EXEC_PATH: '/other/node',
  });
  assert.equal(result.status, 5);
  const [argsLine, envLine] = result.stdout.split('\n');
  assert.equal(argsLine, `custom-pdd ${versionArg}`);
  assert.ok(envLine.startsWith('launcher=npm-native '), envLine);
  assert.ok(envLine.includes(`root=${root} `), envLine);
  assert.ok(envLine.endsWith(`node=${process.execPath}`), envLine);
});

test('the platform package is found nested, hoisted next to the package, and through pnpm links', t => {
  const dir = tempDir(t, 'pdd-launch-layout-');
  const host = { env: {}, platform: 'linux', arch: 'x64' };
  const layouts = {
    nested: ['nested/@promptdriven/pdd', 'nested/@promptdriven/pdd/node_modules/@promptdriven/pdd-linux-x64'],
    hoisted: ['lib/node_modules/@promptdriven/pdd', 'lib/node_modules/@promptdriven/pdd-linux-x64'],
    pnpm: ['.pnpm/@promptdriven+pdd@1/node_modules/@promptdriven/pdd', '.pnpm/@promptdriven+pdd@1/node_modules/@promptdriven/pdd-linux-x64'],
  };
  for (const [name, [pkg, native]] of Object.entries(layouts)) {
    mkdirSync(join(dir, pkg), { recursive: true });
    mkdirSync(join(dir, native), { recursive: true });
    writeFileSync(join(dir, native, 'package.json'), '{"name":"@promptdriven/pdd-linux-x64"}');
    writeExec(join(dir, native, 'bin', 'pdd-codex'), '#!/bin/sh\n');
    assert.deepEqual(findNative('pdd-codex', { ...host, root: join(dir, pkg) }), { path: join(dir, native, 'bin', 'pdd-codex') }, name);
    rmSync(join(dir, native, 'bin', 'pdd-codex'));
    assert.deepEqual(findNative('pdd-codex', { ...host, root: join(dir, pkg) }), { missing: '@promptdriven/pdd-linux-x64' }, name);
  }
  assert.deepEqual(findNative('pdd', { ...host, platform: 'win32', root: join(dir, 'none') }), { missing: '@promptdriven/pdd-win32-x64' });
});

test('a missing platform package names the package and the reinstall command, and exits 1', () => {
  for (const command of COMMANDS) {
    const result = launch(`${command}.mjs`, ['--version'], {}, ['linux', 'arm64']);
    assert.equal(result.status, 1, command);
    assert.equal(result.stdout, '');
    assert.match(result.stderr, /@promptdriven\/pdd-linux-arm64 is missing/);
    assert.match(result.stderr, /npm install -g @promptdriven\/pdd@latest --include=optional/);
  }
});

test('the reinstall command follows the install channel', () => {
  assert.equal(reinstallCommand('/home/u/.volta/tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd'), 'volta install @promptdriven/pdd@latest');
  assert.equal(reinstallCommand('/home/u/.local/share/pnpm/global/5/.pnpm/@promptdriven+pdd@0.1.65/node_modules/@promptdriven/pdd'), 'pnpm add -g @promptdriven/pdd@latest');
  assert.equal(reinstallCommand('/usr/local/lib/node_modules/@promptdriven/pdd'), 'npm install -g @promptdriven/pdd@latest --include=optional');
  assert.match(problemMessage('pdd', { missing: '@promptdriven/pdd-darwin-arm64' }, '/Users/u/.volta/tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd'),
    /pdd-darwin-arm64 is missing[\s\S]*volta install @promptdriven\/pdd@latest/);
});

test('an unsupported platform says so, shows the cargo build, and still honors PDD_NATIVE_BIN_DIR', t => {
  for (const platform of [['freebsd', 'x64'], ['win32', 'arm64'], ['linux', 'ia32']]) {
    const result = launch('pdd.mjs', ['--version'], {}, platform);
    assert.equal(result.status, 1);
    assert.equal(result.stdout, '');
    assert.match(result.stderr, new RegExp(`no prebuilt pdd for ${platform.join('-')}`));
    assert.match(result.stderr, /cargo install --locked --git https:\/\/github.com\/promptdriven\/pdd pdd-cli pdd-accounts/);
  }
  const dir = tempDir(t, 'pdd-launch-cargo-');
  fakeNative(dir, 'pdd');
  // The override also chooses the native file name, so keep it runnable on this host.
  const built = launch('pdd.mjs', [versionArg], { PDD_NATIVE_BIN_DIR: dir }, win32 ? ['win32', 'arm64'] : ['freebsd', 'x64']);
  assert.equal(built.status, 0, built.stderr);
  assert.match(built.stdout, new RegExp(`^pdd ${versionArg}`));
});

test('a program that cannot start is reported with its path and exit 1', t => {
  const dir = tempDir(t, 'pdd-launch-broken-');
  writeFileSync(join(dir, 'pdd'), 'not a program');
  for (const env of [{ PDD_NATIVE_BIN_DIR: dir }, { PDD_NATIVE_BIN: join(dir, 'absent') }]) {
    const result = launch('pdd.mjs', ['--version'], env);
    assert.equal(result.status, 1);
    assert.match(result.stderr, /pdd: could not start .*(pdd|absent)/);
  }
  // A damaged file with the exec bit: macOS refuses it (ENOEXEC), Linux hands it to /bin/sh (127).
  // Either way the launcher fails without a Node stack trace.
  writeExec(join(dir, 'damaged'), 'not a program either');
  const damaged = launch('pdd.mjs', ['--version'], { PDD_NATIVE_BIN: join(dir, 'damaged') });
  assert.notEqual(damaged.status, 0);
  assert.doesNotMatch(damaged.stderr, /\n\s+at /);
});

function startWithSignal(t, signal) {
  const dir = tempDir(t, 'pdd-launch-signal-');
  writeExec(join(dir, 'pdd'), `#!/bin/sh
trap 'echo got-TERM; exit 7' TERM
trap 'echo got-INT; exit 9' INT
echo ready
i=0; while [ $i -lt 200 ]; do sleep 0.05; i=$((i + 1)); done
`);
  return new Promise((resolve, reject) => {
    const child = spawn(process.execPath, [join(bin, 'pdd.mjs')], {
      env: { PATH: process.env.PATH, HOME: process.env.HOME, PDD_NATIVE_BIN_DIR: dir },
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    let out = '';
    const timer = setTimeout(() => { child.kill('SIGKILL'); reject(new Error(`timeout: ${out}`)); }, 10000);
    child.stdout.on('data', chunk => {
      out += chunk;
      if (out === 'ready\n') child.kill(signal);
    });
    child.on('exit', code => { clearTimeout(timer); resolve({ code, out }); });
  });
}

test('SIGTERM and non-terminal SIGINT reach the native program and its exit code comes back', {
  // Windows has no POSIX signal delivery; Node documents SIGTERM as unsupported there.
  skip: win32 && 'POSIX signal delivery is unavailable on Windows',
}, async t => {
  assert.deepEqual(await startWithSignal(t, 'SIGTERM'), { code: 7, out: 'ready\ngot-TERM\n' });
  assert.deepEqual(await startWithSignal(t, 'SIGINT'), { code: 9, out: 'ready\ngot-INT\n' });
});

test('a native program ended by a signal gives exit 128 + signal number', {
  // Windows reports a child exit code, never a signal, so there is no 128 + signal mapping.
  skip: win32 && 'Windows reports exit codes instead of signals',
}, t => {
  const dir = tempDir(t, 'pdd-launch-killed-');
  writeExec(join(dir, 'pdd'), '#!/bin/sh\nkill -TERM $$\nsleep 5\n');
  assert.equal(launch('pdd.mjs', [], { PDD_NATIVE_BIN_DIR: dir }).status, 143);
});
