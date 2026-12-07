import './helpers/test-home.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  classifyInstallKind,
  detectGlobalInstallPrefix,
  formatNpmInstallCommand,
  hasLegacyUnscopedPdd,
  isGitInstallSpec,
  npmCommandForInstall,
  resolveInstalledBinEntry,
  resolveVoltaNpmBin,
  scrubVoltaEnv,
} from '../src/shared/install-kind.mjs';
import { runCliUpdate as runSetupCliUpdate } from '../src/setup/cli-update.mjs';

const REPO_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const PY_NO_BYTECODE_ENV = { ...process.env, PYTHONDONTWRITEBYTECODE: '1' };

function findPython3() {
  for (const cmd of ['python3', 'python']) {
    const res = spawnSync(cmd, ['-B', '-c', 'import sys; assert sys.version_info >= (3, 9); print(sys.executable)'], {
      env: PY_NO_BYTECODE_ENV,
      encoding: 'utf8',
    });
    if (!res.error && res.status === 0 && res.stdout.trim()) return res.stdout.trim();
  }
  return null;
}

function tempDir(t, prefix) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), prefix)));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function makeVoltaFixture(t, { packageName = '@promptdriven/pdd', version = '0.1.40', layout = 'posix' } = {}) {
  const sandbox = tempDir(t, 'pdd-volta-3628-');
  const voltaHome = join(sandbox, '.volta');
  const home = join(sandbox, 'home');
  const stateDir = join(sandbox, 'state');
  mkdirSync(join(voltaHome, 'bin'), { recursive: true });
  mkdirSync(home, { recursive: true });
  mkdirSync(stateDir, { recursive: true });
  writeFileSync(join(voltaHome, 'bin', 'npm'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });

  const pkgRel = layout === 'flat'
    ? join('tools/image/packages', packageName)
    : layout === 'win'
      ? join('tools/image/packages', packageName, 'node_modules', packageName)
      : join('tools/image/packages', packageName, 'lib/node_modules', packageName);
  const pkgRoot = join(voltaHome, pkgRel);
  mkdirSync(join(pkgRoot, 'bin'), { recursive: true });
  writeFileSync(join(pkgRoot, 'bin/pdd.mjs'), '#!/usr/bin/env node\n');
  writeFileSync(join(pkgRoot, 'package.json'), JSON.stringify({
    name: packageName,
    version,
    bin: { pdd: 'bin/pdd.mjs' },
  }));
  return { sandbox, voltaHome, home, stateDir, pkgRoot };
}

test('#3628 classifyInstallKind & detectGlobalInstallPrefix detect Volta installs before node_modules (POSIX, flat, legacy unscoped, Windows)', t => {
  const scoped = makeVoltaFixture(t, { packageName: '@promptdriven/pdd', version: '0.1.41', layout: 'posix' });
  const cScoped = classifyInstallKind(scoped.pkgRoot, { env: { VOLTA_HOME: scoped.voltaHome } });
  assert.equal(cScoped.kind, 'volta');
  assert.equal(cScoped.voltaHome, scoped.voltaHome);
  assert.equal(cScoped.prefix, scoped.voltaHome);
  assert.equal(cScoped.npmBin, join(scoped.voltaHome, 'bin', 'npm'));
  assert.equal(cScoped.packageName, '@promptdriven/pdd');
  assert.equal(cScoped.isLegacyUnscoped, false);
  assert.equal(cScoped.realPackageRoot, scoped.pkgRoot);

  // Derived <voltaHome> works even when VOLTA_HOME is unset.
  const cDerived = classifyInstallKind(scoped.pkgRoot, { env: {} });
  assert.equal(cDerived.kind, 'volta');
  assert.equal(cDerived.voltaHome, scoped.voltaHome);
  assert.equal(cDerived.npmBin, join(scoped.voltaHome, 'bin', 'npm'));

  const dScoped = detectGlobalInstallPrefix(scoped.pkgRoot, { env: {} });
  assert.equal(dScoped?.kind, 'volta');
  assert.equal(dScoped?.voltaHome, scoped.voltaHome);

  // Foreign UID is refused cleanly.
  if (typeof process.getuid === 'function') {
    const uid = process.getuid();
    assert.equal(classifyInstallKind(scoped.pkgRoot, { uid: uid + 1 }).kind, 'unowned-prefix');
    assert.equal(detectGlobalInstallPrefix(scoped.pkgRoot, { uid: uid + 1 }), null);
  }

  // Legacy unscoped `pdd` under Volta is flagged as legacy unscoped.
  const legacy = makeVoltaFixture(t, { packageName: 'pdd', version: '0.1.40', layout: 'posix' });
  const cLegacy = classifyInstallKind(legacy.pkgRoot, { env: {} });
  assert.equal(cLegacy.kind, 'volta');
  assert.equal(cLegacy.packageName, 'pdd');
  assert.equal(cLegacy.isLegacyUnscoped, true);
  assert.equal(hasLegacyUnscopedPdd(cLegacy), true);
  assert.equal(hasLegacyUnscopedPdd(legacy.voltaHome), true);

  // Flat Volta image directory without nested node_modules.
  const flat = makeVoltaFixture(t, { packageName: '@promptdriven/pdd', version: '0.1.41', layout: 'flat' });
  assert.equal(classifyInstallKind(flat.pkgRoot, { env: {} }).kind, 'volta');

  // Windows Volta path with mocked fs and platform: 'win32' resolves <voltaHome>\\bin\\npm.cmd.
  const winVoltaHome = 'C:\\Users\\dev\\.volta';
  const winPkgRoot = `${winVoltaHome}\\tools\\image\\packages\\@promptdriven\\pdd\\node_modules\\@promptdriven\\pdd`;
  const mockWinFs = {
    realpathSync: p => p,
    statSync: () => ({ isDirectory: () => true, uid: 1000 }),
    existsSync: p => p === `${winVoltaHome}\\bin\\npm.cmd`,
  };
  const cWin = classifyInstallKind(winPkgRoot, { fs: mockWinFs, uid: 1000, env: { VOLTA_HOME: winVoltaHome }, platform: 'win32' });
  assert.equal(cWin.kind, 'volta');
  assert.equal(cWin.voltaHome, winVoltaHome);
  assert.equal(cWin.npmBin, `${winVoltaHome}\\bin\\npm.cmd`);
  assert.equal(resolveVoltaNpmBin(winVoltaHome, { fs: mockWinFs, platform: 'win32' }), `${winVoltaHome}\\bin\\npm.cmd`);
});

test('#3628 scrubVoltaEnv strips _VOLTA_TOOL_RECURSION, VOLTA_UNSAFE_GLOBAL, and npm_config_prefix (case-insensitive) and sets VOLTA_HOME', () => {
  const cleaned = scrubVoltaEnv({
    PATH: '/usr/bin',
    HOME: '/home/dev',
    _VOLTA_TOOL_RECURSION: '1',
    VOLTA_UNSAFE_GLOBAL: '1',
    npm_config_prefix: '/bad/prefix',
    NPM_CONFIG_PREFIX: '/also/bad',
    VOLTA_HOME: '/wrong/volta',
  }, '/real/.volta');
  assert.equal('_VOLTA_TOOL_RECURSION' in cleaned, false);
  assert.equal('VOLTA_UNSAFE_GLOBAL' in cleaned, false);
  assert.equal('npm_config_prefix' in cleaned, false);
  assert.equal('NPM_CONFIG_PREFIX' in cleaned, false);
  assert.equal(cleaned.VOLTA_HOME, '/real/.volta');
  assert.equal(cleaned.PATH, '/usr/bin');
  assert.equal(cleaned.HOME, '/home/dev');
});

test('#3628 src/setup/cli-update.mjs updates scoped Volta install via <voltaHome>/bin/npm without --prefix and scrubs Volta env', async t => {
  const { voltaHome, home, stateDir, pkgRoot } = makeVoltaFixture(t, { packageName: '@promptdriven/pdd', version: '0.1.40' });
  const env = {
    HOME: home,
    PDD_STATE_DIR: stateDir,
    VOLTA_HOME: voltaHome,
    _VOLTA_TOOL_RECURSION: '1',
    VOLTA_UNSAFE_GLOBAL: '1',
    npm_config_prefix: join(voltaHome, 'tools/image/packages/@promptdriven/pdd'),
  };
  const calls = [];
  let syncedRoot = null;
  let out = '', err = '';
  const res = await runSetupCliUpdate(
    {
      packageRoot: pkgRoot,
      env,
      stdout: { write: s => { out += s; } },
      stderr: { write: s => { err += s; } },
      fetchImpl: async () => ({ ok: true, json: async () => [{ tag_name: 'v0.2.0', draft: false, prerelease: false }] }),
      spawnSyncImpl: (cmd, args, opts) => {
        calls.push({ cmd, args, env: opts?.env });
        if (args[0] === 'view') return { status: 0, stdout: JSON.stringify('0.2.0') };
        writeFileSync(join(pkgRoot, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.2.0', bin: { pdd: 'bin/pdd.mjs' } }));
        return { status: 0, stdout: 'added 1 package\n', stderr: '' };
      },
    },
    {
      skillsInstall: {
        syncOwnedUserSkills: ({ packageRoot }) => { syncedRoot = packageRoot; return { updated: [join(home, '.agents/skills')] }; },
        findSkills: () => [],
      },
    },
  );
  assert.equal(res.exitCode, 0, err);
  assert.equal(res.cliUpdated, true);
  assert.equal(res.fromVersion, '0.1.40');
  assert.equal(res.toVersion, '0.2.0');
  const lookup = calls.shift();
  assert.equal(lookup.cmd, join(voltaHome, 'bin', 'npm'));
  assert.equal(lookup.args[0], 'view');
  assert.equal(lookup.args.includes('--prefix'), false);
  assert.equal(calls.length, 1);
  assert.equal(calls[0].cmd, join(voltaHome, 'bin', 'npm'));
  assert.deepEqual(calls[0].args, ['install', '-g', '--ignore-scripts', '--no-audit', '--no-fund', '@promptdriven/pdd@0.2.0']);
  assert.equal(calls[0].args.includes('--prefix'), false);
  assert.equal('_VOLTA_TOOL_RECURSION' in calls[0].env, false);
  assert.equal('VOLTA_UNSAFE_GLOBAL' in calls[0].env, false);
  assert.equal('npm_config_prefix' in calls[0].env, false);
  assert.equal(calls[0].env.VOLTA_HOME, voltaHome);
  assert.equal(syncedRoot, pkgRoot);
  assert.match(out, /Updated pdd 0\.1\.40 -> 0\.2\.0/);
});

test('#3628 src/setup/cli-update.mjs migrates legacy unscoped pdd -> @promptdriven/pdd under Volta without --prefix and formats Volta-safe recovery', async t => {
  const { voltaHome, home, stateDir, pkgRoot } = makeVoltaFixture(t, { packageName: 'pdd', version: '0.2.0' });
  const env = {
    HOME: home,
    PDD_STATE_DIR: stateDir,
    _VOLTA_TOOL_RECURSION: '1',
    VOLTA_UNSAFE_GLOBAL: '1',
    npm_config_prefix: '/stale/prefix',
  };
  const scopedRoot = join(voltaHome, 'tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd');
  mkdirSync(scopedRoot, { recursive: true });
  writeFileSync(join(scopedRoot, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.1.99' }));
  const pending = await runSetupCliUpdate({
    packageRoot: pkgRoot, env,
    stdout: { write() {} }, stderr: { write() {} },
    fetchImpl: async () => ({ ok: true, json: async () => [{ tag_name: 'v0.2.1' }] }),
    spawnSyncImpl: (_, args) => {
      assert.equal(args[0], 'view', 'keep the unscoped installation until npm serves it');
      return { status: 0, stdout: '' };
    },
  }, {
    skillsInstall: {
      syncOwnedUserSkills: ({ packageRoot }) => {
        assert.equal(packageRoot, pkgRoot, 'sync from the active unscoped package');
        return { updated: [] };
      },
      findSkills: () => [],
    },
    hostInstallWarnings: null,
  });
  assert.equal(pending.exitCode, 0);
  assert.equal(pending.toVersion, '0.2.0');
  assert.equal(pending.cliUpdated, false);

  // #3968: an unreadable npm reply never starts the uninstall-then-install migration.
  const unreadable = await runSetupCliUpdate({
    packageRoot: pkgRoot, env,
    stdout: { write() {} }, stderr: { write() {} },
    fetchImpl: async () => ({ ok: true, json: async () => [{ tag_name: 'v0.2.1' }] }),
    spawnSyncImpl: (_, args) => {
      assert.equal(args[0], 'view', 'keep the unscoped installation when npm cannot be read');
      return { status: 0, stdout: '[]' };
    },
  }, { skillsInstall: { syncOwnedUserSkills: () => ({ updated: [] }), findSkills: () => [] }, hostInstallWarnings: null });
  assert.equal(unreadable.exitCode, 1);

  const calls = [];
  let syncedRoot = null;
  let out = '', err = '';
  const res = await runSetupCliUpdate(
    {
      packageRoot: pkgRoot,
      env,
      stdout: { write: s => { out += s; } },
      stderr: { write: s => { err += s; } },
      fetchImpl: async () => ({ ok: true, json: async () => [{ tag_name: 'v0.2.0', draft: false, prerelease: false }] }),
      spawnSyncImpl: (cmd, args, opts) => {
        calls.push({ cmd, args, env: opts?.env });
        if (args[0] === 'view') return { status: 0, stdout: JSON.stringify('0.2.0') };
        if (args[0] === 'uninstall') {
          rmSync(join(voltaHome, 'tools/image/packages/pdd'), { recursive: true, force: true });
          return { status: 0, stdout: 'removed 1 package\n', stderr: '' };
        }
        mkdirSync(join(scopedRoot, 'bin'), { recursive: true });
        writeFileSync(join(scopedRoot, 'bin/pdd.mjs'), '#!/usr/bin/env node\n');
        writeFileSync(join(scopedRoot, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.2.0', bin: { pdd: 'bin/pdd.mjs' } }));
        return { status: 0, stdout: 'added 1 package\n', stderr: '' };
      },
    },
    {
      skillsInstall: {
        syncOwnedUserSkills: ({ packageRoot }) => { syncedRoot = packageRoot; return { updated: [] }; },
        findSkills: () => [],
      },
    },
  );
  assert.equal(res.exitCode, 0, err);
  assert.equal(res.cliUpdated, true);
  assert.deepEqual(calls.map(call => call.args[0]), ['view', 'uninstall', 'install']);
  calls.shift();
  assert.equal(calls[0].cmd, join(voltaHome, 'bin', 'npm'));
  assert.deepEqual(calls[0].args, ['uninstall', '-g', '--ignore-scripts', '--no-audit', '--no-fund', 'pdd']);
  assert.equal(calls[1].cmd, join(voltaHome, 'bin', 'npm'));
  assert.deepEqual(calls[1].args, ['install', '-g', '--ignore-scripts', '--no-audit', '--no-fund', '@promptdriven/pdd@0.2.0']);
  for (const call of calls) {
    assert.equal(call.args.includes('--prefix'), false);
    assert.equal('_VOLTA_TOOL_RECURSION' in call.env, false);
    assert.equal('VOLTA_UNSAFE_GLOBAL' in call.env, false);
    assert.equal('npm_config_prefix' in call.env, false);
    assert.equal(call.env.VOLTA_HOME, voltaHome);
  }
  assert.equal(syncedRoot, scopedRoot, 'targetPkgRoot re-resolved to scoped packages/@promptdriven/pdd');
  assert.match(out, /Updated pdd 0\.2\.0 -> 0\.2\.0/);

  // Failure recovery messages under Volta must NEVER contain `--prefix`.
  let failErr = '';
  const failRes = await runSetupCliUpdate(
    {
      packageRoot: scopedRoot,
      env,
      stdout: { write() {} },
      stderr: { write: s => { failErr += s; } },
      fetchImpl: async () => ({ ok: true, json: async () => [{ tag_name: 'v0.3.0', draft: false, prerelease: false }] }),
      spawnSyncImpl: (_, args) => args[0] === 'view' ? { status: 0, stdout: JSON.stringify('0.3.0') }
        : { status: 1, stdout: '', stderr: 'npm error code EEXIST\nFile exists' },
    },
    { skillsInstall: { syncOwnedUserSkills: () => ({ updated: [] }), findSkills: () => [] } },
  );
  assert.equal(failRes.exitCode, 1);
  assert.doesNotMatch(failErr, /--prefix/);
  assert.match(failErr, /npm install -g --ignore-scripts @promptdriven\/pdd@0\.3\.0 && pdd setup/);
});

test('#3628/#3645 runCliUpdate updates Volta installs without --prefix, scrubs env, and delegates setup --update to newly installed binary', async t => {
  const { voltaHome, home, stateDir, pkgRoot: scopedRoot } = makeVoltaFixture(t, { packageName: '@promptdriven/pdd', version: '0.2.0' });

  // runSetupCliUpdate on scoped Volta install delegates `setup --update` with scrubbed Volta env + Volta-safe failure text.
  const cliCalls = [];
  let cliOut = '', cliErr = '';
  const cliOk = await runSetupCliUpdate(
    {
      packageRoot: scopedRoot,
      env: { HOME: home, PDD_STATE_DIR: stateDir, _VOLTA_TOOL_RECURSION: '1', VOLTA_UNSAFE_GLOBAL: '1', npm_config_prefix: '/bad' },
      stdout: { write: s => { cliOut += s; } },
      stderr: { write: s => { cliErr += s; } },
      fetchImpl: async () => ({ ok: true, json: async () => [{ tag_name: 'v0.3.0', draft: false, prerelease: false }] }),
      spawnSyncImpl: (cmd, args, opts) => {
        cliCalls.push({ cmd, args, env: opts?.env });
        if (args[0] === 'view') return { status: 0, stdout: JSON.stringify('0.3.0') };
        if (args[0] === 'install') {
          writeFileSync(join(scopedRoot, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.3.0', bin: { pdd: 'bin/pdd.mjs' } }));
        }
        return { status: 0, stdout: '', stderr: '' };
      },
    },
  );
  assert.equal(cliOk.exitCode, 0, cliErr);
  assert.equal(cliCalls.length, 3);
  assert.equal(cliCalls.shift().args[0], 'view');
  assert.equal(cliCalls[0].cmd, join(voltaHome, 'bin', 'npm'));
  assert.equal(cliCalls[1].cmd, process.execPath);
  assert.deepEqual(cliCalls[1].args, [join(scopedRoot, 'bin/pdd.mjs'), 'setup', '--update']);
  for (const call of cliCalls) {
    assert.equal(call.args.includes('--prefix'), false);
    assert.equal('_VOLTA_TOOL_RECURSION' in call.env, false);
    assert.equal('VOLTA_UNSAFE_GLOBAL' in call.env, false);
    assert.equal('npm_config_prefix' in call.env, false);
    assert.equal(call.env.VOLTA_HOME, voltaHome);
  }

  // Registry lookup failures leave the Volta installation in place.
  let failErr = '';
  const cliFail = await runSetupCliUpdate(
    {
      packageRoot: scopedRoot,
      env: { HOME: home, PDD_STATE_DIR: stateDir, _VOLTA_TOOL_RECURSION: '1', VOLTA_UNSAFE_GLOBAL: '1', npm_config_prefix: '/bad' },
      stdout: { write() {} },
      stderr: { write: s => { failErr += s; } },
      fetchImpl: async () => ({ ok: true, json: async () => [{ tag_name: 'v0.4.0', draft: false, prerelease: false }] }),
      spawnSyncImpl: () => ({ status: 1, stdout: '', stderr: 'network timeout' }),
    },
  );
  assert.equal(cliFail.exitCode, 1);
  assert.doesNotMatch(failErr, /--prefix/);
  assert.match(failErr, /npm registry.*network timeout/);
  assert.doesNotMatch(failErr, /github:/);

  // Security & reliability guards:
  // 1. resolveInstalledBinEntry rejects `..` traversal, absolute paths, and escaping symlinks.
  const { symlinkSync } = await import('node:fs');
  const secDir = tempDir(t, 'pdd-bin-sec-');
  const evilFile = join(secDir, 'evil.mjs');
  writeFileSync(evilFile, '#!/usr/bin/env node\n');
  const travPkg = join(secDir, 'pkg');
  mkdirSync(join(travPkg, 'bin'), { recursive: true });
  writeFileSync(join(travPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.1.50', bin: { pdd: '../evil.mjs' } }));
  assert.equal(resolveInstalledBinEntry(travPkg), null, 'must reject ../ traversal in package.json bin');
  writeFileSync(join(travPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.1.50', bin: { pdd: evilFile } }));
  assert.equal(resolveInstalledBinEntry(travPkg), null, 'must reject absolute path in package.json bin');
  writeFileSync(join(travPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.1.50', bin: { pdd: 'bin/pdd.mjs' } }));
  symlinkSync(evilFile, join(travPkg, 'bin/pdd.mjs'));
  assert.equal(resolveInstalledBinEntry(travPkg), null, 'must reject symlink escaping pkgRoot');

  // 2. Signal-killed child (`status: null, signal: 'SIGKILL'`) fails with exitCode 1 (never treated as 0).
  let sigErr = '';
  const sigRes = await runSetupCliUpdate({
    packageRoot: scopedRoot,
    env: { HOME: home, PDD_STATE_DIR: stateDir },
    stdout: { write() {} },
    stderr: { write: s => { sigErr += s; } },
    fetchImpl: async () => ({ ok: true, json: async () => [{ tag_name: 'v0.3.0', draft: false, prerelease: false }] }),
    spawnSyncImpl: () => ({ status: null, signal: 'SIGKILL', stdout: '', stderr: '' }),
  });
  assert.equal(sigRes.exitCode, 1);
  assert.match(sigErr, /killed by SIGKILL/);
});

const GIT_SPEC_MATRIX = [
  // Hosted Git shortcuts (valid)
  ['github:promptdriven/pdd', true],
  ['github:promptdriven/pdd#v0.1.56', true],
  ['github:promptdriven/pdd#0123456789abcdef0123456789abcdef01234567', true],
  ['github:promptdriven/pdd#semver:^0.1.0', true],
  ['github:promptdriven/pdd#semver:>=0.1.0', true],
  ['github:promptdriven/pdd#path:packages/cli', true],
  ['github:promptdriven/pdd.git#main', true],
  ['GITHUB:promptdriven/pdd#main', true],
  ['gitlab:org/repo', true],
  ['gitlab:org/sub/repo#v1.0.0', true],
  ['bitbucket:org/repo', true],
  ['bitbucket:org/repo#main', true],
  ['gist:1234567890abcdef', true],
  ['gist:user/1234567890abcdef', true],
  ['gist:1234567890abcdef#abc123', true],
  ['sourcehut:~user/repo', true],
  ['sourcehut:~user/repo#main', true],

  // Bare GitHub shorthand (valid)
  ['promptdriven/pdd', true],
  ['promptdriven/pdd#v0.1.56', true],
  ['promptdriven/pdd.git', true],
  ['promptdriven/pdd.git#main', true],

  // Explicit Git transport URLs (valid)
  ['git://github.com/promptdriven/pdd.git', true],
  ['git://github.com/promptdriven/pdd#main', true],
  ['git+https://github.com/promptdriven/pdd.git', true],
  ['git+https://github.com/promptdriven/pdd.git#v0.1.56', true],
  ['git+https://github.com/promptdriven/pdd', true],
  ['GIT+HTTPS://GITHUB.COM/promptdriven/pdd.git', true],
  ['git+http://git.example.com/org/repo.git', true],
  ['git+ssh://git@github.com/promptdriven/pdd.git', true],
  ['git+ssh://git@github.com:promptdriven/pdd.git#main', true],
  ['git+ssh://git@git.corp.example:2222/org/repo', true],
  ['git+ssh://user:pass@github.com/promptdriven/pdd.git', true],
  ['git+file:///tmp/my-repo', true],
  ['git+file:///tmp/my-repo.git#main', true],
  ['git+ftp://git.example.com/org/repo.git', true],
  ['git+rsync://git.example.com/org/repo.git', true],
  ['ssh://git@github.com/promptdriven/pdd', true],
  ['ssh://git@github.com/promptdriven/pdd#main', true],
  ['ssh://git@git.corp.example:2222/org/repo', true],
  ['ssh://git@git.corp.example:2222/org/repo.git#v1', true],

  // SCP-style Git specs (valid)
  ['git@github.com:promptdriven/pdd', true],
  ['git@github.com:promptdriven/pdd.git', true],
  ['git@github.com:promptdriven/pdd#v0.1.56', true],
  ['git@github.com:promptdriven/pdd.git#v0.1.56', true],
  ['git@gitlab.com:org/sub/repo', true],
  ['git@bitbucket.org:org/repo', true],
  ['git@git.internal.corp.example:org/repo', true],
  ['git@git.internal.corp.example:org/repo.git#main', true],
  ['deploy@git.corp.example:repo.git', true],

  // HTTP/HTTPS Git host URLs without .git & arbitrary .git URLs (valid)
  ['https://github.com/promptdriven/pdd', true],
  ['https://github.com/promptdriven/pdd#main', true],
  ['https://www.github.com/promptdriven/pdd', true],
  ['https://github.com/promptdriven/pdd/tree/main', true],
  ['https://github.com/promptdriven/pdd/tree/release/v1', true],
  ['https://github.com/promptdriven/pdd.git', true],
  ['https://github.com/promptdriven/pdd.git/', true],
  ['https://github.com/promptdriven/pdd.git#main', true],
  ['http://github.com/promptdriven/pdd', true],
  ['https://gitlab.com/org/repo', true],
  ['https://www.gitlab.com/org/repo', true],
  ['https://gitlab.com/org/sub/repo#main', true],
  ['https://gitlab.com/org/repo/-/tree/main', true],
  ['https://bitbucket.org/org/repo', true],
  ['https://www.bitbucket.org/org/repo', true],
  ['https://bitbucket.org/org/repo/src/main', true],
  ['https://gist.github.com/1234567890', true],
  ['https://gist.github.com/user/1234567890', true],
  ['https://git.sr.ht/~user/repo', true],
  ['https://git.sr.ht/~user/repo/tree/main', true],
  ['https://git.corp.example/org/repo.git', true],
  ['https://git.corp.example:8443/org/repo.git/', true],
  ['http://git.corp.example/org/repo.git#v2', true],
  ['https://127.0.0.1/org/repo.git', true],
  ['https://[::1]/org/repo.git', true],
  ['git+https://[2001:db8::1]:8443/org/repo.git', true],
  ['https://xn--bcher-kva.example/org/repo.git', true],
  ['git+ssh://git@github.com:٢٢/org/repo', true],

  // Named package Git specs (valid)
  ['@promptdriven/pdd@github:promptdriven/pdd#v0.1.56', true],
  ['pdd@github:promptdriven/pdd#v0.1.56', true],
  ['pdd@git+https://github.com/promptdriven/pdd.git', true],

  // Registry package specs including *.git package names (MUST be false)
  ['@promptdriven/pdd', false],
  ['@promptdriven/pdd@0.1.56', false],
  ['@promptdriven/pdd@latest', false],
  ['@promptdriven/pdd@^0.1.56', false],
  ['pdd', false],
  ['pdd@0.1.56', false],
  ['my-tool.git', false],
  ['@scope/tool.git', false],
  ['@scope/tool.git@1.0.0', false],
  ['npm:@promptdriven/pdd@0.1.56', false],
  ['workspace:*', false],
  ['link:../repo.git', false],

  // Local file: and filesystem paths ending in .git (MUST be false)
  ['file:./repo.git', false],
  ['file:../repo.git', false],
  ['file:///tmp/repo.git', false],
  ['FILE:///tmp/repo.git', false],
  ['./repo.git', false],
  ['../repo.git', false],
  ['/tmp/repo.git', false],
  ['~/repo.git', false],
  ['C:/repo.git', false],
  ['a/b/c', false],
  ['dist/pkg.tgz', false],
  ['dist/pkg.tar.gz', false],

  // Non-Git HTTP/HTTPS tarball & web URLs (MUST be false)
  ['https://registry.npmjs.org/@promptdriven/pdd/-/pdd-0.1.56.tgz', false],
  ['https://example.com/pkg.tgz', false],
  ['https://example.com/pkg.tar.gz', false],
  ['https://example.com/org/repo', false],
  ['https://example.com/.git', false],
  ['https://github.com/promptdriven', false],
  ['https://github.com/promptdriven/pdd/archive/refs/tags/v0.1.56.tar.gz', false],
  ['https://github.com/promptdriven/pdd/releases/download/v0.1.56/pdd.tgz', false],
  ['https://github.com/promptdriven/pdd/issues/3734', false],
  ['https://github.com/promptdriven/pdd/blob/main/package.json', false],
  ['https://github.com/promptdriven/pdd/tree/', false],
  ['https://github.com/promptdriven/pdd/..', false],
  ['https://codeload.github.com/promptdriven/pdd/tar.gz/main', false],
  ['https://gitlab.com/org/repo/-/archive/main/repo-main.tar.gz', false],
  ['https://gitlab.com/org/repo/repository/archive.tar.gz', false],
  ['https://gitlab.com/org/repo/-/issues/1', false],
  ['https://gitlab.com/org/repo/-/tree/', false],
  ['https://bitbucket.org/org/repo/get/main.tar.gz', false],
  ['https://bitbucket.org/org/repo/src/', false],
  ['https://gist.github.com/user/1234567890/raw/index.js', false],
  ['https://git.sr.ht/~user/repo/archive/main.tar.gz', false],
  ['https://github.com/promptdriven/pdd?tab=readme-ov-file', false],

  // Hostile / CLI flag smuggling / malformed specs (MUST be false)
  ['--registry=https://evil.example/repo.git', false],
  ['--allow-git=all', false],
  ['-github:promptdriven/pdd', false],
  ['github:', false],
  ['github:#main', false],
  ['github:onlyone', false],
  ['github:org/', false],
  ['github:/org/repo', false],
  ['github:org/repo/extra', false],
  ['github:org/repo#', false],
  ['github:foo --evil', false],
  ['github:promptdriven/pdd --registry=https://evil.example', false],
  ['github:promptdriven/pdd#v1; rm -rf /', false],
  ['github:promptdriven/pdd#v1;id', false],
  ['github:promptdriven/pdd#v1\nrm -rf /', false],
  ['github:promptdriven/pdd#v1\r\n--evil', false],
  ['github:promptdriven/pdd#v1\u0000evil', false],
  ['github:promptdriven/pdd#$(id)', false],
  ['github:promptdriven/pdd#`id`', false],
  ['github:promptdriven/pdd#v1|cat', false],
  ['github:promptdriven/pdd#v1&id', false],
  [' github:promptdriven/pdd', false],
  ['github:promptdriven/pdd ', false],
  ['git://', false],
  ['git://github.com', false],
  ['git+https://', false],
  ['git+https://github.com', false],
  ['git+file://', false],
  ['git+file:///', false],
  ['ssh://', false],
  ['ssh://git@github.com', false],
  ['git+unknown://github.com/org/repo', false],
  ['git@github.com:', false],
  ['user@example.com:8080', false],
  ['user@example.com', false],
  ['@promptdriven/pdd@file:./repo.git', false],
  ['@promptdriven/pdd@--registry=https://evil.example/repo.git', false],
  ['github:promptdriven/pdd#\ufeffmain', false],
  ['https://a..b/org/repo.git', false],
  ['git+https://a..b/org/repo', false],
  ['https://cafe.babe./org/repo.git', false],
  ['https://.cafe/org/repo.git', false],
  ['https://127.0.0.256/org/repo.git', false],
  ['git+https://127.0.0.256/org/repo', false],
  ['https://127.1/org/repo.git', false],
  ['https://0177.0.0.1/org/repo.git', false],
  ['https://[1::2::3]/org/repo.git', false],
  ['https://bücher.example/org/repo.git', false],
  ['https://user:p@ss@github.com/org/repo', false],
  ['https://123@[:::]:22@scope/pkg.git', false],
  ['git+ssh://git@a..b:org/repo', false],
  ['git+ssh://git@github.com:22:org/repo', false],
  ['git+https://github.com/org/repo.tgz', false],
  ['git+file:///tmp/repo.tgz', false],
  ['git@127.0.0.256:org/repo', false],
  ['', false],
  ['   ', false],
];

test('#3734 hardened isGitInstallSpec matrix, npmCommandForInstall, and formatNpmInstallCommand', () => {
  for (const [spec, expected] of GIT_SPEC_MATRIX) {
    assert.equal(isGitInstallSpec(spec), expected, `isGitInstallSpec(${JSON.stringify(spec)})`);
  }
  for (const nonString of [undefined, null, 0, 123, true, {}, []]) {
    assert.equal(isGitInstallSpec(nonString), false, `non-string ${String(nonString)}`);
  }

  const volta = { kind: 'volta', npmBin: '/v/bin/npm', voltaHome: '/v', prefix: '/v' };
  const classic = { kind: 'npm-global', prefix: '/opt/npm' };
  const git = 'github:promptdriven/pdd#0123456789abcdef0123456789abcdef01234567';

  assert.deepEqual(
    npmCommandForInstall(volta, 'install', git, {}).args,
    ['install', '-g', '--ignore-scripts', '--allow-git=root', '--no-audit', '--no-fund', git],
  );
  assert.deepEqual(
    npmCommandForInstall(classic, 'install', git, {}).args,
    ['install', '-g', '--prefix', '/opt/npm', '--ignore-scripts', '--allow-git=root', '--no-audit', '--no-fund', git],
  );

  for (const install of [volta, classic]) {
    for (const nonGit of ['@promptdriven/pdd@0.1.56', 'pdd', 'my-tool.git', '@scope/tool.git', '--registry=https://evil.example/repo.git']) {
      assert.equal(
        npmCommandForInstall(install, 'install', nonGit, {}).args.some(a => a.startsWith('--allow-git')),
        false,
        `non-git spec ${nonGit} must not pass --allow-git`,
      );
      assert.doesNotMatch(formatNpmInstallCommand(install, nonGit), /--allow-git/);
    }
    // uninstall must never receive --allow-git even if given a Git spec.
    assert.equal(
      npmCommandForInstall(install, 'uninstall', git, {}).args.some(a => a.startsWith('--allow-git')),
      false,
    );
    assert.equal(
      npmCommandForInstall(install, 'uninstall', 'pdd', {}).args.some(a => a.startsWith('--allow-git')),
      false,
    );
  }

  assert.equal(formatNpmInstallCommand(volta, git), `npm install -g --ignore-scripts --allow-git=root ${git}`);
  assert.equal(formatNpmInstallCommand(classic, git), `npm install -g --prefix '/opt/npm' --ignore-scripts --allow-git=root ${git}`);
  assert.equal(formatNpmInstallCommand(volta, '@promptdriven/pdd@0.1.56'), 'npm install -g --ignore-scripts @promptdriven/pdd@0.1.56');
  assert.equal(formatNpmInstallCommand(classic, '@promptdriven/pdd@0.1.56'), "npm install -g --prefix '/opt/npm' --ignore-scripts @promptdriven/pdd@0.1.56");

  // Shell-special or hostile specs are single-quoted in printed commands.
  assert.equal(
    formatNpmInstallCommand(volta, 'github:promptdriven/pdd#semver:^0.1.0'),
    "npm install -g --ignore-scripts --allow-git=root 'github:promptdriven/pdd#semver:^0.1.0'",
  );
  assert.equal(
    formatNpmInstallCommand(volta, 'github:promptdriven/pdd#v1; rm -rf /'),
    "npm install -g --ignore-scripts 'github:promptdriven/pdd#v1; rm -rf /'",
  );
});

test('#3734 pdd-cli Python wrapper matches JS Git-spec classifier, passes --allow-git=root only on Git fallbacks, and writes zero __pycache__', t => {
  const py = findPython3();
  if (!py) {
    t.skip('python3 not available in test environment');
    return;
  }
  const dir = tempDir(t, 'pdd-3734-py-');
  const pythonRoot = join(REPO_ROOT, 'python');
  const pycacheDir = join(pythonRoot, 'pdd_cli', '__pycache__');
  const log = join(dir, 'npm.log');
  const npmFailBin = join(dir, 'npm-fail');
  const npmEallowgitBin = join(dir, 'npm-eallowgit');

  // Fake npm #1: always fails while logging every argv invocation cleanly.
  writeFileSync(
    npmFailBin,
    `#!${process.execPath}\nimport { appendFileSync } from 'node:fs';\nappendFileSync(${JSON.stringify(log)}, JSON.stringify(process.argv.slice(2)) + '\\n');\nprocess.exit(1);\n`,
    { mode: 0o755 },
  );

  // Fake npm #2: simulates npm 12+ where registry fails, github: without --allow-git=root fails EALLOWGIT,
  // and github: with --allow-git=root succeeds by installing bin/pdd.mjs into --prefix.
  writeFileSync(
    npmEallowgitBin,
    [
      `#!${process.execPath}`,
      "import { chmodSync, mkdirSync, writeFileSync } from 'node:fs';",
      "import { join } from 'node:path';",
      'const args = process.argv.slice(2);',
      'const spec = args[args.length - 1];',
      'if (spec.startsWith("@promptdriven/pdd@")) { console.error("registry unavailable"); process.exit(1); }',
      'if (!args.includes("--allow-git=root")) { console.error("npm error code EALLOWGIT"); process.exit(1); }',
      'const prefix = args[args.indexOf("--prefix") + 1];',
      'const ver = spec.split("#v")[1] || spec.split("#alpha-v")[1];',
      "const pkgDir = join(prefix, 'node_modules', '@promptdriven', 'pdd');",
      "mkdirSync(join(pkgDir, 'bin'), { recursive: true });",
      "writeFileSync(join(pkgDir, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: ver }));",
      "const entry = join(pkgDir, 'bin', 'pdd.mjs');",
      "writeFileSync(entry, '#!/usr/bin/env node\\n');",
      'chmodSync(entry, 0o755);',
    ].join('\n') + '\n',
    { mode: 0o755 },
  );

  const matrixJson = JSON.stringify(GIT_SPEC_MATRIX);
  const pyScript = [
    'import json, sys',
    'from pathlib import Path',
    `sys.path.insert(0, ${JSON.stringify(pythonRoot)})`,
    'from pdd_cli.cli import _install_into_cache, _is_git_install_spec',
    `matrix = json.loads(${JSON.stringify(matrixJson)})`,
    'mismatches = []',
    'for spec, expected in matrix:',
    '    got = _is_git_install_spec(spec)',
    '    if got is not expected:',
    '        mismatches.append((spec, expected, got))',
    'for non_str in (None, 0, 123, True, [], {}):',
    '    if _is_git_install_spec(non_str) is not False:',
    '        mismatches.append((repr(non_str), False, True))',
    'assert not mismatches, f"Python/JS classifier parity mismatches: {mismatches}"',
    'cache_fail = Path(sys.argv[1])',
    'cache_ok = Path(sys.argv[2])',
    `for ver in ("0.1.56", "0.1.56-alpha.1"):`,
    `    entry, _ = _install_into_cache(ver, cache_fail / ver, {"PDD_NPM_BIN": ${JSON.stringify(npmFailBin)}, "PATH": ""})`,
    '    assert entry is None',
    `ok_entry, ok_err = _install_into_cache("0.1.56", cache_ok, {"PDD_NPM_BIN": ${JSON.stringify(npmEallowgitBin)}, "PATH": ""})`,
    'assert ok_entry is not None and ok_entry.is_file(), f"expected fallback install under npm 12+ EALLOWGIT simulation: {ok_err}"',
  ].join('\n');

  const res = spawnSync(py, ['-B', '-I', '-c', pyScript, join(dir, 'cache-fail'), join(dir, 'cache-ok')], {
    env: PY_NO_BYTECODE_ENV,
    encoding: 'utf8',
  });
  assert.equal(res.status, 0, res.stderr || res.stdout);

  const invocations = readFileSync(log, 'utf8').trim().split('\n').map(line => JSON.parse(line));
  assert.equal(invocations.length, 6);
  for (const [offset, ver] of [[0, '0.1.56'], [3, '0.1.56-alpha.1']]) {
    const [reg, tagV, tagAlpha] = invocations.slice(offset, offset + 3);
    assert.equal(reg.at(-1), `@promptdriven/pdd@${ver}`);
    assert.equal(reg.some(a => a.startsWith('--allow-git')), false, `registry attempt for ${ver} must not pass --allow-git`);
    assert.equal(tagV.at(-1), `github:promptdriven/pdd#v${ver}`);
    assert.ok(tagV.includes('--allow-git=root'), `v${ver} fallback must pass --allow-git=root`);
    assert.equal(tagAlpha.at(-1), `github:promptdriven/pdd#alpha-v${ver}`);
    assert.ok(tagAlpha.includes('--allow-git=root'), `alpha-v${ver} fallback must pass --allow-git=root`);
  }

  assert.equal(existsSync(pycacheDir), false, 'Python subprocess test must not leave python/pdd_cli/__pycache__ in repo working tree');
});
