import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawn, spawnSync } from 'node:child_process';
import { chmodSync, cpSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  checkVersionParity,
  normalizeReleaseTag,
  npmDistTagForVersion,
  readPyprojectVersion,
  readPythonInitVersion,
  setReleaseVersion,
  syncPypiVersion,
  toPep440Version,
} from '../scripts/sync-pypi-version.mjs';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const syncScript = join(root, 'scripts', 'sync-pypi-version.mjs');
const PY_NO_BYTECODE_ENV = { ...process.env, PYTHONDONTWRITEBYTECODE: '1' };

function findPython3() {
  for (const cmd of ['python3', 'python']) {
    const res = spawnSync(cmd, ['-B', '-c', 'import sys; print(sys.executable)'], {
      env: PY_NO_BYTECODE_ENV,
      encoding: 'utf8',
    });
    if (!res.error && res.status === 0 && res.stdout.trim()) return res.stdout.trim();
  }
  return null;
}

test('#3498 package.json, python/pyproject.toml, and python/pdd_cli/__init__.py stay on the exact same version and explicit package layout', () => {
  const pkg = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'));
  const pyproject = readFileSync(join(root, 'python', 'pyproject.toml'), 'utf8');
  const pyInit = readFileSync(join(root, 'python', 'pdd_cli', '__init__.py'), 'utf8');

  assert.equal(pkg.name, '@promptdriven/pdd');
  assert.equal(pkg.publishConfig?.access, 'public');
  assert.equal(pkg.private, undefined);
  assert.match(pkg.scripts?.version ?? '', /sync-pypi-version\.mjs/);
  assert.match(pyproject, /^requires\s*=\s*\["setuptools>=77",\s*"wheel"\]/m);
  assert.match(pyproject, /^name\s*=\s*"pdd-cli"/m);
  assert.match(pyproject, /^license\s*=\s*"MIT"/m);
  assert.match(pyproject, /^pdd\s*=\s*"pdd_cli\.cli:main"/m);
  assert.match(pyproject, /^pdd-codex\s*=\s*"pdd_cli\.cli:main_codex"/m);
  assert.match(pyproject, /^pdd-claude\s*=\s*"pdd_cli\.cli:main_claude"/m);
  assert.match(pyproject, /^pdd-agy\s*=\s*"pdd_cli\.cli:main_agy"/m);
  assert.match(pyproject, /^\[tool\.setuptools\]\s*\npackages\s*=\s*\["pdd_cli"\]/m);
  assert.doesNotMatch(pyproject, /packages\.find/);

  assert.equal(readPyprojectVersion(pyproject), pkg.version);
  assert.equal(readPythonInitVersion(pyInit), pkg.version);

  const parity = checkVersionParity({ root, tag: `v${pkg.version}` });
  assert.equal(parity.ok, true, parity.problems.join('\n'));
  assert.equal(parity.version, pkg.version);
});

test('#3498 sync-pypi-version updates pyproject.toml + __init__.py on version bump and enforces release tag parity', t => {
  const sandbox = mkdtempSync(join(tmpdir(), 'pdd-pypi-sync-'));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));

  mkdirSync(join(sandbox, 'python', 'pdd_cli'), { recursive: true });
  cpSync(join(root, 'python', 'pyproject.toml'), join(sandbox, 'python', 'pyproject.toml'));
  cpSync(join(root, 'python', 'pdd_cli', '__init__.py'), join(sandbox, 'python', 'pdd_cli', '__init__.py'));
  writeFileSync(join(sandbox, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.2.99' }, null, 2) + '\n');

  const drift = spawnSync(process.execPath, [syncScript, '--check', '--root', sandbox], { encoding: 'utf8' });
  assert.equal(drift.status, 1);
  assert.match(drift.stderr, /0\.2\.99/);

  assert.equal(syncPypiVersion({ root: sandbox }), '0.2.99');

  for (const validTag of ['0.2.99', 'v0.2.99', 'alpha-v0.2.99', 'refs/tags/alpha-v0.2.99']) {
    assert.equal(normalizeReleaseTag(validTag), '0.2.99');
    const ok = spawnSync(process.execPath, [syncScript, '--check', '--root', sandbox, '--tag', validTag], { encoding: 'utf8' });
    assert.equal(ok.status, 0, ok.stderr);
  }

  for (const badTag of ['alpha-v0.2.98', 'v9.9.9', 'not-a-semver-tag']) {
    const bad = spawnSync(process.execPath, [syncScript, '--check', '--root', sandbox, '--tag', badTag], { encoding: 'utf8' });
    assert.equal(bad.status, 1);
  }

  // SemVer prereleases map to PEP 440 in Python and npm dist-tags while matching SemVer release tags.
  assert.equal(npmDistTagForVersion('0.1.37'), 'latest');
  assert.equal(npmDistTagForVersion('0.1.38-alpha.1'), 'alpha');
  assert.equal(npmDistTagForVersion('0.2.0-beta.1'), 'beta');
  assert.equal(npmDistTagForVersion('0.2.0-rc.1'), 'next');
  assert.equal(toPep440Version('0.1.37'), '0.1.37');
  assert.equal(toPep440Version('0.1.38-alpha.1'), '0.1.38a1');
  assert.equal(toPep440Version('0.2.0-beta.1'), '0.2.0b1');
  assert.equal(toPep440Version('0.2.0-rc.1'), '0.2.0rc1');
  assert.equal(toPep440Version('0.1.38-rc.2'), '0.1.38rc2');
  for (const [semver, pep440] of [['0.2.0-rc.1', '0.2.0rc1'], ['0.2.0-beta.1', '0.2.0b1'], ['0.2.0-alpha.1', '0.2.0a1']]) {
    writeFileSync(join(sandbox, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: semver }, null, 2) + '\n');
    assert.equal(syncPypiVersion({ root: sandbox }), pep440);
    assert.equal(readPyprojectVersion(readFileSync(join(sandbox, 'python', 'pyproject.toml'), 'utf8')), pep440);
    assert.equal(readPythonInitVersion(readFileSync(join(sandbox, 'python', 'pdd_cli', '__init__.py'), 'utf8')), pep440);
    const ok = spawnSync(process.execPath, [syncScript, '--check', '--root', sandbox, '--tag', `v${semver}`], { encoding: 'utf8' });
    assert.equal(ok.status, 0, ok.stderr);
  }
});

test('#3498 + #3677 release workflow builds once, verifies exact artifacts, publishes npm + PyPI behind one approval, and verifies live registries on Ubuntu + macOS', () => {
  const workflow = readFileSync(join(root, '.github', 'workflows', 'release.yml'), 'utf8');
  assert.match(workflow, /^\s*release:\s*\n\s*types:\s*\[published\]/m);
  assert.match(workflow, /^\s*workflow_dispatch:/m);
  assert.match(workflow, /INPUT_TAG#refs\/tags\//);
  assert.match(workflow, /\^\[A-Za-z0-9\._-\]\+\$/);
  assert.match(workflow, /sync-pypi-version\.mjs --check/);
  assert.match(workflow, /mkdir -p dist\/npm dist\/pypi[\s\S]*npm pack --ignore-scripts --pack-destination dist\/npm/);
  assert.match(workflow, /actions\/upload-artifact@v\d+/);
  assert.match(workflow, /actions\/download-artifact@v\d+/);
  assert.match(workflow, /evidence-run\.mjs --suite scripts\/evidence\/public\.suite\.mjs/);
  assert.match(workflow, /evidence-run\.mjs --suite scripts\/evidence\/wheel\.suite\.mjs/);
  assert.match(workflow, /test ! -s "\$smoke_dir\/ver\.err"/);
  assert.match(workflow, /pdd-codex" --pdd-help/);
  assert.match(workflow, /pdd-claude" --pdd-help/);
  assert.match(workflow, /lint --json/);
  // Separate `publish-npm` (automatic after verify) and `publish-pypi` (behind `environment: pypi-publish`), both using exact tested artifacts.
  assert.match(workflow, /^\s*publish-npm:\s*\n/m);
  assert.match(workflow, /^\s*publish-pypi:\s*\n[\s\S]*?environment:\s*pypi-publish/m);
  assert.match(workflow, /npm publish "\$tarball"[\s\S]*--access public --provenance --tag "\$DIST_TAG"/);
  assert.doesNotMatch(workflow, /ci-install\.mjs/);
  assert.match(workflow, /pypa\/gh-action-pypi-publish@release\/v1/);
  assert.match(workflow, /packages-dir:\s*dist\/pypi\//);
  assert.match(workflow, /password:\s*\$\{\{\s*secrets\.PYPI_API_TOKEN\s*\}\}[\s\S]*?attestations:\s*false/);
  assert.match(workflow, /verify-published-npm:/);
  assert.match(workflow, /verify-published-npm:[\s\S]*?Install live from npm, run expect checks, and verify real update[\s\S]*?GH_TOKEN:\s*\$\{\{\s*github\.token\s*\}\}/);
  assert.match(workflow, /verify-published-pypi:/);
  assert.match(workflow, /os:\s*\[ubuntu-latest,\s*macos-latest\]/);
  // #4373: readiness waits for PEP 691 JSON /simple/ and pip install retries with clean venv reset.
  assert.match(workflow, /verify-published-pypi:[\s\S]*?Accept: application\/vnd\.pypi\.simple\.v1\+json[\s\S]*?https:\/\/pypi\.org\/simple\/pdd-cli\//);
  assert.match(workflow, /verify-published-pypi:[\s\S]*?max_install_attempts=6[\s\S]*?rm -rf "\$smoke_dir\/venv"[\s\S]*?"\$smoke_dir\/venv\/bin\/pip" install --no-cache-dir --pre "pdd-cli==\$EXPECTED_PY_VERSION"[\s\S]*?if \[ "\$install_ok" -ne 1 \]/);
  assert.doesNotMatch(workflow, /uses:\s*[^\s@]+@[0-9a-f]{40}/, 'no new action SHA hash pins');
});

test('#3677 rc -> @next parity and 1-commit release/X.Y.Z promotion touch only version metadata', t => {
  const sandbox = mkdtempSync(join(tmpdir(), 'pdd-release-promote-'));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));

  mkdirSync(join(sandbox, 'python', 'pdd_cli'), { recursive: true });
  mkdirSync(join(sandbox, 'skills', 'pdd'), { recursive: true });
  mkdirSync(join(sandbox, 'src'), { recursive: true });
  writeFileSync(join(sandbox, 'package.json'), `${JSON.stringify({ name: '@promptdriven/pdd', version: '0.1.52' }, null, 2)}\n`);
  writeFileSync(join(sandbox, 'package-lock.json'), `${JSON.stringify({ name: '@promptdriven/pdd', version: '0.1.52', lockfileVersion: 3, packages: { '': { name: '@promptdriven/pdd', version: '0.1.52' } } }, null, 2)}\n`);
  cpSync(join(root, 'python', 'pyproject.toml'), join(sandbox, 'python', 'pyproject.toml'));
  cpSync(join(root, 'python', 'pdd_cli', '__init__.py'), join(sandbox, 'python', 'pdd_cli', '__init__.py'));
  writeFileSync(join(sandbox, 'skills', 'pdd', 'SKILL.md'), '---\nname: pdd\nmetadata:\n  pdd-skills: 0.1.52\n---\nbody\n');
  writeFileSync(join(sandbox, 'src', 'app.mjs'), 'export const shipped = "soaked-code";\n');

  const gitEnv = {
    ...process.env,
    GIT_AUTHOR_NAME: 'Release Bot',
    GIT_AUTHOR_EMAIL: 'release@example.test',
    GIT_COMMITTER_NAME: 'Release Bot',
    GIT_COMMITTER_EMAIL: 'release@example.test',
  };
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: sandbox, env: gitEnv });
  execFileSync('git', ['add', '.'], { cwd: sandbox, env: gitEnv });
  execFileSync('git', ['commit', '-qm', 'base 0.1.52'], { cwd: sandbox, env: gitEnv });

  // Step 1: Cut 0.1.53-rc.1 for @next soak.
  const rcSet = spawnSync(process.execPath, [syncScript, '--set', '0.1.53-rc.1', '--root', sandbox], { encoding: 'utf8' });
  assert.equal(rcSet.status, 0, rcSet.stderr);
  assert.equal(toPep440Version('0.1.53-rc.1'), '0.1.53rc1');
  assert.equal(npmDistTagForVersion('0.1.53-rc.1'), 'next');
  assert.equal(readPyprojectVersion(readFileSync(join(sandbox, 'python', 'pyproject.toml'), 'utf8')), '0.1.53rc1');
  assert.equal(readPythonInitVersion(readFileSync(join(sandbox, 'python', 'pdd_cli', '__init__.py'), 'utf8')), '0.1.53rc1');
  assert.match(readFileSync(join(sandbox, 'skills', 'pdd', 'SKILL.md'), 'utf8'), /pdd-skills: 0\.1\.53-rc\.1/);
  const rcCheck = spawnSync(process.execPath, [syncScript, '--check', '--root', sandbox, '--tag', 'alpha-v0.1.53-rc.1'], { encoding: 'utf8' });
  assert.equal(rcCheck.status, 0, rcCheck.stderr);
  execFileSync('git', ['add', '.'], { cwd: sandbox, env: gitEnv });
  execFileSync('git', ['commit', '-qm', 'chore: release 0.1.53-rc.1'], { cwd: sandbox, env: gitEnv });
  execFileSync('git', ['tag', 'alpha-v0.1.53-rc.1'], { cwd: sandbox, env: gitEnv });

  // Step 2: Promote from soaked rc tag on `release/0.1.53` branch (1 version-only commit).
  execFileSync('git', ['checkout', '-q', '-b', 'release/0.1.53', 'alpha-v0.1.53-rc.1'], { cwd: sandbox, env: gitEnv });
  const promoted = setReleaseVersion({ root: sandbox, version: '0.1.53' });
  assert.equal(promoted.version, '0.1.53');
  assert.equal(promoted.pyVersion, '0.1.53');
  assert.equal(npmDistTagForVersion('0.1.53'), 'latest');
  const stableCheck = spawnSync(process.execPath, [syncScript, '--check', '--root', sandbox, '--tag', 'alpha-v0.1.53'], { encoding: 'utf8' });
  assert.equal(stableCheck.status, 0, stableCheck.stderr);
  execFileSync('git', ['add', '.'], { cwd: sandbox, env: gitEnv });
  execFileSync('git', ['commit', '-qm', 'chore: promote 0.1.53 from alpha-v0.1.53-rc.1'], { cwd: sandbox, env: gitEnv });

  assert.equal(execFileSync('git', ['rev-list', '--count', 'alpha-v0.1.53-rc.1..HEAD'], { cwd: sandbox, env: gitEnv, encoding: 'utf8' }).trim(), '1');
  const changed = execFileSync('git', ['diff', '--name-only', 'alpha-v0.1.53-rc.1..HEAD'], { cwd: sandbox, env: gitEnv, encoding: 'utf8' }).trim().split('\n').sort();
  assert.deepEqual(changed, [
    'package-lock.json',
    'package.json',
    'python/pdd_cli/__init__.py',
    'python/pyproject.toml',
    'skills/pdd/SKILL.md',
  ]);
  assert.equal(readFileSync(join(sandbox, 'src', 'app.mjs'), 'utf8'), 'export const shipped = "soaked-code";\n');

  // Invalid versions fail closed.
  assert.throws(() => setReleaseVersion({ root: sandbox, version: 'not-a-version' }), /Invalid release version/);
});

test('version set and check cover every bundled skill in skills/ and the Rust setup assets', t => {
  const sandbox = mkdtempSync(join(tmpdir(), 'pdd-skill-versions-'));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));
  mkdirSync(join(sandbox, 'python', 'pdd_cli'), { recursive: true });
  writeFileSync(join(sandbox, 'package.json'), `${JSON.stringify({ name: '@promptdriven/pdd', version: '0.1.52' }, null, 2)}\n`);
  cpSync(join(root, 'python', 'pyproject.toml'), join(sandbox, 'python', 'pyproject.toml'));
  cpSync(join(root, 'python', 'pdd_cli', '__init__.py'), join(sandbox, 'python', 'pdd_cli', '__init__.py'));
  const skillFiles = ['pdd', 'autopilot'].flatMap(name => [
    join('skills', name, 'SKILL.md'),
    join('crates', 'pdd-setup', 'assets', 'skills', name, 'SKILL.md'),
  ]);
  for (const rel of skillFiles) {
    mkdirSync(dirname(join(sandbox, rel)), { recursive: true });
    writeFileSync(join(sandbox, rel), `---\nname: x\nmetadata:\n  pdd-skills: 0.1.52\n---\nbody\n`);
  }

  const result = setReleaseVersion({ root: sandbox, version: '0.1.53' });
  for (const rel of skillFiles) {
    assert.ok(result.updatedFiles.includes(rel), `${rel} listed as updated`);
    assert.match(readFileSync(join(sandbox, rel), 'utf8'), /^  pdd-skills: 0\.1\.53$/m, rel);
  }
  assert.equal(checkVersionParity({ root: sandbox }).ok, true);

  for (const stale of [skillFiles[2], skillFiles[3]]) {
    writeFileSync(join(sandbox, stale), '---\nname: x\nmetadata:\n  pdd-skills: 0.1.52\n---\nbody\n');
  }
  const parity = checkVersionParity({ root: sandbox });
  assert.equal(parity.ok, false);
  for (const stale of [skillFiles[2], skillFiles[3]]) {
    assert.ok(parity.problems.some(p => p.startsWith(stale) && p.includes('0.1.52')), parity.problems.join('\n'));
  }

  syncPypiVersion({ root: sandbox });
  assert.equal(checkVersionParity({ root: sandbox }).ok, true, 'plain sync repairs source and Rust asset copies');
});

function launcherSandbox(t, binaries) {
  const sandbox = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-pypi-launcher-')));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));
  cpSync(join(root, 'python', 'pdd_cli'), join(sandbox, 'pdd_cli'), { recursive: true, filter: src => !src.includes('__pycache__') });
  const binDir = join(sandbox, 'pdd_cli', '_bin');
  mkdirSync(binDir, { recursive: true });
  for (const [name, body] of Object.entries(binaries)) {
    writeFileSync(join(binDir, name), `#!/bin/sh\n${body}\n`);
    chmodSync(join(binDir, name), 0o755);
  }
  return sandbox;
}

function runLauncher(py, sandbox, code, args = []) {
  return spawnSync(py, ['-B', '-c', `import sys; sys.path.insert(0, ${JSON.stringify(sandbox)}); from pdd_cli import cli; ${code}`, ...args], {
    env: { ...PY_NO_BYTECODE_ENV, PDD_LAUNCHER: 'stale', PDD_PACKAGE_ROOT: '/stale' },
    encoding: 'utf8',
  });
}

test('PyPI launcher execs the bundled native binary for all 4 commands with PDD_LAUNCHER=pypi-native and the package root', { skip: process.platform === 'win32' }, t => {
  const py = findPython3();
  if (!py) return t.skip('python3 not available');
  const echo = 'echo "$(basename "$0") $* launcher=$PDD_LAUNCHER root=$PDD_PACKAGE_ROOT"';
  const sandbox = launcherSandbox(t, { pdd: echo, 'pdd-codex': echo, 'pdd-claude': echo, 'pdd-agy': echo });
  for (const [fn, command] of [['main', 'pdd'], ['main_codex', 'pdd-codex'], ['main_claude', 'pdd-claude'], ['main_agy', 'pdd-agy']]) {
    const res = runLauncher(py, sandbox, `raise SystemExit(cli.${fn}())`, ['--version', 'two words']);
    assert.equal(res.status, 0, res.stderr);
    assert.equal(res.stderr, '');
    assert.equal(res.stdout.trim(), `${command} --version two words launcher=pypi-native root=${join(sandbox, 'pdd_cli')}`);
  }
});

test('PyPI launcher passes exit codes and signals through on the exec and subprocess paths', { skip: process.platform === 'win32' }, t => {
  const py = findPython3();
  if (!py) return t.skip('python3 not available');
  const sandbox = launcherSandbox(t, { pdd: 'exit "${1:-0}"', 'pdd-agy': 'kill -TERM $$' });
  for (const code of ['0', '2', '7']) {
    assert.equal(runLauncher(py, sandbox, 'raise SystemExit(cli.main())', [code]).status, Number(code));
    const sub = runLauncher(py, sandbox, `print(cli.main([${JSON.stringify(code)}], {}))`);
    assert.equal(sub.stdout.trim(), code, sub.stderr);
  }
  const killed = runLauncher(py, sandbox, 'print(cli.main_agy([], {}))');
  assert.equal(killed.stdout.trim(), '143', killed.stderr);
});

const fakeTarget = (system, machine, extra = '') =>
  `cli.platform.system = lambda: ${JSON.stringify(system)}; cli.platform.machine = lambda: ${JSON.stringify(machine)}; ${extra}`;

test('PyPI fallback on an unsupported OS/CPU exits 1 and says how to build pdd with cargo for this release', t => {
  const py = findPython3();
  if (!py) return t.skip('python3 not available');
  const pkg = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'));
  const expectedCurrentTag = `v${pkg.version}`;
  const currentSandbox = launcherSandbox(t, {});
  const currentTag = runLauncher(py, currentSandbox, 'print(cli._release_tag())');
  assert.equal(currentTag.status, 0, currentTag.stderr);
  assert.equal(currentTag.stdout.trim(), expectedCurrentTag);
  const currentCli = runLauncher(py, currentSandbox, `${fakeTarget('FreeBSD', 'amd64')} raise SystemExit(cli.main(['--version']))`);
  assert.equal(currentCli.status, 1);
  assert.equal(currentCli.stdout, '');
  assert.ok(currentCli.stderr.includes('no native build for this platform (FreeBSD amd64)'), currentCli.stderr);
  assert.ok(
    currentCli.stderr.includes(`cargo install --locked --git https://github.com/promptdriven/pdd --tag ${expectedCurrentTag} pdd-cli pdd-accounts`),
    currentCli.stderr,
  );
  assert.ok(currentCli.stderr.includes('pip uninstall pdd-cli'), currentCli.stderr);
  assert.doesNotMatch(currentCli.stderr, /alpha-v/);

  // PermissionError/OSError probing uv-receipt.toml must never suppress Cargo fallback guidance.
  const permErr = runLauncher(
    py,
    currentSandbox,
    [
      fakeTarget('FreeBSD', 'amd64'),
      'def _deny(_self): raise PermissionError("permission denied")',
      'cli.Path.exists = _deny',
      "raise SystemExit(cli.main(['--version']))",
    ].join('\n'),
  );
  assert.equal(permErr.status, 1, permErr.stderr);
  assert.equal(permErr.stdout, '');
  assert.ok(
    permErr.stderr.includes(`cargo install --locked --git https://github.com/promptdriven/pdd --tag ${expectedCurrentTag} pdd-cli pdd-accounts`),
    permErr.stderr,
  );
  assert.ok(permErr.stderr.includes('pip uninstall pdd-cli'), permErr.stderr);
  assert.doesNotMatch(permErr.stderr, /alpha-v/);

  // Unsupported-platform uninstall hint matches the active tool manager (uv / pipx).
  const uvTool = join(currentSandbox, 'uv-tools', 'pdd-cli');
  mkdirSync(uvTool, { recursive: true });
  writeFileSync(join(uvTool, 'uv-receipt.toml'), '[tool]\n');
  const pipx = join(currentSandbox, '.local', 'pipx', 'venvs', 'pdd-cli');
  mkdirSync(pipx, { recursive: true });
  for (const [extra, uninstall] of [
    [`cli.sys.prefix = ${JSON.stringify(uvTool)};`, 'uv tool uninstall pdd-cli'],
    [
      `cli.sys.prefix = ${JSON.stringify(pipx)}; cli.Path.exists = lambda _self: (_ for _ in ()).throw(PermissionError("denied"));`,
      'pipx uninstall pdd-cli',
    ],
  ]) {
    const res = runLauncher(py, currentSandbox, `${fakeTarget('FreeBSD', 'amd64', extra)} raise SystemExit(cli.main(['--version']))`);
    assert.equal(res.status, 1);
    assert.equal(res.stdout, '');
    assert.ok(
      res.stderr.includes(`cargo install --locked --git https://github.com/promptdriven/pdd --tag ${expectedCurrentTag} pdd-cli pdd-accounts`),
      res.stderr,
    );
    assert.ok(res.stderr.includes(`Then run \`${uninstall}\``), res.stderr);
    assert.doesNotMatch(res.stderr, /alpha-v/);
  }

  const sandbox = launcherSandbox(t, { pdd: 'exit 0' });
  const targets = [['FreeBSD', 'amd64'], ['Linux', 'riscv64'], ['Windows', 'ARM64'], ['Linux', 'armv7l']];
  for (const [i, [version, tag]] of [
    ['0.2.10', 'v0.2.10'],
    ['0.1.66rc2', 'v0.1.66-rc.2'],
    ['0.2.0b1', 'v0.2.0-beta.1'],
    ['0.2.0a1', 'v0.2.0-alpha.1'],
  ].entries()) {
    writeFileSync(join(sandbox, 'pdd_cli', '__init__.py'), `__version__ = "${version}"\n`);
    const tagOut = runLauncher(py, sandbox, 'print(cli._release_tag())');
    assert.equal(tagOut.status, 0, tagOut.stderr);
    assert.equal(tagOut.stdout.trim(), tag);
    for (const fn of ['main_codex', 'main_agy']) {
      const [system, machine] = targets[(i + fn.length) % targets.length];
      const res = runLauncher(py, sandbox, `${fakeTarget(system, machine)} raise SystemExit(cli.${fn}())`);
      assert.equal(res.status, 1);
      assert.equal(res.stdout, '');
      assert.ok(res.stderr.includes(`no native build for this platform (${system} ${machine})`), res.stderr);
      assert.ok(res.stderr.includes(`cargo install --locked --git https://github.com/promptdriven/pdd --tag ${tag} pdd-cli pdd-accounts`), res.stderr);
      assert.ok(res.stderr.includes('pip uninstall pdd-cli'), res.stderr);
      assert.doesNotMatch(res.stderr, /alpha-v/);
    }
  }
});

test('PyPI fallback on a supported OS/CPU (old pip or 32-bit Python) exits 1 and says to upgrade pip and reinstall, not to use cargo', t => {
  const py = findPython3();
  if (!py) return t.skip('python3 not available');
  const sandbox = launcherSandbox(t, {}); // the fallback wheel has no _bin files
  const uvTool = join(sandbox, 'uv-tools', 'pdd-cli');
  mkdirSync(uvTool, { recursive: true });
  writeFileSync(join(uvTool, 'uv-receipt.toml'), '[tool]\n');
  const pipx = join(sandbox, '.local', 'pipx', 'venvs', 'pdd-cli');
  mkdirSync(pipx, { recursive: true });
  const executable = runLauncher(py, sandbox, 'print(cli.sys.executable)').stdout.trim();
  for (const [system, machine, extra, bits, fix] of [
    ['Linux', 'x86_64', '', '64-bit', executable],
    ['Linux', 'aarch64', `cli.sys.prefix = ${JSON.stringify(uvTool)};`, '64-bit', 'uv tool install --reinstall pdd-cli'],
    ['Darwin', 'arm64', `cli.sys.prefix = ${JSON.stringify(pipx)};`, '64-bit', 'pipx upgrade-shared && pipx reinstall pdd-cli'],
    ['Windows', 'AMD64', 'cli.sys.maxsize = 2**31 - 1; cli.sys.executable = "";', '32-bit', 'python3 -m pip'],
  ]) {
    const res = runLauncher(py, sandbox, `${fakeTarget(system, machine, extra)} raise SystemExit(cli.main())`);
    assert.equal(res.status, 1);
    assert.equal(res.stdout, '');
    assert.ok(res.stderr.includes(`pip installed the generic pdd-cli package`), res.stderr);
    assert.ok(res.stderr.includes(`${system} ${machine} has a native build (${bits} Python here)`), res.stderr);
    assert.ok(res.stderr.includes(fix), res.stderr);
    assert.doesNotMatch(res.stderr, /cargo install/);
  }
});

test('PyPI launcher lets Ctrl+C (SIGINT) reach the native child on the exec and subprocess paths', { skip: process.platform === 'win32' }, async t => {
  const py = findPython3();
  if (!py) return t.skip('python3 not available');
  const sandbox = launcherSandbox(t, { pdd: "trap 'echo got-sigint; exit 42' INT; echo ready; while :; do sleep 0.1; done" });
  for (const code of ['raise SystemExit(cli.main())', 'raise SystemExit(cli.main([], {}))']) {
    const child = spawn(py, ['-B', '-c', `import sys; sys.path.insert(0, ${JSON.stringify(sandbox)}); from pdd_cli import cli; ${code}`], {
      env: PY_NO_BYTECODE_ENV,
      detached: true,
    });
    let out = '';
    child.stdout.on('data', d => { out += d; });
    const exited = new Promise(done => child.on('exit', (status, signal) => done({ status, signal })));
    for (let i = 0; i < 100 && !out.includes('ready'); i += 1) await new Promise(r => setTimeout(r, 50));
    process.kill(-child.pid, 'SIGINT'); // Ctrl+C goes to the whole foreground process group.
    const timer = setTimeout(() => process.kill(-child.pid, 'SIGKILL'), 5000);
    const result = await exited;
    clearTimeout(timer);
    assert.deepEqual(result, { status: 42, signal: null }, `${code}: ${out}`);
    assert.match(out, /got-sigint/);
  }
  // A SIGINT landing right as waitpid reaps the child must not be turned into exit 0 by CPython's
  // KeyboardInterrupt -> ECHILD fallback, and the prior SIGINT handler must be restored afterwards.
  const raceBox = launcherSandbox(t, { pdd: 'exit 42' });
  const race = runLauncher(py, raceBox, [
    'import os, signal',
    'orig_waitpid = os.waitpid',
    'def waitpid_then_sigint(pid, flags):',
    '    res = orig_waitpid(pid, flags)',
    '    if res[0] == pid and flags == 0: os.kill(os.getpid(), signal.SIGINT)',
    '    return res',
    'os.waitpid = waitpid_then_sigint',
    'before = signal.getsignal(signal.SIGINT)',
    'rc = cli.main([], {})',
    'assert signal.getsignal(signal.SIGINT) is before',
    'raise SystemExit(rc)',
  ].join('\n'));
  assert.equal(race.status, 42, race.stderr);
  // Without a child trap, exec must still reset SIGINT to SIG_DFL so Ctrl+C stops the child (130).
  const defaultBox = launcherSandbox(t, { pdd: 'echo ready; exec sleep 10' });
  const child = spawn(py, ['-B', '-c', `import sys; sys.path.insert(0, ${JSON.stringify(defaultBox)}); from pdd_cli import cli; raise SystemExit(cli.main([], {}))`], {
    env: PY_NO_BYTECODE_ENV,
    detached: true,
  });
  let out = '';
  child.stdout.on('data', d => { out += d; });
  const exited = new Promise(done => child.on('exit', (status, signal) => done({ status, signal })));
  for (let i = 0; i < 100 && !out.includes('ready'); i += 1) await new Promise(r => setTimeout(r, 50));
  process.kill(-child.pid, 'SIGINT');
  const timer = setTimeout(() => process.kill(-child.pid, 'SIGKILL'), 5000);
  const res = await exited;
  clearTimeout(timer);
  assert.deepEqual(res, { status: 130, signal: null }, out);
});
