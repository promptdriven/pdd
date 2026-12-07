import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { chmodSync, cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  checkVersionParity,
  normalizeReleaseTag,
  readPyprojectVersion,
  readPythonInitVersion,
  resolveProductionDependencies,
  setReleaseVersion,
  stagePypiBundle,
  syncPypiVersion,
  toPep440Version,
} from '../scripts/sync-pypi-version.mjs';
import { npmDistTagForVersion } from '../scripts/publish-release.mjs';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const syncScript = join(root, 'scripts', 'sync-pypi-version.mjs');
const pythonPkgRoot = join(root, 'python');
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
  assert.match(pyproject, /^\[tool\.setuptools\]\s*\npackages\s*=\s*\["pdd_cli"\]/m);
  assert.doesNotMatch(pyproject, /packages\.find/);

  assert.equal(readPyprojectVersion(pyproject), pkg.version);
  assert.equal(readPythonInitVersion(pyInit), pkg.version);

  const parity = checkVersionParity({ root, tag: `alpha-v${pkg.version}` });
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

  // SemVer prereleases map to PEP 440 in Python while matching SemVer release tags.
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
  assert.match(workflow, /sync-pypi-version\.mjs --stage-bundle/);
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
  assert.match(workflow, /npm ci --ignore-scripts/);
  assert.doesNotMatch(workflow, /ci-install\.mjs/);
  assert.match(workflow, /pypa\/gh-action-pypi-publish@release\/v1/);
  assert.match(workflow, /packages-dir:\s*dist\/pypi\//);
  assert.match(workflow, /password:\s*\$\{\{\s*secrets\.PYPI_API_TOKEN\s*\}\}[\s\S]*?attestations:\s*false/);
  assert.match(workflow, /verify-published-npm:/);
  assert.match(workflow, /verify-published-npm:[\s\S]*?Install live from npm, run expect checks, and verify real update[\s\S]*?GH_TOKEN:\s*\$\{\{\s*github\.token\s*\}\}/);
  assert.match(workflow, /verify-published-pypi:/);
  assert.match(workflow, /os:\s*\[ubuntu-latest,\s*macos-latest\]/);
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

test('stagePypiBundle stages full resolved production npm dependency closure (scoped, hoisted, nested, cyclic, optional) and excludes devDependencies', t => {
  const sandbox = mkdtempSync(join(tmpdir(), 'pdd-pypi-closure-'));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));

  const writePkg = (relDir, manifest, indexSource) => {
    const abs = join(sandbox, relDir);
    mkdirSync(abs, { recursive: true });
    writeFileSync(join(abs, 'package.json'), `${JSON.stringify(manifest, null, 2)}\n`);
    if (indexSource !== undefined) writeFileSync(join(abs, 'index.mjs'), indexSource);
  };

  mkdirSync(join(sandbox, 'bin'), { recursive: true });
  mkdirSync(join(sandbox, 'python', 'pdd_cli'), { recursive: true });
  writeFileSync(
    join(sandbox, 'package.json'),
    `${JSON.stringify({
      name: '@promptdriven/pdd',
      version: '0.9.1',
      type: 'module',
      bin: {
        pdd: 'bin/pdd.mjs',
        'pdd-codex': 'bin/pdd-codex.mjs',
        'pdd-claude': 'bin/pdd-claude.mjs',
      },
      files: ['bin/'],
      dependencies: {
        '@scope/direct-dep': '1.0.0',
        'cycle-a': '1.0.0',
      },
      optionalDependencies: {
        'opt-present': '1.0.0',
        'opt-missing': '1.0.0',
      },
      devDependencies: {
        'dev-only-pkg': '1.0.0',
      },
    }, null, 2)}\n`,
  );
  writeFileSync(
    join(sandbox, 'bin', 'pdd.mjs'),
    [
      '#!/usr/bin/env node',
      'import { directValue } from "@scope/direct-dep";',
      'import { cycleA } from "cycle-a";',
      'import { optPresent } from "opt-present";',
      'if (process.argv[2] === "--version") { console.log("0.9.1"); process.exit(0); }',
      'console.log(JSON.stringify({ directValue, cycleA, optPresent }));',
    ].join('\n') + '\n',
    { mode: 0o755 },
  );
  writeFileSync(join(sandbox, 'bin', 'pdd-codex.mjs'), '#!/usr/bin/env node\nconsole.log("codex");\n', { mode: 0o644 });
  writeFileSync(join(sandbox, 'bin', 'pdd-claude.mjs'), '#!/usr/bin/env node\nconsole.log("claude");\n', { mode: 0o644 });
  writeFileSync(
    join(sandbox, 'python', 'pyproject.toml'),
    '[project]\nname = "pdd-cli"\nversion = "0.9.1"\n',
  );
  writeFileSync(join(sandbox, 'python', 'pdd_cli', '__init__.py'), '__version__ = "0.9.1"\n');

  writePkg(
    'node_modules/@scope/direct-dep',
    { name: '@scope/direct-dep', version: '1.0.0', type: 'module', main: 'index.mjs', dependencies: { 'hoisted-trans': '1.0.0', 'nested-trans': '1.0.0' } },
    'import { hoisted } from "hoisted-trans";\nimport { nested } from "nested-trans";\nexport const directValue = `${hoisted}+${nested}`;\n',
  );
  writePkg(
    'node_modules/hoisted-trans',
    { name: 'hoisted-trans', version: '1.0.0', type: 'module', main: 'index.mjs' },
    'export const hoisted = "hoisted-ok";\n',
  );
  writePkg(
    'node_modules/@scope/direct-dep/node_modules/nested-trans',
    { name: 'nested-trans', version: '1.0.0', type: 'module', main: 'index.mjs', dependencies: { '@scope/deep-trans': '1.0.0' } },
    'import { deep } from "@scope/deep-trans";\nexport const nested = `nested(${deep})`;\n',
  );
  writePkg(
    'node_modules/@scope/deep-trans',
    { name: '@scope/deep-trans', version: '1.0.0', type: 'module', main: 'index.mjs' },
    'export const deep = "deep-ok";\n',
  );
  writePkg(
    'node_modules/cycle-a',
    { name: 'cycle-a', version: '1.0.0', type: 'module', main: 'index.mjs', dependencies: { 'cycle-b': '1.0.0' } },
    'import { cycleB } from "cycle-b";\nexport const cycleA = `a->${cycleB}`;\n',
  );
  writePkg(
    'node_modules/cycle-b',
    { name: 'cycle-b', version: '1.0.0', type: 'module', main: 'index.mjs', dependencies: { 'cycle-a': '1.0.0' } },
    'export const cycleB = "b-ok";\n',
  );
  writePkg(
    'node_modules/opt-present',
    { name: 'opt-present', version: '1.0.0', type: 'module', main: 'index.mjs' },
    'export const optPresent = "opt-ok";\n',
  );
  writePkg(
    'node_modules/dev-only-pkg',
    { name: 'dev-only-pkg', version: '1.0.0', type: 'module', main: 'index.mjs' },
    'export const devOnly = true;\n',
  );

  const resolved = resolveProductionDependencies(sandbox).map(item => item.relPath);
  assert.deepEqual(resolved, [
    'node_modules/@scope/deep-trans',
    'node_modules/@scope/direct-dep',
    'node_modules/@scope/direct-dep/node_modules/nested-trans',
    'node_modules/cycle-a',
    'node_modules/cycle-b',
    'node_modules/hoisted-trans',
    'node_modules/opt-present',
  ]);

  const outBundle = join(sandbox, 'staged-bundle');
  stagePypiBundle({ root: sandbox, bundleDir: outBundle });
  assert.equal(existsSync(join(outBundle, 'node_modules', 'dev-only-pkg')), false, 'devDependencies must not be staged');
  assert.equal(existsSync(join(outBundle, 'node_modules', '@scope', 'deep-trans', 'index.mjs')), true);
  assert.equal(existsSync(join(outBundle, 'node_modules', '@scope', 'direct-dep', 'node_modules', 'nested-trans', 'index.mjs')), true);

  const probe = spawnSync(process.execPath, [join(outBundle, 'bin', 'pdd.mjs'), '--probe'], {
    cwd: tmpdir(),
    encoding: 'utf8',
  });
  assert.equal(probe.status, 0, probe.stderr);
  assert.deepEqual(JSON.parse(probe.stdout.trim()), {
    directValue: 'hoisted-ok+nested(deep-ok)',
    cycleA: 'a->b-ok',
    optPresent: 'opt-ok',
  });

  // Missing required transitive dependency fails closed with a 4-part diagnostic.
  rmSync(join(sandbox, 'node_modules', '@scope', 'deep-trans'), { recursive: true, force: true });
  assert.throws(
    () => resolveProductionDependencies(sandbox),
    err => /^Location: /m.test(err.message)
      && /^Invariant: /m.test(err.message)
      && /^Fix: /m.test(err.message)
      && /^Rerun: /m.test(err.message)
      && err.message.includes('@scope/deep-trans'),
  );
});
