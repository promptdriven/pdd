import './helpers/test-home.mjs';
import './helpers/test-net-guard.mjs';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { TARGETS } from '../bin/launcher.mjs';
import {
  buildOptionalDependenciesMap,
  buildPlatformManifest,
  NATIVE_BINARIES,
  NATIVE_PLATFORMS,
  stageNativePackages,
  validateBinaryHeader,
} from '../scripts/stage-native-packages.mjs';
import {
  buildPypiWheels,
  checkVersionParity,
  readCargoWorkspaceVersion,
  readSkillFrontmatterVersion,
  setReleaseVersion,
} from '../scripts/sync-pypi-version.mjs';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');

function makeSyntheticBinary(platform, tag = 'bin') {
  const buf = Buffer.alloc(128, 0);
  if (platform.os === 'darwin') {
    // Mach-O 64-bit little-endian (MH_MAGIC_64: 0xfeedfacf -> cf fa ed fe)
    buf[0] = 0xcf;
    buf[1] = 0xfa;
    buf[2] = 0xed;
    buf[3] = 0xfe;
  } else if (platform.os === 'linux') {
    // ELF 64-bit little-endian header with matching e_machine
    buf[0] = 0x7f;
    buf[1] = 0x45;
    buf[2] = 0x4c;
    buf[3] = 0x46;
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf.writeUInt16LE(platform.cpu === 'x64' ? 0x3e : 0xb7, 18);
  } else if (platform.os === 'win32') {
    buf[0] = 0x4d; // M
    buf[1] = 0x5a; // Z
  }
  buf.write(`${platform.platformKey}:${tag}`, 64, 'utf8');
  return buf;
}

test('NATIVE_PLATFORMS stays aligned 1-to-1 with the npm launcher targets', () => {
  assert.deepEqual(NATIVE_PLATFORMS.map(p => p.platformKey).sort(), [...TARGETS].sort());
  for (const p of NATIVE_PLATFORMS) {
    assert.equal(p.npmPkg, `@promptdriven/pdd-${p.platformKey}`, `npm package mismatch for ${p.platformKey}`);
    assert.equal(p.ext, p.os === 'win32' ? '.exe' : '', `extension mismatch for ${p.platformKey}`);
  }
});

test('buildPlatformManifest configures os/cpu, public access, preferUnplugged, and omits libc on static musl Linux', () => {
  const rootPkg = JSON.parse(readFileSync(join(ROOT, 'package.json'), 'utf8'));
  for (const platform of NATIVE_PLATFORMS) {
    const manifest = buildPlatformManifest(platform, '0.2.0', rootPkg);
    assert.equal(manifest.name, platform.npmPkg);
    assert.equal(manifest.version, '0.2.0');
    assert.deepEqual(manifest.os, [platform.os]);
    assert.deepEqual(manifest.cpu, [platform.cpu]);
    assert.equal(manifest.libc, undefined, 'static musl Linux must NOT restrict libc');
    assert.equal(manifest.preferUnplugged, true);
    assert.equal(manifest.publishConfig?.access, 'public');
    assert.deepEqual(manifest.files, ['bin/', 'LICENSE', 'README.md', 'SHA256SUMS.txt']);
  }
});

test('validateBinaryHeader accepts valid target headers and rejects wrong architecture or corrupt binaries', t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-bin-hdr-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));

  for (const platform of NATIVE_PLATFORMS) {
    const good = join(dir, `good-${platform.platformKey}`);
    writeFileSync(good, makeSyntheticBinary(platform));
    assert.doesNotThrow(() => validateBinaryHeader(good, platform));
  }

  const linuxX64 = NATIVE_PLATFORMS.find(p => p.platformKey === 'linux-x64');
  const linuxArm64 = NATIVE_PLATFORMS.find(p => p.platformKey === 'linux-arm64');
  const armBin = join(dir, 'arm-elf');
  writeFileSync(armBin, makeSyntheticBinary(linuxArm64));
  assert.throws(() => validateBinaryHeader(armBin, linuxX64), /ELF architecture mismatch/);

  const junk = join(dir, 'junk');
  writeFileSync(junk, Buffer.alloc(64, 0xaa));
  assert.throws(() => validateBinaryHeader(junk, linuxX64), /Expected ELF executable/);
});

test('root package.json and package-lock.json bundle @promptdriven/runtime-client and runtime-jit/', () => {
  const rootPkg = JSON.parse(readFileSync(join(ROOT, 'package.json'), 'utf8'));
  const lock = JSON.parse(readFileSync(join(ROOT, 'package-lock.json'), 'utf8'));
  const depSpec = rootPkg.dependencies?.['@promptdriven/runtime-client'];
  assert.match(String(depSpec), /^\^?2\.(?:[2-9]|[1-9]\d)\.\d+/, 'package.json must depend on @promptdriven/runtime-client >= 2.2.0');
  assert.ok(Array.isArray(rootPkg.files) && rootPkg.files.includes('runtime-jit/'), 'package.json files must include runtime-jit/');
  assert.equal(lock.packages?.['']?.dependencies?.['@promptdriven/runtime-client'], depSpec);
  const lockedRc = lock.packages?.['node_modules/@promptdriven/runtime-client'];
  assert.ok(lockedRc, 'package-lock.json must lock node_modules/@promptdriven/runtime-client');
  assert.match(String(lockedRc.version), /^2\.(?:[2-9]|[1-9]\d)\.\d+/);
});

test('stageNativePackages packs all 5 platform tarballs with 0755 bits, stages GitHub Release assets, and stamps root tarball', t => {
  const sandbox = mkdtempSync(join(tmpdir(), 'pdd-stage-native-'));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));

  const repoDir = join(sandbox, 'repo');
  const nativeDir = join(sandbox, 'native');
  const outDir = join(sandbox, 'out');
  const rootNpmDir = join(sandbox, 'root-npm');
  mkdirSync(join(repoDir, 'bin'), { recursive: true });
  mkdirSync(rootNpmDir, { recursive: true });

  const version = '0.2.0';
  const rootPkg = {
    name: '@promptdriven/pdd',
    version,
    license: 'MIT',
    repository: { type: 'git', url: 'git+https://github.com/promptdriven/pdd.git' },
    bin: { pdd: 'bin/pdd.mjs' },
    files: ['bin/', 'LICENSE'],
    dependencies: { '@promptdriven/runtime-client': '^2.2.0' },
    publishConfig: { access: 'public' },
  };
  writeFileSync(join(repoDir, 'package.json'), `${JSON.stringify(rootPkg, null, 2)}\n`);
  writeFileSync(join(repoDir, 'LICENSE'), 'MIT License\n');
  writeFileSync(join(repoDir, 'bin', 'pdd.mjs'), '#!/usr/bin/env node\nconsole.log("0.2.0");\n', { mode: 0o755 });

  // Pack initial root tarball (without optionalDependencies, mirroring git repo state).
  const packOut = execFileSync('npm', ['pack', '--ignore-scripts', '--json', '--pack-destination', rootNpmDir], {
    cwd: repoDir,
    env: { ...process.env, npm_config_cache: join(sandbox, 'cache'), COPYFILE_DISABLE: '1' },
    encoding: 'utf8',
  });
  const rootTarball = join(rootNpmDir, JSON.parse(packOut)[0].filename);

  // Create synthetic binaries for all 5 platforms with 0644 perms (simulating ZIP artifact download).
  for (const platform of NATIVE_PLATFORMS) {
    const platDir = join(nativeDir, platform.artifactKey);
    mkdirSync(platDir, { recursive: true });
    for (const bin of NATIVE_BINARIES) {
      const p = join(platDir, `${bin}${platform.ext}`);
      writeFileSync(p, makeSyntheticBinary(platform, bin));
      chmodSync(p, 0o644);
    }
  }

  const res = stageNativePackages({
    root: repoDir,
    nativeDir,
    outDir,
    stampRootTarball: rootTarball,
  });

  assert.equal(res.version, version);
  assert.equal(res.packages.length, 5);
  assert.equal(res.manifest.rootTarballStamped, true);
  assert.equal(existsSync(join(outDir, 'native-manifest.json')), true);

  // Verify repo package.json was NOT mutated.
  const untouchedRoot = JSON.parse(readFileSync(join(repoDir, 'package.json'), 'utf8'));
  assert.equal(untouchedRoot.optionalDependencies, undefined);

  // Verify stamped root tarball carries all 5 exact optionalDependencies and preserves runtime-client dependency.
  const stampedManifest = JSON.parse(
    execFileSync('tar', ['-xOf', rootTarball, 'package/package.json'], { encoding: 'utf8' }),
  );
  assert.deepEqual(stampedManifest.optionalDependencies, buildOptionalDependenciesMap(version));
  assert.equal(stampedManifest.dependencies?.['@promptdriven/runtime-client'], '^2.2.0');

  // Verify Unix platform tarballs preserve executable mode 0755 on bin/pdd.
  for (const key of ['darwin-arm64', 'linux-x64']) {
    const entry = res.packages.find(p => p.platformKey === key);
    assert.ok(entry, `missing staged package for ${key}`);
    const extractDir = join(sandbox, `extract-${key}`);
    mkdirSync(extractDir, { recursive: true });
    execFileSync('tar', ['-xzf', entry.tarballPath, '-C', extractDir]);
    const binPath = join(extractDir, 'package', 'bin', 'pdd');
    assert.equal(existsSync(binPath), true);
    assert.equal(statSync(binPath).mode & 0o111, 0o111, `${key} bin/pdd must be executable after unpack`);
    const pkgJson = JSON.parse(readFileSync(join(extractDir, 'package', 'package.json'), 'utf8'));
    assert.equal(pkgJson.name, entry.name);
    assert.equal(pkgJson.version, version);
    assert.equal(existsSync(join(extractDir, 'package', 'SHA256SUMS.txt')), true);
  }

  // Verify GitHub Release direct standalone binaries + SHA256SUMS.txt.
  const ghSums = readFileSync(join(outDir, 'github-release', 'SHA256SUMS.txt'), 'utf8').trim().split('\n');
  assert.equal(ghSums.length, 5);
  for (const platform of NATIVE_PLATFORMS) {
    const assetPath = join(outDir, 'github-release', platform.releaseAsset);
    assert.equal(existsSync(assetPath), true, `missing standalone asset ${platform.releaseAsset}`);
    const expectedHash = createHash('sha256').update(readFileSync(assetPath)).digest('hex');
    assert.ok(ghSums.includes(`${expectedHash}  ${platform.releaseAsset}`));
  }
});

test('sync-pypi-version checks and syncs Cargo.toml, Cargo.lock, and bundled Rust SKILL.md', t => {
  const sandbox = mkdtempSync(join(tmpdir(), 'pdd-cargo-sync-'));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));

  mkdirSync(join(sandbox, 'python', 'pdd_cli'), { recursive: true });
  mkdirSync(join(sandbox, 'skills', 'pdd'), { recursive: true });
  mkdirSync(join(sandbox, 'crates', 'pdd-cli'), { recursive: true });
  mkdirSync(join(sandbox, 'crates', 'pdd-setup', 'assets', 'skills', 'pdd'), { recursive: true });
  mkdirSync(join(sandbox, 'node_modules', '@promptdriven', 'pdd-linux-x64'), { recursive: true });
  mkdirSync(join(sandbox, 'node_modules', '@example', 'helper-pkg'), { recursive: true });

  writeFileSync(
    join(sandbox, 'package.json'),
    `${JSON.stringify({
      name: '@promptdriven/pdd',
      version: '0.1.59',
      dependencies: { '@example/helper-pkg': '^2.0.1' },
      optionalDependencies: { '@promptdriven/pdd-linux-x64': '0.1.59' },
    }, null, 2)}\n`,
  );
  writeFileSync(join(sandbox, 'node_modules', '@example', 'helper-pkg', 'package.json'), '{"name":"@example/helper-pkg","version":"2.0.1"}\n');
  writeFileSync(join(sandbox, 'node_modules', '@promptdriven', 'pdd-linux-x64', 'package.json'), '{"name":"@promptdriven/pdd-linux-x64","version":"0.1.59"}\n');
  writeFileSync(join(sandbox, 'python', 'pyproject.toml'), '[project]\nname = "pdd-cli"\nversion = "0.1.59"\n');
  writeFileSync(join(sandbox, 'python', 'pdd_cli', '__init__.py'), '__version__ = "0.1.59"\n');
  writeFileSync(join(sandbox, 'skills', 'pdd', 'SKILL.md'), '---\nname: pdd\nmetadata:\n  pdd-skills: 0.1.59\n---\n');
  writeFileSync(join(sandbox, 'crates', 'pdd-setup', 'assets', 'skills', 'pdd', 'SKILL.md'), '---\nname: pdd\nmetadata:\n  pdd-skills: 0.1.59\n---\n');
  writeFileSync(join(sandbox, 'crates', 'pdd-cli', 'Cargo.toml'), '[package]\nname = "pdd-cli"\nversion.workspace = true\n');
  writeFileSync(join(sandbox, 'Cargo.toml'), '[workspace]\nmembers = ["crates/pdd-cli"]\n\n[workspace.package]\nversion = "0.1.59"\n');
  writeFileSync(
    join(sandbox, 'Cargo.lock'),
    '[[package]]\nname = "pdd-cli"\nversion = "0.1.59"\n\n[[package]]\nname = "serde"\nversion = "1.0.229"\n',
  );

  // Baseline parity passes.
  assert.equal(checkVersionParity({ root: sandbox }).ok, true);

  // Drift in Cargo.toml fails parity check.
  writeFileSync(join(sandbox, 'Cargo.toml'), '[workspace]\nmembers = ["crates/pdd-cli"]\n\n[workspace.package]\nversion = "0.1.58"\n');
  const drifted = checkVersionParity({ root: sandbox });
  assert.equal(drifted.ok, false);
  assert.ok(drifted.problems.some(p => p.includes('Cargo.toml')));

  // setReleaseVersion updates npm, PyPI, Cargo.toml, Cargo.lock (workspace crate only), and both SKILL.md files.
  const bumped = setReleaseVersion({ root: sandbox, version: '0.2.0' });
  assert.equal(bumped.version, '0.2.0');
  assert.equal(readCargoWorkspaceVersion(readFileSync(join(sandbox, 'Cargo.toml'), 'utf8')), '0.2.0');
  assert.equal(readSkillFrontmatterVersion(readFileSync(join(sandbox, 'crates', 'pdd-setup', 'assets', 'skills', 'pdd', 'SKILL.md'), 'utf8')), '0.2.0');
  const lockAfter = readFileSync(join(sandbox, 'Cargo.lock'), 'utf8');
  assert.match(lockAfter, /name = "pdd-cli"\nversion = "0\.2\.0"/);
  assert.match(lockAfter, /name = "serde"\nversion = "1\.0\.229"/, 'third-party crate versions must not change');
  assert.equal(checkVersionParity({ root: sandbox, tag: 'v0.2.0' }).ok, true);
});

test('release.yml wires Stage B 5-platform build, platform-first npm publish, GitHub assets, and native verification', () => {
  const workflow = readFileSync(join(ROOT, '.github', 'workflows', 'release.yml'), 'utf8');
  assert.match(workflow, /^\s*build-native:\s*\n/m);
  for (const key of ['darwin-arm64', 'darwin-x64', 'linux-x64-musl', 'linux-arm64-musl', 'win32-x64']) {
    assert.ok(workflow.includes(`platform_key: ${key}`), `release.yml missing matrix platform ${key}`);
  }
  assert.match(workflow, /stage-native-packages\.mjs[\s\S]*--stamp-root-tarball/);
  assert.match(workflow, /^\s*publish-npm-platforms:\s*\n/m);
  assert.match(workflow, /^\s*publish-npm:\s*\n[\s\S]*?needs:\s*\[build,\s*verify,\s*publish-npm-platforms\]/m);
  assert.match(workflow, /^\s*publish-github-assets:\s*\n[\s\S]*?gh release upload/m);
  // The npm package has no JavaScript CLI to roll back to; verify pairs the root with its platform package.
  assert.match(workflow, /with-local-native\.mjs/);
  assert.match(workflow, /pypi\.org\/simple\/pdd-cli\//);
});

test('buildPypiWheels builds one platform-tagged pdd-cli wheel per native platform from the npm platform binaries', t => {
  const sandbox = mkdtempSync(join(tmpdir(), 'pdd-pypi-wheels-'));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));
  const repo = join(sandbox, 'repo');
  mkdirSync(join(repo, 'python', 'pdd_cli', '_bin'), { recursive: true });
  writeFileSync(join(repo, 'package.json'), '{"name":"@promptdriven/pdd","version":"0.2.0-rc.1"}\n');
  writeFileSync(join(repo, 'python', 'pyproject.toml'), '[project]\nname = "pdd-cli"\nversion = "0.2.0rc1"\n');
  writeFileSync(join(repo, 'python', 'pdd_cli', '__init__.py'), '__version__ = "0.2.0rc1"\n');
  writeFileSync(join(repo, 'python', 'pdd_cli', '_bin', 'stale'), 'left over from a local build');
  const nativeDir = join(sandbox, 'native');
  for (const platform of NATIVE_PLATFORMS) {
    mkdirSync(join(nativeDir, platform.artifactKey), { recursive: true });
    for (const bin of NATIVE_BINARIES) {
      writeFileSync(join(nativeDir, platform.artifactKey, `${bin}${platform.ext}`), makeSyntheticBinary(platform, bin));
    }
  }
  // Stub `python -m build` (writes a pure wheel listing the staged _bin files) and `python -m wheel tags` (renames it).
  const fakePython = join(sandbox, 'python3');
  writeFileSync(fakePython, `#!${process.execPath}
const { existsSync, mkdirSync, readdirSync, readFileSync, renameSync, statSync, writeFileSync } = require('node:fs');
const { join } = require('node:path');
const args = process.argv.slice(2);
if (args[1] === 'wheel') {
  const file = args.at(-1);
  renameSync(file, file.replace(/-any\\.whl$/, '-' + args[args.indexOf('--platform-tag') + 1] + '.whl'));
  process.exit(0);
}
const binDir = join(args.at(-1), 'pdd_cli', '_bin');
const bins = existsSync(binDir) ? readdirSync(binDir).map(name => name + ':' + (statSync(join(binDir, name)).mode & 0o111 ? 'x' : '-') + ':' + readFileSync(join(binDir, name)).toString('utf8', 64).split('\\0')[0]) : [];
const out = args[args.indexOf('--outdir') + 1];
mkdirSync(out, { recursive: true });
writeFileSync(join(out, 'pdd_cli-0.2.0rc1-py3-none-any.whl'), bins.join('\\n'));
`);
  chmodSync(fakePython, 0o755);

  const outDir = join(sandbox, 'dist', 'pypi');
  const wheels = buildPypiWheels({ root: repo, nativeDir, outDir, python: fakePython });
  const tags = [...NATIVE_PLATFORMS.map(p => p.pypiTag), 'any'];
  assert.deepEqual(wheels, tags.map(tag => `pdd_cli-0.2.0rc1-py3-none-${tag}.whl`).sort());
  for (const platform of NATIVE_PLATFORMS) {
    const staged = readFileSync(join(outDir, `pdd_cli-0.2.0rc1-py3-none-${platform.pypiTag}.whl`), 'utf8').split('\n').sort();
    assert.deepEqual(staged, NATIVE_BINARIES.map(bin => `${bin}${platform.ext}:x:${platform.platformKey}:${bin}`).sort());
  }
  // The fallback wheel has no native binary (stale local _bin files are never copied).
  assert.equal(readFileSync(join(outDir, 'pdd_cli-0.2.0rc1-py3-none-any.whl'), 'utf8'), '');
  // One Linux wheel serves glibc and Alpine: the static musl binaries carry both tags.
  for (const key of ['linux-x64', 'linux-arm64']) {
    assert.match(NATIVE_PLATFORMS.find(p => p.platformKey === key).pypiTag, /^manylinux2014_\w+\.manylinux_2_17_\w+\.musllinux_1_1_\w+$/);
  }

  // A wrong binary for one platform stops the build before any wheel for it is written.
  const linuxArm64 = NATIVE_PLATFORMS.find(p => p.platformKey === 'linux-arm64');
  writeFileSync(join(nativeDir, linuxArm64.artifactKey, 'pdd-agy'), makeSyntheticBinary(NATIVE_PLATFORMS.find(p => p.platformKey === 'linux-x64')));
  rmSync(outDir, { recursive: true, force: true });
  assert.throws(() => buildPypiWheels({ root: repo, nativeDir, outDir, platforms: 'linux-arm64', python: fakePython }), /ELF architecture mismatch/);
  assert.deepEqual(readdirSync(outDir), []);
});
