import './helpers/test-home.mjs';
import './helpers/test-net-guard.mjs';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { prepareUpgradeCandidate } from '../scripts/evidence/probes/stage-release.mjs';

const NATIVE = '@promptdriven/pdd-linux-x64';

function pack(dir, name, manifest, files = {}) {
  const pkgDir = join(dir, `${name}-src`, 'package');
  mkdirSync(pkgDir, { recursive: true });
  writeFileSync(join(pkgDir, 'package.json'), JSON.stringify(manifest));
  for (const [rel, { body, mode = 0o644 }] of Object.entries(files)) {
    mkdirSync(join(pkgDir, rel, '..'), { recursive: true });
    writeFileSync(join(pkgDir, rel), body);
    chmodSync(join(pkgDir, rel), mode);
  }
  const tgz = join(dir, `${name}.tgz`);
  execFileSync('tar', ['-czf', tgz, '-C', join(dir, `${name}-src`), 'package']);
  return tgz;
}

function extract(tgz, dir) {
  mkdirSync(dir, { recursive: true });
  execFileSync('tar', ['-xzf', tgz, '-C', dir]);
  return join(dir, 'package');
}

function fixture(t, optionalDependencies) {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-upgrade-cand-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const native = pack(dir, 'native', { name: NATIVE, version: '0.1.65' }, { 'bin/pdd': { body: 'ELF', mode: 0o755 } });
  const cand = pack(dir, 'cand', {
    name: '@promptdriven/pdd',
    version: '0.1.65',
    optionalDependencies: optionalDependencies ?? { [NATIVE]: `file:${native}` },
  }, { 'skills/pdd/SKILL.md': { body: '---\nmetadata:\n  pdd-skills: 0.1.65\n---\n' } });
  return { dir, native, cand };
}

test('same-version candidate: root and its local native package both get the next patch version', t => {
  const { dir, native, cand } = fixture(t);
  const out = prepareUpgradeCandidate(cand, '0.1.65', join(dir, 'work'));
  assert.equal(out.targetVersion, '0.1.66');

  const root = extract(out.tarball, join(dir, 'x-root'));
  const rootPkg = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'));
  assert.equal(rootPkg.version, '0.1.66');
  assert.match(readFileSync(join(root, 'skills/pdd/SKILL.md'), 'utf8'), /pdd-skills: 0\.1\.66/);

  const spec = rootPkg.optionalDependencies[NATIVE];
  assert.match(spec, /^file:/);
  assert.notEqual(spec, `file:${native}`, 'the original native tarball is never changed');
  const nativeDir = extract(spec.slice(5), join(dir, 'x-native'));
  const nativePkg = JSON.parse(readFileSync(join(nativeDir, 'package.json'), 'utf8'));
  assert.deepEqual([nativePkg.name, nativePkg.version], [NATIVE, '0.1.66']);
  assert.equal(statSync(join(nativeDir, 'bin/pdd')).mode & 0o111, 0o111, 'native binary stays executable');

  const original = JSON.parse(execFileSync('tar', ['-xzOf', native, 'package/package.json'], { encoding: 'utf8' }));
  assert.equal(original.version, '0.1.65');
});

test('newer candidate is used as it is', t => {
  const { dir, cand } = fixture(t);
  const out = prepareUpgradeCandidate(cand, '0.1.64', join(dir, 'work'));
  assert.deepEqual([out.targetVersion, out.tarball], ['0.1.65', cand]);
});

test('registry native package cannot get a synthetic version: not-proved, not a silent pass', t => {
  const { dir, cand } = fixture(t, { [NATIVE]: '0.1.65' });
  assert.throws(() => prepareUpgradeCandidate(cand, '0.1.65', join(dir, 'work')), /^Error: not-proved: @promptdriven\/pdd-linux-x64@0\.1\.65/);
});
