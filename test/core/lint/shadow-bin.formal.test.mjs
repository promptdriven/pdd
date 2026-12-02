import '../../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import {
  SHADOW_RUNTIME_BINS,
  formatShadowBinaryError,
  matchShadowBinPath,
} from '../../../src/core/gate/prove-guards.mjs';
import { analyzeDiffEntries } from '../../../src/core/lint/test-inventory.mjs';
import { isProductionSurfaceFile } from '../../../src/core/verify-paths.mjs';

function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6D2B79F5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const CORE_BIN_SET = new Set(SHADOW_RUNTIME_BINS);

test('formal grid: matchShadowBinPath and formatShadowBinaryError preserve exact prefix, zero cross-prefix mislabeling, and source-accurate remediation', () => {
  const parents = ['', 'packages/api/', 'a/b/c/', 'my app/'];
  const dirs = [
    { seg: 'node_modules/.bin', ignoreDir: 'node_modules/', kind: 'node_modules' },
    { seg: '.venv/bin', ignoreDir: '.venv/', kind: 'venv' },
    { seg: 'venv/bin', ignoreDir: 'venv/', kind: 'venv' },
  ];
  const bins = ['pytest', 'python3', 'node', 'sh', 'vitest', 'ruff', 'sub/tool'];
  const sources = ['untracked', 'tracked', 'on-disk', 'diff'];
  const reruns = ['pdd lint --diff', 'pdd prove'];

  for (const parent of parents) {
    for (const dir of dirs) {
      for (const bin of bins) {
        const relPath = `${parent}${dir.seg}/${bin}`;
        const expectedPrefix = `${parent}${dir.seg}/`;
        const match = matchShadowBinPath(relPath);
        assert.ok(match, `expected match for ${relPath}`);
        assert.equal(match.prefix, expectedPrefix);
        assert.equal(match.matchedDir, `${dir.seg}/`);
        assert.equal(match.ignoreDir, dir.ignoreDir);
        assert.equal(match.kind, dir.kind);
        assert.equal(isProductionSurfaceFile(relPath), false, `environment binary must never be a production surface: ${relPath}`);

        for (const source of sources) {
          if (source === 'on-disk' && dir.kind !== 'node_modules') continue;
          for (const rerun of reruns) {
            const err = formatShadowBinaryError(relPath, { source, rerun });
            assert.equal(err.path, relPath);
            assert.equal(err.line, 1);
            assert.equal(err.code, 'diff-shadow-bin');
            assert.ok(err.formatted.includes(`Error: diff gate: ${relPath}:1 [diff-shadow-bin] `), err.formatted);
            assert.ok(err.formatted.includes(`under ${expectedPrefix}`), `must report actual prefix ${expectedPrefix}: ${err.formatted}`);
            assert.ok(err.formatted.includes(`Rerun: \`${rerun}\`.`), err.formatted);

            // Invariant 1: Never cross-mislabel prefixes!
            for (const other of dirs) {
              if (other.seg !== dir.seg) {
                assert.equal(
                  err.formatted.includes(`under ${other.seg}/`),
                  false,
                  `cross-prefix mislabel: ${relPath} formatted as ${err.formatted}`,
                );
              }
            }
            if (dir.kind === 'venv') {
              assert.equal(err.formatted.includes('node_modules/.bin'), false, `venv must never mention node_modules/.bin: ${err.formatted}`);
              assert.ok(err.formatted.includes(`"${dir.ignoreDir}"`), `venv guidance must cite ${dir.ignoreDir}: ${err.formatted}`);
              assert.match(err.formatted, /\.gitignore/);
              if (source === 'tracked') {
                const expectedArg = /\s/.test(match.rootDir) ? `'${match.rootDir}'` : match.rootDir;
                assert.ok(err.formatted.includes(`git rm -r --cached ${expectedArg}`), `expected quoted rm arg ${expectedArg}: ${err.formatted}`);
              }
            } else {
              const isCore = CORE_BIN_SET.has(match.binaryName);
              if (source === 'on-disk' || (isCore && (source === 'untracked' || source === 'tracked'))) {
                assert.equal(err.formatted.includes('.gitignore'), false, `core/on-disk node_modules runtime shim must not suggest .gitignore: ${err.formatted}`);
                assert.match(err.formatted, /Fix: Remove "/);
              }
            }
          }
        }
      }
    }
  }

  // Non-environment lookalikes remain valid production surfaces.
  for (const prod of ['my.venv/app.py', 'myvenv/app.py', 'src/venv_helper.py']) {
    assert.equal(isProductionSurfaceFile(prod), true, `lookalike must remain production surface: ${prod}`);
  }
  for (const envPath of ['.venv/lib/site-packages/pkg.py', 'venv/lib/pkg.py', 'services/api/.venv/bin/pytest', '.gitignore', 'services/api/.gitignore']) {
    assert.equal(isProductionSurfaceFile(envPath), false, `env/metadata path must not be production surface: ${envPath}`);
  }

  // Non-shadow lookalike paths MUST never match.
  const nonShadowPaths = [
    '',
    '.venv/bin',
    '.venv/bin/',
    'venv/bin',
    'venv/bin/',
    'node_modules/.bin',
    'node_modules/.bin/',
    'my.venv/bin/pytest',
    'myvenv/bin/pytest',
    'not_node_modules/.bin/node',
    '.venv/lib/python3.12/pytest.py',
    'venv/include/python.h',
    'node_modules/vitest/index.js',
    'src/bin/pytest',
  ];
  for (const p of nonShadowPaths) {
    assert.equal(matchShadowBinPath(p), null, `must not match lookalike path: ${p}`);
    const res = analyzeDiffEntries([{ status: 'A', oldPath: '', newPath: p, before: '', after: '' }]);
    assert.equal(res.errors.some(e => e.code === 'diff-shadow-bin'), false, `analyzeDiffEntries must not flag ${p}`);
  }
});

test('formal fuzz (mulberry32, 300 generated paths): matchShadowBinPath classifies shadow binaries while everyday analyzeDiffEntries never flags diff-shadow-bin', () => {
  const rand = mulberry32(0x3760cafe);
  const pick = arr => arr[Math.floor(rand() * arr.length)];
  const segPool = ['src', 'packages', 'services', 'api', 'app', 'tests', 'tools', 'my.venv', 'myvenv', 'bin', '.bin', 'lib'];
  const shadowPairs = [
    ['node_modules', '.bin'],
    ['.venv', 'bin'],
    ['venv', 'bin'],
  ];
  const fileNames = ['pytest', 'python', 'python3', 'node', 'npm', 'vitest', 'ruff', 'activate', 'pip'];

  for (let i = 0; i < 300; i++) {
    const isShadow = rand() < 0.6;
    const prefixDepth = Math.floor(rand() * 3);
    const parts = [];
    for (let d = 0; d < prefixDepth; d++) parts.push(pick(segPool));
    let expectedDir = null;
    if (isShadow) {
      const pair = pick(shadowPairs);
      expectedDir = `${pair[0]}/${pair[1]}/`;
      parts.push(pair[0], pair[1]);
    } else {
      parts.push(pick(segPool));
    }
    parts.push(pick(fileNames));
    const relPath = parts.join('/');
    const untracked = pick([true, false, undefined]);

    const match = matchShadowBinPath(relPath);
    const analysis = analyzeDiffEntries([{
      status: 'A',
      oldPath: '',
      newPath: relPath,
      before: '',
      after: '',
      ...(untracked === undefined ? {} : { untracked }),
    }]);
    // Everyday `pdd lint --diff` does NOT run Autopilot shadow-binary anti-tamper (lives in `pdd prove`).
    assert.equal(analysis.errors.some(e => e.code === 'diff-shadow-bin'), false);

    if (isShadow) {
      assert.ok(match, `expected match for ${relPath}`);
      assert.equal(match.matchedDir, expectedDir);
      const err = formatShadowBinaryError(relPath, { source: untracked === false ? 'tracked' : 'untracked', rerun: 'pdd prove' });
      assert.equal(err.code, 'diff-shadow-bin');
      assert.ok(err.formatted.includes(`under ${match.prefix}`), err.formatted);
      if (match.kind === 'venv') {
        assert.equal(err.formatted.includes('node_modules/.bin'), false, err.formatted);
        assert.match(err.formatted, /\.gitignore/);
      }
    } else {
      assert.equal(match, null, `unexpected match for ${relPath}: ${JSON.stringify(match)}`);
    }
  }
});
