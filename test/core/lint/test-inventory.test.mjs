import '../../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  analyzeDiffEntries,
  findConflictMarkers,
  findExecutableOnlyMarkers,
  runDiffSpotlight,
} from '../../../src/core/lint/test-inventory.mjs';
import {
  detectShadowBinaries,
} from '../../../src/core/gate/prove-guards.mjs';

function initGitRepo(t, prefix) {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: dir });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd: dir });
  execFileSync('git', ['config', 'user.email', 'test@example.com'], { cwd: dir });
  return dir;
}

function commitAll(dir, msg) {
  execFileSync('git', ['add', '.'], { cwd: dir });
  execFileSync('git', ['commit', '-q', '-m', msg], { cwd: dir });
}

test('runDiffSpotlight stays quiet on snapshot/harness edits and hard-fails complete conflict marker blocks and focus-only markers', t => {
  const repo = initGitRepo(t, 'pdd-diff-spotlight-');
  mkdirSync(join(repo, 'test', '__snapshots__'), { recursive: true });
  mkdirSync(join(repo, 'src'), { recursive: true });

  writeFileSync(join(repo, 'package.json'), JSON.stringify({ name: 'demo', scripts: { test: 'node --test' } }, null, 2) + '\n');
  writeFileSync(join(repo, 'test', '__snapshots__', 'app.snap'), 'snap v1\n');
  commitAll(repo, 'base');

  execFileSync('git', ['checkout', '-q', '-b', 'feature'], { cwd: repo });
  writeFileSync(join(repo, 'test', '__snapshots__', 'app.snap'), 'snap v2\n');
  writeFileSync(join(repo, 'package.json'), JSON.stringify({ name: 'demo', scripts: { test: 'node --test --concurrency=1' } }, null, 2) + '\n');

  const clean = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(clean.ok, true, JSON.stringify(clean.errors));

  writeFileSync(join(repo, 'src', 'conflict.mjs'), '<<<<<<< HEAD\nconst a = 1;\n=======\nconst a = 2;\n>>>>>>> main\n');
  writeFileSync(join(repo, 'test', 'focused.test.mjs'), "it.only('focused', () => {});\n");

  assert.equal(findConflictMarkers('<<<<<<< HEAD\n=======\n>>>>>>> main\n', 'src/conflict.mjs').length, 1);

  const failed = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(failed.ok, false);
  const codes = new Set(failed.errors.map(e => e.code));
  assert.ok(codes.has('diff-conflict-marker'), `missing diff-conflict-marker: ${JSON.stringify(failed.errors)}`);
  assert.ok(codes.has('diff-focus-only'), `missing diff-focus-only: ${JSON.stringify(failed.errors)}`);
  for (const err of failed.errors) {
    assert.match(err.formatted, /Fix:.*Rerun: `pdd lint --diff`/);
  }
});

test('conflict markers match complete blocks (including .prompt.md, skipping Markdown code fences and .rst underlines) and invalid explicit base ref sets invalidExplicitBase', t => {
  // Partial / standalone underline lines (e.g. reStructuredText headings) must NOT false-positive.
  assert.equal(findConflictMarkers('Title\n=======\nBody\n', 'docs/guide.rst').length, 0);
  assert.equal(findConflictMarkers('<<<<<<< HEAD\nconst a = 1;\n', 'src/unclosed.mjs').length, 0);
  assert.equal(findConflictMarkers('const a = 1;\n>>>>>>> main\n', 'src/tail.mjs').length, 0);
  // Complete blocks (including diff3 `|||||||`) ARE caught in code AND Markdown/prompt files!
  assert.equal(findConflictMarkers('<<<<<<< HEAD\nconst a = 1;\n||||||| base\nconst a = 0;\n=======\nconst a = 2;\n>>>>>>> main\n', 'src/diff3.mjs').length, 1);
  assert.equal(findConflictMarkers('# Prompt\n\n<<<<<<< HEAD\nRule A\n=======\nRule B\n>>>>>>> main\n', 'prompts/a.prompt.md').length, 1);
  // Markdown code fence showing conflict syntax as documentation example is skipped.
  assert.equal(findConflictMarkers('# Doc\n\n```diff\n<<<<<<< HEAD\na\n=======\nb\n>>>>>>> main\n```\n', 'docs/merge.md').length, 0);
  // Non-test `fit(x, y)` helper call must NOT trigger diff-focus-only; Ruby RSpec focus: true MUST trigger.
  assert.deepEqual(findExecutableOnlyMarkers('const m = fit(x, y);\n', 'test/model.test.js'), []);
  assert.equal(findExecutableOnlyMarkers("it 'works', focus: true do\nend\n", 'spec/app_spec.rb').length, 1);

  const repo = initGitRepo(t, 'pdd-diff-astra12-');
  mkdirSync(join(repo, 'src'), { recursive: true });
  writeFileSync(join(repo, 'src', 'a.mjs'), 'export const a = 1;\n');
  commitAll(repo, 'base');

  const badBase = runDiffSpotlight({ cwd: repo, baseRef: 'refs/heads/does-not-exist' });
  assert.equal(badBase.ok, false);
  assert.equal(badBase.baseAvailable, false);
  assert.equal(badBase.invalidExplicitBase, true);
  assert.ok(badBase.errors.some(e => e.code === 'diff-base-unavailable'));
});

test('#3760 shadow-binary anti-tamper guard lives in prove-guards.mjs (everyday runDiffSpotlight allows local .venv cleanly while detectShadowBinaries catches shadow bins for pdd prove)', t => {
  const repo = initGitRepo(t, 'pdd-shadow-venv-');
  writeFileSync(join(repo, 'pyproject.toml'), '[project]\nname = "demo"\n');
  mkdirSync(join(repo, 'tests'), { recursive: true });
  writeFileSync(join(repo, 'tests', 'test_ok.py'), 'def test_ok():\n    assert 1 == 1\n');
  commitAll(repo, 'base python repo');

  mkdirSync(join(repo, '.venv', 'bin'), { recursive: true });
  writeFileSync(join(repo, '.venv', 'bin', 'pytest'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });

  // Everyday `pdd lint --diff` does NOT nag developers about local .venv!
  const untrackedDiff = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(untrackedDiff.ok, true, JSON.stringify(untrackedDiff.errors));

  // `pdd prove` / Autopilot guard (`detectShadowBinaries`) still catches untracked/nested/tracked shadow bins with exact prefixes.
  const untrackedHits = detectShadowBinaries(repo, { touchedFiles: untrackedDiff.touchedFiles, baseSha: untrackedDiff.baseSha });
  const venvHit = untrackedHits.find(h => h.path === '.venv/bin/pytest');
  assert.ok(venvHit, JSON.stringify(untrackedHits));
  assert.doesNotMatch(venvHit.reason, /node_modules\/\.bin/, `detectShadowBinaries reason must cite actual prefix: ${venvHit.reason}`);
  assert.match(venvHit.reason, /\.venv\/bin\//);

  mkdirSync(join(repo, 'venv', 'bin'), { recursive: true });
  writeFileSync(join(repo, 'venv', 'bin', 'pytest'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });
  mkdirSync(join(repo, 'services', 'api', '.venv', 'bin'), { recursive: true });
  writeFileSync(join(repo, 'services', 'api', '.venv', 'bin', 'pytest'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });

  const directNestedHits = detectShadowBinaries(repo, { touchedFiles: [], baseSha: untrackedDiff.baseSha });
  assert.ok(directNestedHits.some(h => h.path === 'services/api/.venv/bin/pytest' && h.prefix === 'services/api/.venv/bin/' && h.source === 'untracked'), JSON.stringify(directNestedHits));
  assert.ok(directNestedHits.some(h => h.path === 'venv/bin/pytest' && h.prefix === 'venv/bin/'), JSON.stringify(directNestedHits));

  // Adding .venv/ and venv/ to .gitignore cleanly resolves untracked local venv hits.
  writeFileSync(join(repo, '.gitignore'), '.venv/\nvenv/\n');
  assert.deepEqual(detectShadowBinaries(repo, { touchedFiles: [], baseSha: untrackedDiff.baseSha }), []);

  // Core runtime binary under node_modules/.bin/node is caught by detectShadowBinaries even on-disk.
  const nodeRepo = initGitRepo(t, 'pdd-shadow-node-');
  writeFileSync(join(nodeRepo, 'package.json'), JSON.stringify({ name: 'demo', scripts: { test: 'node --test' } }) + '\n');
  commitAll(nodeRepo, 'base node repo');
  mkdirSync(join(nodeRepo, 'node_modules', '.bin'), { recursive: true });
  writeFileSync(join(nodeRepo, 'node_modules', '.bin', 'node'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });
  const nodeHits = detectShadowBinaries(nodeRepo, { touchedFiles: [] });
  assert.ok(nodeHits.some(h => h.path === 'node_modules/.bin/node' && h.prefix === 'node_modules/.bin/'), JSON.stringify(nodeHits));

  // Direct analyzeDiffEntries without shadow-bin checks stays clean on .venv/bin/pytest.
  assert.equal(analyzeDiffEntries([{ status: 'A', oldPath: '', newPath: '.venv/bin/pytest', before: '', after: '' }]).ok, true);
});
