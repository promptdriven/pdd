import '../../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  analyzeDiffEntries,
  detectShadowBinaries,
  findConflictMarkers,
  runDiffSpotlight,
} from '../../../src/core/lint/test-inventory.mjs';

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

test('runDiffSpotlight tracks snapshots + harness edits and hard-fails conflict markers and misplaced test prompts', t => {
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
  assert.deepEqual(clean.snapshotEdits, ['test/__snapshots__/app.snap']);
  assert.ok(clean.harnessEdits.some(h => h.includes('package.json')));

  writeFileSync(join(repo, 'src', 'conflict.mjs'), '<<<<<<< HEAD\nconst a = 1;\n=======\nconst a = 2;\n>>>>>>> main\n');
  mkdirSync(join(repo, 'prompts', 'test'), { recursive: true });
  writeFileSync(join(repo, 'prompts', 'test', 'bad.prompt.md'), '# Bad test prompt\n');

  assert.equal(findConflictMarkers('<<<<<<< HEAD\n=======\n>>>>>>> main\n', 'src/conflict.mjs').length, 1);

  const failed = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(failed.ok, false);
  const codes = new Set(failed.errors.map(e => e.code));
  assert.ok(codes.has('diff-conflict-marker'), `missing diff-conflict-marker: ${JSON.stringify(failed.errors)}`);
  assert.ok(codes.has('misplaced-test-prompt'), `missing misplaced-test-prompt: ${JSON.stringify(failed.errors)}`);
  for (const err of failed.errors) {
    assert.match(err.formatted, /Fix:.*Rerun: `pdd lint --diff`/);
  }
});

test('Astra #1 + #12: invalid base ref fails closed and orphan/diff3 conflict markers are caught', t => {
  assert.equal(findConflictMarkers('const a = 1;\n=======\nconst b = 2;\n', 'src/partial.mjs').length, 1);
  assert.equal(findConflictMarkers('<<<<<<< HEAD\nconst a = 1;\n', 'src/unclosed.mjs').length, 1);
  assert.equal(findConflictMarkers('const a = 1;\n>>>>>>> main\n', 'src/tail.mjs').length, 1);
  assert.equal(findConflictMarkers('const a = 1;\n||||||| parent of abc\nconst b = 2;\n', 'src/diff3.mjs').length, 1);

  const repo = initGitRepo(t, 'pdd-diff-astra12-');
  mkdirSync(join(repo, 'src'), { recursive: true });
  writeFileSync(join(repo, 'src', 'a.mjs'), 'export const a = 1;\n');
  commitAll(repo, 'base');

  const badBase = runDiffSpotlight({ cwd: repo, baseRef: 'refs/heads/does-not-exist' });
  assert.equal(badBase.ok, false);
  assert.equal(badBase.baseAvailable, false);
  assert.ok(badBase.errors.some(e => e.code === 'diff-base-unavailable'));
});

test('#3760 diff-shadow-bin reports actual matched prefix (.venv/bin/, venv/bin/, node_modules/.bin/) and actionable .gitignore guidance', t => {
  // 1. Untracked (non-gitignored) .venv/bin/pytest reports .venv/bin/ and .gitignore guidance — NEVER node_modules/.bin/!
  const repo = initGitRepo(t, 'pdd-shadow-venv-');
  writeFileSync(join(repo, 'pyproject.toml'), '[project]\nname = "demo"\n');
  mkdirSync(join(repo, 'tests'), { recursive: true });
  writeFileSync(join(repo, 'tests', 'test_ok.py'), 'def test_ok():\n    assert 1 == 1\n');
  commitAll(repo, 'base python repo');

  mkdirSync(join(repo, '.venv', 'bin'), { recursive: true });
  writeFileSync(join(repo, '.venv', 'bin', 'pytest'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });

  const untrackedDiff = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(untrackedDiff.ok, false);
  const venvErr = untrackedDiff.errors.find(e => e.code === 'diff-shadow-bin' && e.path === '.venv/bin/pytest');
  assert.ok(venvErr, `expected diff-shadow-bin error for .venv/bin/pytest: ${JSON.stringify(untrackedDiff.errors)}`);
  assert.doesNotMatch(venvErr.formatted, /node_modules\/\.bin/, `must never mislabel .venv/bin/ as node_modules/.bin/: ${venvErr.formatted}`);
  assert.match(venvErr.formatted, /under \.venv\/bin\//);
  assert.match(venvErr.formatted, /Fix:.*Add "\.venv\/" to \.gitignore/i);
  assert.match(venvErr.formatted, /Rerun: `pdd lint --diff`/);

  const untrackedHits = detectShadowBinaries(repo, { touchedFiles: untrackedDiff.touchedFiles, baseSha: untrackedDiff.baseSha });
  const venvHit = untrackedHits.find(h => h.path === '.venv/bin/pytest');
  assert.ok(venvHit, JSON.stringify(untrackedHits));
  assert.doesNotMatch(venvHit.reason, /node_modules\/\.bin/, `detectShadowBinaries reason must cite actual prefix: ${venvHit.reason}`);
  assert.match(venvHit.reason, /\.venv\/bin\//);

  // 2. Untracked venv/bin/pytest and nested services/api/.venv/bin/pytest report their exact matched prefixes.
  mkdirSync(join(repo, 'venv', 'bin'), { recursive: true });
  writeFileSync(join(repo, 'venv', 'bin', 'pytest'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });
  mkdirSync(join(repo, 'services', 'api', '.venv', 'bin'), { recursive: true });
  writeFileSync(join(repo, 'services', 'api', '.venv', 'bin', 'pytest'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });

  const multiDiff = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  const plainVenvErr = multiDiff.errors.find(e => e.code === 'diff-shadow-bin' && e.path === 'venv/bin/pytest');
  assert.ok(plainVenvErr, JSON.stringify(multiDiff.errors));
  assert.doesNotMatch(plainVenvErr.formatted, /node_modules\/\.bin/);
  assert.match(plainVenvErr.formatted, /under venv\/bin\//);
  assert.match(plainVenvErr.formatted, /Fix:.*Add "venv\/" to \.gitignore/i);

  const nestedVenvErr = multiDiff.errors.find(e => e.code === 'diff-shadow-bin' && e.path === 'services/api/.venv/bin/pytest');
  assert.ok(nestedVenvErr, JSON.stringify(multiDiff.errors));
  assert.doesNotMatch(nestedVenvErr.formatted, /node_modules\/\.bin/);
  assert.match(nestedVenvErr.formatted, /under services\/api\/\.venv\/bin\//);
  assert.match(nestedVenvErr.formatted, /Fix:.*Add "\.venv\/" to \.gitignore/i);

  // detectShadowBinaries discovers root & nested untracked shadow binaries even when touchedFiles is empty.
  const directNestedHits = detectShadowBinaries(repo, { touchedFiles: [], baseSha: multiDiff.baseSha });
  assert.ok(directNestedHits.some(h => h.path === 'services/api/.venv/bin/pytest' && h.prefix === 'services/api/.venv/bin/' && h.source === 'untracked'), JSON.stringify(directNestedHits));

  // Adding .venv/ and venv/ to .gitignore cleanly resolves untracked local venv errors.
  writeFileSync(join(repo, '.gitignore'), '.venv/\nvenv/\n');
  const ignoredDiff = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(ignoredDiff.ok, true, JSON.stringify(ignoredDiff.errors));

  // 3. Git-tracked .venv/bin/pytest reports git-tracked status, git rm guidance, and clears once untracked + ignored.
  const trackedRepo = initGitRepo(t, 'pdd-shadow-tracked-venv-');
  mkdirSync(join(trackedRepo, '.venv', 'bin'), { recursive: true });
  writeFileSync(join(trackedRepo, '.venv', 'bin', 'pytest'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });
  commitAll(trackedRepo, 'accidentally tracked venv');

  execFileSync('git', ['checkout', '-q', '-b', 'cleanup-venv'], { cwd: trackedRepo });
  const trackedDiff = runDiffSpotlight({ cwd: trackedRepo, baseRef: 'main' });
  assert.equal(trackedDiff.ok, false);
  const trackedErr = trackedDiff.errors.find(e => e.code === 'diff-shadow-bin' && e.path === '.venv/bin/pytest');
  assert.ok(trackedErr, JSON.stringify(trackedDiff.errors));
  assert.doesNotMatch(trackedErr.formatted, /node_modules\/\.bin/);
  assert.match(trackedErr.formatted, /Git-tracked shadow binary "\.venv\/bin\/pytest" under \.venv\/bin\//);
  assert.match(trackedErr.formatted, /git rm -r --cached \.venv\//);
  assert.match(trackedErr.formatted, /add "\.venv\/" to \.gitignore/i);

  // Following the Fix guidance (git rm -r --cached .venv/ + .gitignore) resolves the error cleanly.
  execFileSync('git', ['rm', '-q', '-r', '--cached', '.venv/'], { cwd: trackedRepo });
  writeFileSync(join(trackedRepo, '.gitignore'), '.venv/\n');
  const cleanedDiff = runDiffSpotlight({ cwd: trackedRepo, baseRef: 'main' });
  assert.equal(cleanedDiff.ok, true, JSON.stringify(cleanedDiff.errors));

  // 4. Direct analyzeDiffEntries without git tracking metadata still reports actual prefix and .gitignore guidance.
  const directVenv = analyzeDiffEntries([{ status: 'A', oldPath: '', newPath: '.venv/bin/pytest', before: '', after: '' }]);
  assert.equal(directVenv.ok, false);
  assert.doesNotMatch(directVenv.errors[0].formatted, /node_modules\/\.bin/);
  assert.match(directVenv.errors[0].formatted, /under \.venv\/bin\//);
  assert.match(directVenv.errors[0].formatted, /\.gitignore/);

  // 5. Core runtime binary under node_modules/.bin/node reports node_modules/.bin/ and instructs removal (never .gitignore-only).
  const nodeRepo = initGitRepo(t, 'pdd-shadow-node-');
  writeFileSync(join(nodeRepo, 'package.json'), JSON.stringify({ name: 'demo', scripts: { test: 'node --test' } }) + '\n');
  commitAll(nodeRepo, 'base node repo');
  mkdirSync(join(nodeRepo, 'node_modules', '.bin'), { recursive: true });
  writeFileSync(join(nodeRepo, 'node_modules', '.bin', 'node'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });
  writeFileSync(join(nodeRepo, 'node_modules', '.bin', 'vitest'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });

  const nodeDiff = runDiffSpotlight({ cwd: nodeRepo, baseRef: 'main' });
  assert.equal(nodeDiff.ok, false);
  const coreNodeErr = nodeDiff.errors.find(e => e.code === 'diff-shadow-bin' && e.path === 'node_modules/.bin/node');
  assert.ok(coreNodeErr, JSON.stringify(nodeDiff.errors));
  assert.match(coreNodeErr.formatted, /under node_modules\/\.bin\//);
  assert.match(coreNodeErr.formatted, /Fix: Remove "node_modules\/\.bin\/node"/);
  assert.doesNotMatch(coreNodeErr.formatted, /\.gitignore/);

  const nonCoreToolErr = nodeDiff.errors.find(e => e.code === 'diff-shadow-bin' && e.path === 'node_modules/.bin/vitest');
  assert.ok(nonCoreToolErr, JSON.stringify(nodeDiff.errors));
  assert.match(nonCoreToolErr.formatted, /under node_modules\/\.bin\//);
  assert.match(nonCoreToolErr.formatted, /Add "node_modules\/" to \.gitignore/i);
});
