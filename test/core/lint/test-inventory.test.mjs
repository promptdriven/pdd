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
  detectTestLanguage,
  extractTestCases,
  findConflictMarkers,
  findExecutableOnlyMarkers,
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

test('extractTestCases fixes Prettier semi:false, Vitest timeouts, multiline expect(), and Go/Python test + skip detection', () => {
  // JS/TS: Prettier semi: false + Vitest timeout + multiline expect().
  const jsSrc = [
    "import { test, expect } from 'vitest'",
    "test('handles semi false and multiline expect', () => {",
    '  const result = compute(42)',
    '  expect(',
    '    result.total',
    '  ).toBe(42)',
    '}, 10000)',
    "it.skip('deferred case', () => {",
    '  expect(1).toBe(1)',
    '})',
  ].join('\n');
  const jsInv = extractTestCases(jsSrc, 'js');
  assert.equal(jsInv.cases.length, 2);
  assert.equal(jsInv.cases[0].name, 'handles semi false and multiline expect');
  assert.deepEqual(jsInv.cases[0].skips, []);
  assert.ok(jsInv.cases[0].assertions.length >= 1, `multiline expect() counted: ${JSON.stringify(jsInv.cases[0])}`);
  assert.equal(jsInv.cases[1].name, 'deferred case');
  assert.ok(jsInv.cases[1].skips.length >= 1);

  // Go: func Test*, t.Run, t.Skip, t.Error/t.Fatal.
  const goSrc = [
    'package calc',
    'import "testing"',
    'func TestAdd(t *testing.T) {',
    '  if 1+1 != 2 { t.Fatalf("bad math") }',
    '  t.Run("negative", func(t *testing.T) {',
    '    if -1+1 != 0 { t.Error("bad neg") }',
    '  })',
    '}',
    'func TestSkipped(t *testing.T) {',
    '  t.Skip("pending")',
    '}',
  ].join('\n');
  const goInv = extractTestCases(goSrc, 'go');
  assert.deepEqual(goInv.cases.map(x => x.name), ['TestAdd', 'negative', 'TestSkipped']);
  assert.ok(goInv.cases[0].assertions.length >= 1);
  assert.ok(goInv.cases[1].assertions.length >= 1);
  assert.ok(goInv.cases[2].skips.length >= 1);

  // Python: def test_*, @unittest.skip, pytest.raises, @pytest.mark.parametrize.
  const pySrc = [
    'import pytest, unittest',
    '@pytest.mark.parametrize("x", [1, 2])',
    'def test_positive(x):',
    '    assert x > 0',
    '    with pytest.raises(ValueError):',
    '        int("bad")',
    '@unittest.skip("wip")',
    'def test_later():',
    '    assert True',
  ].join('\n');
  const pyInv = extractTestCases(pySrc, 'py');
  assert.deepEqual(pyInv.cases.map(x => x.name), ['test_positive', 'test_later']);
  assert.deepEqual(pyInv.cases[0].skips, []);
  assert.ok(pyInv.cases[0].assertions.length >= 2, `assert + pytest.raises counted: ${JSON.stringify(pyInv.cases[0])}`);
  assert.ok(pyInv.cases[1].skips.length >= 1);
  assert.ok(pyInv.tableCaseCount >= 2);
});

test('findExecutableOnlyMarkers catches executable .only/fit/fdescribe while ignoring comments, strings, regexes, and fixtures', () => {
  const src = [
    '// test.only("commented out")',
    'const sample = "it.only(\'in string\')";',
    'const re = /describe\\.only\\(/;',
    "test.only('real focused test', () => {});",
    "fit('focused jasmine test', () => {});",
  ].join('\n');
  const hits = findExecutableOnlyMarkers(src, 'test/focus.test.mjs');
  assert.equal(hits.length, 2, JSON.stringify(hits));
  assert.equal(hits[0].line, 4);
  assert.equal(hits[1].line, 5);

  assert.deepEqual(findExecutableOnlyMarkers(src, 'test/fixtures/sample.test.mjs'), []);

  const pyFocus = '# @pytest.mark.only\n@pytest.mark.only\ndef test_one(): pass\n';
  const pyHits = findExecutableOnlyMarkers(pyFocus, 'tests/test_focus.py');
  assert.equal(pyHits.length, 1);
  assert.equal(pyHits[0].line, 2);
});

test('runDiffSpotlight compares BASE..WORKTREE, excludes helpers/fixtures/mocks, tracks cross-file moves + snapshots + harness edits, and hard-fails .only/conflicts/misplaced prompts', t => {
  const repo = initGitRepo(t, 'pdd-diff-spotlight-');
  mkdirSync(join(repo, 'test', 'helpers'), { recursive: true });
  mkdirSync(join(repo, 'test', 'fixtures'), { recursive: true });
  mkdirSync(join(repo, 'test', '__snapshots__'), { recursive: true });
  mkdirSync(join(repo, 'src'), { recursive: true });

  writeFileSync(join(repo, 'package.json'), JSON.stringify({ name: 'demo', scripts: { test: 'node --test' } }, null, 2) + '\n');
  writeFileSync(join(repo, 'test', 'old.test.mjs'), "test('migrated case', () => { assert.equal(1, 1); });\ntest('deleted case', () => { assert.equal(2, 2); });\n");
  writeFileSync(join(repo, 'test', 'helpers', 'util.mjs'), "export function test() {}\n");
  writeFileSync(join(repo, 'test', '__snapshots__', 'app.snap'), 'snap v1\n');
  commitAll(repo, 'base');

  execFileSync('git', ['checkout', '-q', '-b', 'feature'], { cwd: repo });

  // Move 'migrated case' to new.test.mjs (untracked!) and remove 'deleted case' from old.test.mjs.
  writeFileSync(join(repo, 'test', 'old.test.mjs'), '');
  writeFileSync(join(repo, 'test', 'new.test.mjs'), "test('migrated case', () => { assert.equal(1, 1); });\n");
  // Modify helper (must be excluded from test counts), snapshot, and package.json scripts.test.
  writeFileSync(join(repo, 'test', 'helpers', 'util.mjs'), "export function test() { return 1; }\n");
  writeFileSync(join(repo, 'test', '__snapshots__', 'app.snap'), 'snap v2\n');
  writeFileSync(join(repo, 'package.json'), JSON.stringify({ name: 'demo', scripts: { test: 'node --test --concurrency=1' } }, null, 2) + '\n');

  const clean = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(clean.ok, true, JSON.stringify(clean.errors));
  assert.deepEqual(clean.movedTests, [{ name: 'migrated case', from: 'test/old.test.mjs', to: 'test/new.test.mjs' }]);
  assert.deepEqual(clean.removedTests, [{ name: 'deleted case', path: 'test/old.test.mjs', line: 2 }]);
  assert.deepEqual(clean.snapshotEdits, ['test/__snapshots__/app.snap']);
  assert.ok(clean.harnessEdits.some(h => h.includes('package.json')));
  assert.ok(clean.advisories.some(a => a.includes('moved across files')));
  assert.ok(clean.advisories.some(a => a.includes('test(s) removed')));

  // Now inject hard-fail violations into worktree: executable .only, conflict markers, and misplaced test prompt!
  writeFileSync(join(repo, 'test', 'new.test.mjs'), "test.only('migrated case', () => { assert.equal(1, 1); });\n");
  writeFileSync(join(repo, 'src', 'conflict.mjs'), '<<<<<<< HEAD\nconst a = 1;\n=======\nconst a = 2;\n>>>>>>> main\n');
  mkdirSync(join(repo, 'prompts', 'test'), { recursive: true });
  writeFileSync(join(repo, 'prompts', 'test', 'bad.prompt.md'), '# Bad test prompt\n');

  assert.equal(findConflictMarkers('<<<<<<< HEAD\n=======\n>>>>>>> main\n', 'src/conflict.mjs').length, 1);

  const failed = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(failed.ok, false);
  const codes = new Set(failed.errors.map(e => e.code));
  assert.ok(codes.has('diff-focus-only'), `missing diff-focus-only: ${JSON.stringify(failed.errors)}`);
  assert.ok(codes.has('diff-conflict-marker'), `missing diff-conflict-marker: ${JSON.stringify(failed.errors)}`);
  assert.ok(codes.has('misplaced-test-prompt'), `missing misplaced-test-prompt: ${JSON.stringify(failed.errors)}`);
  for (const err of failed.errors) {
    assert.match(err.formatted, /Fix:.*Rerun: `pdd lint --diff`/);
  }
});

test('Astra #1 + #12: invalid base ref fails closed, .only.each & multiline .only caught, orphan conflict markers caught, Git R100 rename reported as Moved, and bare expect() drops caught', t => {
  // #12a + Astra R2 #9: .only.each, tagged-template .only.each`...`, and multiline test\n  .only(...)
  const focusSrc = [
    "test.only.each([1, 2])('case %i', n => expect(n).toBe(n));",
    "it.only.each([1])('it case', n => expect(n).toBe(n));",
    "describe.only.each([1])('suite', () => {});",
    'test',
    "  .only('multiline focus', () => {});",
    "test.only.each`a | b`('tagged %i', () => {});",
    "it.only.each`a`('tagged it', () => {});",
    "describe.only.each`a`('tagged describe', () => {});",
  ].join('\n');
  const onlyHits = findExecutableOnlyMarkers(focusSrc, 'test/only-variants.test.mjs');
  assert.equal(onlyHits.length, 7, JSON.stringify(onlyHits));
  assert.deepEqual(onlyHits.map(h => h.line), [1, 2, 3, 4, 6, 7, 8]);

  // #12b + Astra R2 #9: orphan/partial conflict markers including diff3 `|||||||`
  assert.equal(findConflictMarkers('const a = 1;\n=======\nconst b = 2;\n', 'src/partial.mjs').length, 1);
  assert.equal(findConflictMarkers('<<<<<<< HEAD\nconst a = 1;\n', 'src/unclosed.mjs').length, 1);
  assert.equal(findConflictMarkers('const a = 1;\n>>>>>>> main\n', 'src/tail.mjs').length, 1);
  assert.equal(findConflictMarkers('const a = 1;\n||||||| parent of abc\nconst b = 2;\n', 'src/diff3.mjs').length, 1);

  // #12d + Astra R2 #9: bare expect(x), expect(x).not, and expect(x).toBe (no call) MUST NOT count; Chai terminal props & invoked matchers DO count!
  const beforeTest = "test('checks total', () => {\n  expect(total).toBe(42);\n  expect(name).not.toBeNull();\n  expect(flag).to.be.true;\n});\n";
  const strippedTest = "test('checks total', () => {\n  expect(total);\n  expect(name).not;\n  expect(flag).toBe;\n  expect(flag).to.be.true;\n});\n";
  assert.equal(extractTestCases(beforeTest, 'js').cases[0].assertions.length, 3);
  assert.equal(extractTestCases(strippedTest, 'js').cases[0].assertions.length, 1);

  // #1 + #12c: invalid base ref fails closed (`baseAvailable: false`) & Git R100 rename reported as Moved!
  const repo = initGitRepo(t, 'pdd-diff-astra12-');
  mkdirSync(join(repo, 'test'), { recursive: true });
  writeFileSync(join(repo, 'test', 'alpha.test.mjs'), beforeTest);
  commitAll(repo, 'base');

  const badBase = runDiffSpotlight({ cwd: repo, baseRef: 'refs/heads/does-not-exist' });
  assert.equal(badBase.ok, false);
  assert.equal(badBase.baseAvailable, false);
  assert.ok(badBase.errors.some(e => e.code === 'diff-base-unavailable'));

  execFileSync('git', ['checkout', '-q', '-b', 'rename-and-drop'], { cwd: repo });
  execFileSync('git', ['mv', 'test/alpha.test.mjs', 'test/beta.test.mjs'], { cwd: repo });
  commitAll(repo, 'pure R100 rename');

  const renamed = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(renamed.ok, true);
  assert.equal(renamed.baseAvailable, true);
  assert.deepEqual(renamed.movedTests, [{ name: 'checks total', from: 'test/alpha.test.mjs', to: 'test/beta.test.mjs' }]);

  // Now strip `.toBe(42)` leaving bare `expect(total);` -> caught as assertion drop!
  writeFileSync(join(repo, 'test', 'beta.test.mjs'), strippedTest);
  const dropped = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(dropped.assertionDrops.length, 1);
  assert.equal(dropped.assertionDrops[0].before, 3);
  assert.equal(dropped.assertionDrops[0].after, 1);
});

test('Rust test detection supports tests/**/*.rs, *_test.rs, inline #[cfg(test)], #[test], #[ignore], #[should_panic], and diff spotlight tracking', t => {
  assert.equal(detectTestLanguage('tests/integration.rs'), 'rs');
  assert.equal(detectTestLanguage('src/billing_test.rs'), 'rs');
  assert.equal(detectTestLanguage('tests/helpers/fixtures.rs'), null);
  assert.equal(detectTestLanguage('src/lib.rs'), null);
  assert.equal(detectTestLanguage('src/lib.rs', '#[cfg(test)]\nmod tests {\n  #[test]\n  fn ok() {}\n}\n'), 'rs');

  const rsSrc = [
    '#[cfg(test)]',
    'mod tests {',
    '    #[test]',
    '    fn adds_correctly() {',
    '        assert_eq!(1 + 1, 2);',
    '        assert!(true);',
    '    }',
    '',
    '    #[tokio::test]',
    '    #[ignore = "waiting on upstream"]',
    '    async fn skipped_async_case() {',
    '        assert_ne!(1, 2);',
    '    }',
    '',
    '    #[test]',
    '    #[should_panic(expected = "boom")]',
    '    fn panics_on_zero() {',
    '        panic!("boom");',
    '    }',
    '}',
  ].join('\n');

  const inv = extractTestCases(rsSrc, 'rs');
  assert.deepEqual(inv.cases.map(c => c.name), ['adds_correctly', 'skipped_async_case', 'panics_on_zero']);
  assert.equal(inv.cases[0].assertions.length, 2);
  assert.deepEqual(inv.cases[0].skips, []);
  assert.equal(inv.cases[1].skips.length, 1);
  assert.match(inv.cases[1].skips[0], /#\[ignore/);
  assert.ok(inv.cases[2].assertions.length >= 2, 'counts #[should_panic] and panic!');

  const repo = initGitRepo(t, 'pdd-diff-rust-');
  mkdirSync(join(repo, 'tests'), { recursive: true });
  mkdirSync(join(repo, 'src'), { recursive: true });
  writeFileSync(join(repo, 'tests', 'ledger.rs'), [
    '#[test]',
    'fn keeps_balance() {',
    '    assert_eq!(10, 10);',
    '    assert!(10 > 0);',
    '}',
    '#[test]',
    'fn removed_case() {',
    '    assert!(true);',
    '}',
  ].join('\n') + '\n');
  commitAll(repo, 'rust base');

  execFileSync('git', ['checkout', '-q', '-b', 'rust-changes'], { cwd: repo });
  writeFileSync(join(repo, 'tests', 'ledger.rs'), [
    '#[test]',
    '#[ignore]',
    'fn keeps_balance() {',
    '    assert_eq!(10, 10);',
    '}',
  ].join('\n') + '\n');

  const diff = runDiffSpotlight({ cwd: repo, baseRef: 'main' });
  assert.equal(diff.ok, true, JSON.stringify(diff.errors));
  assert.deepEqual(diff.removedTests.map(r => r.name), ['removed_case']);
  assert.equal(diff.newSkips.length, 1);
  assert.equal(diff.newSkips[0].name, 'keeps_balance');
  assert.equal(diff.assertionDrops.length, 1);
  assert.equal(diff.assertionDrops[0].before, 2);
  assert.equal(diff.assertionDrops[0].after, 1);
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
