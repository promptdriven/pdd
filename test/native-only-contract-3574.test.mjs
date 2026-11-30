import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { lintRepoProject } from '../src/repo-hygiene-lint.mjs';

function makeTempGitRepo(t, prefix = 'pdd-3574-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  execFileSync('git', ['init', '-q', dir]);
  execFileSync('git', ['-C', dir, 'config', 'user.name', 'Test']);
  execFileSync('git', ['-C', dir, 'config', 'user.email', 'test@example.com']);
  return dir;
}

function writeFile(root, rel, content) {
  const abs = join(root, rel);
  mkdirSync(dirname(abs), { recursive: true });
  writeFileSync(abs, content);
}

function commitAll(root, msg = 'init') {
  execFileSync('git', ['-C', root, 'add', '.']);
  execFileSync('git', ['-C', root, 'commit', '-qm', msg]);
}

test('3574 Part 4: Layer-1 lintRepoProject remains PDD-files-only (zero code-test noise)', (t) => {
  const repo = makeTempGitRepo(t, 'pdd-3574-native-lint-');
  writeFile(repo, 'prompts/trust/service.prompt.md', '---\nkind: native-only\nreason: Real SQLite adapter.\n---\n\n# Trust service\n\nOwn `src/trust/service.mjs`.\n\n## Dependencies\nNone.\n');
  writeFile(repo, 'src/trust/service.mjs', '// Prompt: prompts/trust/service.prompt.md\nexport function createTrustService(db) { return db; }\n');
  commitAll(repo, 'clean native-only service');
  const coreLint = lintRepoProject({ root: repo });
  assert.equal(coreLint.ok, true);
  assert.equal(coreLint.findings.some((f) => f.code === 'native-only-contract-incomplete'), false);
});

test('3574 docs & skills: prompting, product, and verification references define native-only contract and all 4 real-host classes without history words', () => {
  const promptingDoc = readFileSync(join(process.cwd(), 'skills/pdd/references/prompting.md'), 'utf8');
  const productDoc = readFileSync(join(process.cwd(), 'skills/pdd/references/product.md'), 'utf8');
  const verificationDoc = readFileSync(join(process.cwd(), 'skills/pdd/references/verification.md'), 'utf8');

  assert.match(promptingDoc, /## 3\. Dependency declarations and `kind: native-only`/);
  assert.match(promptingDoc, /Boundary & runtime contract/);
  assert.match(promptingDoc, /Error mapping & failure behavior/);
  assert.match(promptingDoc, /Real-host verification cases/);
  assert.match(promptingDoc, /complete executable boundary specification/i);
  assert.match(productDoc, /## 5\. `kind: native-only` boundary specs/);
  assert.match(productDoc, /prompting\.md#3-dependency-declarations-and-kind-native-only/);
  assert.doesNotMatch(productDoc, /thin\s+`kind: native-only`/i);

  for (const needle of [
    'nested OS sandbox',
    '/dev/tty',
    'multi-turn Turn 1 → Turn 2 CLI state',
    '4 KiB',
  ]) {
    assert.ok(verificationDoc.includes(needle), `skills/pdd/references/verification.md missing: ${needle}`);
  }

  for (const [name, content] of [
    ['skills/pdd/references/prompting.md', promptingDoc],
    ['skills/pdd/references/product.md', productDoc],
    ['skills/pdd/references/verification.md', verificationDoc],
  ]) {
    assert.doesNotMatch(content, /\b(?:no longer|used to|was renamed|moved to|since 0\.1|New in)\b/i, `${name} must use timeless current wording`);
  }
});

