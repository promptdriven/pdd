import '../../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { lintRepoProject } from '../../../src/core/lint/project-lint.mjs';
import { formatDiagnosticLine } from '../../../src/core/lint/diagnostics.mjs';
import { lintRepoAntiPatterns } from '../../../src/repo-hygiene-lint.mjs';

function initGitRepo(t, prefix) {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  execFileSync('git', ['init', '-q'], { cwd: dir });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd: dir });
  execFileSync('git', ['config', 'user.email', 'test@example.com'], { cwd: dir });
  return dir;
}

function commitAll(dir, msg = 'init') {
  execFileSync('git', ['add', '.'], { cwd: dir });
  execFileSync('git', ['commit', '-q', '-m', msg], { cwd: dir });
}

test('broken-prompt-header fails as error on nonexistent prompt path with 4-part fix and ignores stale sha256 when prompt exists', t => {
  const repo = initGitRepo(t, 'pdd-core-header-');
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'src'), { recursive: true });

  writeFileSync(join(repo, 'prompts', 'ok.prompt.md'), '# Ok\n\nOwn `src/ok.mjs`.\n\n## Dependencies\nNone.\n');
  writeFileSync(
    join(repo, 'src', 'ok.mjs'),
    `// Generated from prompts/ok.prompt.md (sha256: ${'0'.repeat(64)}).\nexport const ok = () => 1;\n`,
  );
  writeFileSync(
    join(repo, 'src', 'orphan.mjs'),
    '// Generated from prompts/deleted-module.prompt.md.\nexport const orphan = () => 0;\n',
  );
  commitAll(repo);

  const report = lintRepoProject({ root: repo });
  assert.equal(report.ok, false);
  const broken = report.findings.filter(f => f.code === 'broken-prompt-header');
  assert.equal(broken.length, 1);
  assert.equal(broken[0].severity, 'error');
  assert.equal(broken[0].path, 'src/orphan.mjs');
  assert.match(report.errors[0], /Error: prompt ownership: src\/orphan\.mjs:1 \[broken-prompt-header\]/);
  assert.match(broken[0].message, /prompts\/deleted-module\.prompt\.md/);
  assert.match(broken[0].message, /Fix:/);
  assert.match(broken[0].message, /Rerun: `pdd lint/);
  assert.equal(report.findings.some(f => f.path === 'src/ok.mjs' && f.code === 'broken-prompt-header'), false);
});

test('broken-dependency-link accepts existing files and directories, fails closed on missing targets, and prompt-dependency-cycle warns', t => {
  const repo = initGitRepo(t, 'pdd-core-deps-');
  mkdirSync(join(repo, 'prompts', 'sub'), { recursive: true });
  mkdirSync(join(repo, 'src', 'pkg'), { recursive: true });

  writeFileSync(join(repo, 'src', 'pkg', 'index.mjs'), 'export const x = 1;\n');
  writeFileSync(
    join(repo, 'prompts', 'a.prompt.md'),
    '# A\n\n## Dependencies\n- [B](b.prompt.md)\n- [pkg dir](../src/pkg)\n- [missing](ghost.prompt.md)\n',
  );
  writeFileSync(
    join(repo, 'prompts', 'b.prompt.md'),
    '# B\n\n## Dependencies\n- [A](a.prompt.md)\n',
  );
  commitAll(repo);

  const report = lintRepoProject({ root: repo });
  assert.equal(report.ok, false);
  const broken = report.findings.filter(f => f.code === 'broken-dependency-link');
  assert.equal(broken.length, 1, `only missing file should fail, directory link must pass: ${JSON.stringify(broken)}`);
  assert.equal(broken[0].severity, 'error');
  assert.match(broken[0].message, /prompts\/ghost\.prompt\.md/);
  assert.match(broken[0].message, /Fix:.*Rerun: `pdd lint/);

  const cycles = report.findings.filter(f => f.code === 'prompt-dependency-cycle');
  assert.equal(cycles.length, 1);
  assert.equal(cycles[0].severity, 'warn');
});

test('structural Story criteria check warns on standalone Story (story-no-criteria), hard-fails scenario-paired Story (story-missing-criteria), and passes domain specs cleanly', t => {
  const repo = initGitRepo(t, 'pdd-core-story-err-');
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'pdd', 'stories'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });
  mkdirSync(join(repo, 'prompts'), { recursive: true });

  writeFileSync(join(repo, 'prompts', 'checkout.prompt.md'), '# Checkout\n\nPrint receipt.\n');
  writeFileSync(
    join(repo, 'user_stories', 'domain-rich.md'),
    '# Inspect opcode on macOS (Apple Silicon)\n\nAs a hardware engineer, I want `draft => published` status and opcode `0x38` AST bitmask shown for `0123456789abcdef0123456789abcdef01234567`.\n\n## Acceptance criteria\n\n1. Shows "0x38" and exits with code 0.\n',
  );
  writeFileSync(
    join(repo, 'user_stories', 'NOTES.md'),
    '# Release notes\n\nBackground context for reviewers.\n',
  );
  writeFileSync(
    join(repo, 'pdd', 'stories', 'no-criteria.md'),
    '# Missing criteria\n\nAs a shopper, I want a receipt printed after checkout.\n',
  );
  writeFileSync(
    join(repo, 'tests', 'no-criteria.json'),
    JSON.stringify({
      schema_version: 'pdd.scenario.short.v1',
      story_path: 'pdd/stories/no-criteria.md',
      entry_path: 'prompts/checkout.prompt.md',
      steps: [{ id: 's1', op: 'checkout', input: {}, checks: { '1': [['result', '/ok', '=', true]] } }],
    }, null, 2) + '\n',
  );
  commitAll(repo);

  const report = lintRepoProject({ root: repo });
  assert.equal(report.ok, false);
  assert.equal(report.findings.some(f => f.path === 'user_stories/domain-rich.md'), false, `domain-rich Story must produce 0 findings: ${JSON.stringify(report.findings)}`);
  assert.ok(report.warnings.some(w => w.includes('user_stories/NOTES.md') && w.includes('[story-no-criteria]')), JSON.stringify(report.warnings));
  assert.equal(report.errors.some(e => e.includes('user_stories/NOTES.md')), false, 'unpaired NOTES.md must not hard-fail');
  assert.ok(report.errors.some(e => e.includes('pdd/stories/no-criteria.md') && e.includes('[story-missing-criteria]') && e.includes('Fix:')));
});

test('Astra #13: lintRepoAntiPatterns compat export and 4-part fallback with separate Rerun: (standalone prompt without Dependencies stays clean)', t => {
  const line = formatDiagnosticLine(
    { filePath: 'src/billing/tax.mjs', line: 9, code: 'broken-prompt-header', category: 'prompt ownership', detail: 'Missing owner prompt' },
    'error',
  );
  assert.match(line, /^Error: prompt ownership: src\/billing\/tax\.mjs:9 \[broken-prompt-header\] Missing owner prompt\. Fix: Update src\/billing\/tax\.mjs:9 to fix prompt ownership rule "broken-prompt-header".*\. Rerun: `pdd lint`\.$/);

  const warnWithFix = formatDiagnosticLine(
    { filePath: 'prompts/billing.prompt.md', line: 1, code: 'prompt-missing-title', category: 'prompt structure', detail: 'Missing title', fix: 'Add a top-level `# Title` heading' },
    'warn',
  );
  assert.match(warnWithFix, /^Warning: prompt structure: prompts\/billing\.prompt\.md:1 \[prompt-missing-title\] Missing title\. Fix: Add a top-level `# Title` heading\. Rerun: `pdd lint`\.$/);

  const repo = initGitRepo(t, 'pdd-compat-export-');
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'src'), { recursive: true });
  // Standalone prompt without ## Dependencies must produce 0 warnings.
  writeFileSync(join(repo, 'prompts', 'no-deps.prompt.md'), '# No Deps\n\nOwn `src/no-deps.mjs`.\n');
  writeFileSync(join(repo, 'src', 'no-deps.mjs'), '// Prompt: prompts/no-deps.prompt.md\nexport const x = 1;\n');
  // Missing top-level heading still produces prompt-missing-title warning.
  writeFileSync(join(repo, 'prompts', 'untitled.prompt.md'), 'No top heading here.\n');
  commitAll(repo);
  const compatWarns = lintRepoAntiPatterns({ root: repo });
  assert.deepEqual(compatWarns, lintRepoProject({ root: repo }).warnings);
  assert.equal(compatWarns.some(w => w.includes('no-deps.prompt.md')), false);
  assert.ok(compatWarns.some(w => w.includes('[prompt-missing-title]')));
});
