import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readFileSync, readdirSync, statSync } from 'node:fs';
import { dirname, join, normalize } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('..', import.meta.url));
const skills = join(root, 'skills');
const read = rel => readFileSync(join(skills, rel), 'utf8');

const RETIRED_SKILLS = ['pdd-setup', 'pdd-bug', 'pdd-feature', 'pdd-graph', 'pdd-product', 'pdd-prompting', 'pdd-small-change'];
const EXPECTED_REFERENCES = [
  'BREAK-IT.md',
  'PROMPT-REVIEW-RULES.md',
  'SOLVE.md',
  'adversarial-audit.md',
  'formal.md',
  'ports-and-cli.md',
  'product.md',
  'prompting.md',
  'stories.md',
  'ui-and-screens.md',
  'verification.md',
];
const EXPECTED_REVIEW_CHECKLISTS = [
  'abuse.md',
  'contract.md',
  'design.md',
  'interfaces.md',
  'trace.md',
];

const filesUnder = dir => readdirSync(dir, { withFileTypes: true })
  .flatMap(entry => entry.isDirectory() ? filesUnder(join(dir, entry.name)) : [join(dir, entry.name)]);

const slugify = heading => heading
  .toLowerCase()
  .replace(/[`()]/g, '')
  .replace(/[^a-z0-9\s-]/g, '')
  .trim()
  .replace(/\s+/g, '-');

test('SKILLS1: bundled skills are /pdd and /pdd-autopilot, with legacy split skill folders retired', () => {
  assert.deepEqual(readdirSync(skills).sort(), ['pdd', 'pdd-autopilot']);
  for (const name of RETIRED_SKILLS) {
    assert.equal(existsSync(join(skills, name)), false, `${name} is retired`);
  }

  const pddSkill = read('pdd/SKILL.md');
  assert.match(pddSkill, /^---\n[\s\S]*?name: pdd\n[\s\S]*?\n---\n/);
  assert.doesNotMatch(pddSkill, /^disable-model-invocation:\s*true$/m);
  const pddLines = pddSkill.trimEnd().split('\n').length;
  assert.ok(pddLines <= 140, `skills/pdd/SKILL.md should stay concise (${pddLines} lines)`);
});

test('SKILLS2: skills/pdd co-located references exist, stay bounded, and contain zero dead commands', () => {
  assert.deepEqual(readdirSync(join(skills, 'pdd/references')).sort(), [...EXPECTED_REFERENCES, 'review'].sort());
  assert.deepEqual(readdirSync(join(skills, 'pdd/references/review')).sort(), EXPECTED_REVIEW_CHECKLISTS);
  const pddSkill = read('pdd/SKILL.md');
  for (const ref of EXPECTED_REFERENCES) {
    assert.ok(pddSkill.includes(`references/${ref}`), `skills/pdd/SKILL.md links references/${ref}`);
    const bytes = statSync(join(skills, 'pdd/references', ref)).size;
    assert.ok(bytes > 200 && bytes <= 32768, `references/${ref} size (${bytes} bytes) within bounds`);
  }
  for (const checklist of EXPECTED_REVIEW_CHECKLISTS) {
    assert.ok(pddSkill.includes(`references/review/${checklist}`), `skills/pdd/SKILL.md links references/review/${checklist}`);
    const text = read(`pdd/references/review/${checklist}`);
    const words = text.trim().split(/\s+/).filter(Boolean).length;
    assert.ok(words > 40 && words <= 400, `references/review/${checklist} word count (${words}) must be <= 400`);
  }

  for (const file of filesUnder(join(skills, 'pdd'))) {
    const text = readFileSync(file, 'utf8');
    assert.doesNotMatch(text, /\bpdd (?:check|try|session)\b/, `dead command in ${file}`);
  }
});

test('SKILLS3: zero broken local markdown links or heading anchors inside skills/', () => {
  const mdFiles = filesUnder(skills).filter(f => f.endsWith('.md'));
  const slugsByFile = new Map();
  const slugsFor = absPath => {
    if (!slugsByFile.has(absPath)) {
      const content = readFileSync(absPath, 'utf8');
      slugsByFile.set(absPath, new Set(
        [...content.matchAll(/^#{1,6}\s+(.+)$/gm)].map(([, h]) => slugify(h)),
      ));
    }
    return slugsByFile.get(absPath);
  };

  for (const absFile of mdFiles) {
    const rel = absFile.slice(root.length + (root.endsWith('/') ? 0 : 1));
    const text = readFileSync(absFile, 'utf8')
      .replace(/```[\s\S]*?```/g, '')
      .replace(/`[^`\n]+`/g, '');
    for (const [, rawTarget] of text.matchAll(/\[[^\]]+\]\(([^)\s]+)\)/g)) {
      if (/^(?:https?:|mailto:|#)/i.test(rawTarget)) continue;
      const [filePart, anchor] = rawTarget.split('#');
      if (!filePart) continue;
      const resolved = normalize(join(dirname(absFile), filePart));
      assert.ok(existsSync(resolved), `${rel}: broken link target ${rawTarget}`);
      if (anchor && resolved.endsWith('.md')) {
        assert.ok(slugsFor(resolved).has(anchor), `${rel}: broken heading anchor #${anchor} in ${filePart}`);
      }
    }
  }
});

test('SKILLS4: root guide mirrors stay removed and autopilot workflow lives in crates/pdd-autopilot/assets/playbooks/WORKFLOW.md', () => {
  assert.equal(existsSync(join(root, 'crates/pdd-autopilot/assets/playbooks/WORKFLOW.md')), true);
  assert.equal(existsSync(join(skills, 'pdd/references/WORKFLOW.md')), false, 'autopilot playbooks live outside user-facing skills/');
  assert.equal(existsSync(join(root, 'RUNBOOK.md')), false, 'root RUNBOOK.md mirror removed');
  assert.equal(existsSync(join(root, 'docs/prompting-guide.md')), false, 'docs/prompting-guide.md mirror removed');
  assert.equal(existsSync(join(root, 'docs/story-guide.md')), false, 'docs/story-guide.md mirror removed');
});

const relFiles = dir => filesUnder(dir).map(f => f.slice(dir.length + 1)).sort();

test('SKILLS5: every bundled skill and its pdd-setup assets match byte for byte', () => {
  for (const name of ['pdd', 'pdd-autopilot']) {
    const assets = join(root, 'crates/pdd-setup/assets/skills', name);
    const files = relFiles(join(skills, name));
    assert.deepEqual(relFiles(assets), files, `same file list in skills/${name} and crates/pdd-setup/assets/skills/${name}`);
    for (const rel of files) {
      assert.ok(
        readFileSync(join(skills, name, rel)).equals(readFileSync(join(assets, rel))),
        `crates/pdd-setup/assets/skills/${name}/${rel} differs from skills/${name}/${rel}; copy the skills/${name} file over it`,
      );
    }
  }
});

test('SKILLS6: review checklists match the built-in pdd lint --ai copies byte for byte', () => {
  const source = readFileSync(join(root, 'crates/pdd-lint/src/ai_lint/checklists.rs'), 'utf8');
  const builtins = new Map(
    [...source.matchAll(/pub const CHECKLIST_(\w+)_MD: &str = r####"([\s\S]*?)"####;/g)]
      .map(([, name, text]) => [name.toLowerCase(), text]),
  );
  const review = join(skills, 'pdd/references/review');
  const names = readdirSync(review).filter(f => f.endsWith('.md')).map(f => f.slice(0, -3)).sort();
  // Every review checklist file has a built-in copy; built-in-only checklists have no file to drift from.
  for (const name of names) assert.ok(builtins.has(name), `checklists.rs has CHECKLIST_${name.toUpperCase()}_MD for review/${name}.md`);
  for (const name of names) {
    // The built-in copy is the file without its final newline, matching the trimmed on-disk read.
    assert.equal(
      `${builtins.get(name)}\n`,
      readFileSync(join(review, `${name}.md`), 'utf8'),
      `CHECKLIST_${name.toUpperCase()}_MD differs from skills/pdd/references/review/${name}.md`,
    );
    assert.match(source, new RegExp(`"${name}" => Some\\(CHECKLIST_${name.toUpperCase()}_MD\\)`), `builtin_checklist_text serves ${name}`);
  }
});
