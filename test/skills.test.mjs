import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readFileSync, readdirSync, statSync } from 'node:fs';
import { dirname, join, normalize } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('..', import.meta.url));
const skills = join(root, 'skills');
const read = rel => readFileSync(join(skills, rel), 'utf8');

const RETIRED_SKILLS = ['pdd-autopilot', 'pdd-setup', 'pdd-bug', 'pdd-feature', 'pdd-graph', 'pdd-product', 'pdd-prompting', 'pdd-small-change'];
const EXPECTED_PDD_REFERENCES = [
  'code-space.md',
  'product.md',
  'prompting.md',
  'review.md',
  'screens.md',
  'stories.md',
];
const EXPECTED_PDD_EXAMPLES = [
  'examples/cli-service/prompts/loan.prompt.md',
  'examples/cli-service/tests/return-book.json',
  'examples/cli-service/user_stories/return-book.md',
  'examples/interactive-app/prompts/parking-meter.prompt.md',
  'examples/interactive-app/prompts/views/ready__panel.ui.svg',
  'examples/interactive-app/tests/add-parking-time.json',
  'examples/interactive-app/user_stories/add-parking-time.md',
  'examples/multi-part/product/map.md',
];
const PDD_CORE_REFERENCES = new Set(['prompting.md', 'stories.md']);
const EXPECTED_AUTOPILOT_FILES = [
  'SKILL.md',
  'playbooks/build-and-ship.md',
  'playbooks/review-and-retro.md',
  'playbooks/triage-and-pick.md',
  'templates/PRD.md',
  'templates/REVIEW.md',
  'templates/WORKFLOW.md',
];

const filesUnder = dir => readdirSync(dir, { withFileTypes: true })
  .flatMap(entry => entry.isDirectory() ? filesUnder(join(dir, entry.name)) : [join(dir, entry.name)]);

const slugify = heading => heading
  .toLowerCase()
  .replace(/[`()]/g, '')
  .replace(/[^a-z0-9\s-]/g, '')
  .trim()
  .replace(/\s+/g, '-');

test('SKILLS1: bundled skills are /pdd and /autopilot under line and byte caps, with legacy folders retired', () => {
  assert.deepEqual(readdirSync(skills).sort(), ['autopilot', 'pdd']);
  for (const name of RETIRED_SKILLS) {
    assert.equal(existsSync(join(skills, name)), false, `${name} is retired`);
  }

  const pddSkill = read('pdd/SKILL.md');
  assert.match(pddSkill, /^---\n[\s\S]*?name: pdd\n[\s\S]*?\n---\n/);
  assert.doesNotMatch(pddSkill, /^disable-model-invocation:\s*true$/m);
  const pddLines = pddSkill.trimEnd().split('\n').length;
  assert.ok(pddLines <= 140, `skills/pdd/SKILL.md should stay concise (${pddLines} lines <= 140)`);
  const pddBytes = Buffer.byteLength(pddSkill, 'utf8');
  assert.ok(pddBytes <= 6144, `skills/pdd/SKILL.md should stay <= 6 KB (${pddBytes} bytes <= 6144)`);

  const autoSkill = read('autopilot/SKILL.md');
  assert.match(autoSkill, /^---\n[\s\S]*?name: autopilot\n[\s\S]*?\n---\n/);
  assert.match(autoSkill, /^disable-model-invocation:\s*true$/m);
  const autoLines = autoSkill.trimEnd().split('\n').length;
  assert.ok(autoLines <= 100, `skills/autopilot/SKILL.md should stay concise (${autoLines} lines <= 100)`);
  const autoBytes = Buffer.byteLength(autoSkill, 'utf8');
  assert.ok(autoBytes <= 6144, `skills/autopilot/SKILL.md should stay <= 6 KB (${autoBytes} bytes <= 6144)`);
});

test('SKILLS2: skill files stay bounded with zero dead commands or legacy terms', () => {
  assert.deepEqual(readdirSync(join(skills, 'pdd/references')).sort(), EXPECTED_PDD_REFERENCES);
  const pddSkill = read('pdd/SKILL.md');
  for (const ref of EXPECTED_PDD_REFERENCES) {
    assert.ok(pddSkill.includes(`references/${ref}`), `skills/pdd/SKILL.md links references/${ref}`);
    const full = join(skills, 'pdd/references', ref);
    const bytes = statSync(full).size;
    const maxBytes = PDD_CORE_REFERENCES.has(ref) ? 8192 : 15360;
    const lines = readFileSync(full, 'utf8').trimEnd().split('\n').length;
    assert.ok(bytes > 200 && bytes <= maxBytes, `references/${ref} has ${bytes} bytes, expected 201–${maxBytes}`);
    assert.ok(lines <= 200, `references/${ref} line count (${lines}) must be <= 200`);
  }

  const allPddFiles = filesUnder(join(skills, 'pdd'));
  assert.equal(allPddFiles.length, 1 + EXPECTED_PDD_REFERENCES.length + EXPECTED_PDD_EXAMPLES.length, 'skills/pdd contains only SKILL.md, references, and examples');
  for (const file of allPddFiles) {
    const text = readFileSync(file, 'utf8');
    assert.doesNotMatch(text, /\bpdd (?:check|try|session|product|workflow)\b/i, `dead/retired command in ${file}`);
    assert.doesNotMatch(text, /--local\b/, `deprecated --local flag in ${file}`);
    assert.doesNotMatch(text, /\.schema\.json\b|\bapp\.json\b|\bapp-map\b|\bpdd-interface\b|\bRuntime interface\b/i, `retired format mention in ${file}`);
    assert.doesNotMatch(text, /\bPDD Simulator\b/, `retired PDD Simulator term in ${file}`);
    // Stage 0 Skill Linter checks: no domain-overfit sample app names, and exit 4 is never a "server" failure.
    assert.doesNotMatch(
      text,
      /\b(?:snake|2048|task-manager)\b/i,
      `sample app name leak in ${file}`,
    );
    assert.doesNotMatch(
      text,
      /\bserver\s+`?4`?\b|\bexit\s+`?4`?[^\n]{0,40}\bserver\b|\bserver\b[^\n]{0,40}\bexit\s+`?4`?\b/i,
      `exit 4 mislabeled as server failure in ${file}`,
    );
  }

  const autoDir = join(skills, 'autopilot');
  const autoRel = filesUnder(autoDir).map(f => f.slice(autoDir.length + 1)).sort();
  assert.deepEqual(autoRel, EXPECTED_AUTOPILOT_FILES);
  for (const rel of EXPECTED_AUTOPILOT_FILES) {
    const full = join(autoDir, rel);
    const bytes = statSync(full).size;
    const lines = readFileSync(full, 'utf8').trimEnd().split('\n').length;
    assert.ok(bytes > 200 && bytes <= 16384, `autopilot/${rel} size (${bytes} bytes) within bounds`);
    assert.ok(lines <= 160, `autopilot/${rel} line count (${lines}) must be <= 160`);
    const text = readFileSync(full, 'utf8');
    assert.doesNotMatch(text, /\bReset Credits\b|\b0 RC\b/, `internal RC leak in autopilot/${rel}`);
    assert.doesNotMatch(text, /\bPDD Simulator\b/, `retired PDD Simulator term in autopilot/${rel}`);
    assert.doesNotMatch(text, /\bpdd (?:check|try|session|product|workflow)\b|--local\b/i, `dead/retired command in autopilot/${rel}`);
    assert.doesNotMatch(text, /\.schema\.json\b|\bapp\.json\b|\bapp-map\b|\bpdd-interface\b|\bRuntime interface\b/i, `retired format mention in autopilot/${rel}`);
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

test('SKILLS4: root guide mirrors stay removed and autopilot workflow template lives in skills/autopilot/templates/WORKFLOW.md', () => {
  assert.equal(existsSync(join(root, 'skills/autopilot/templates/WORKFLOW.md')), true);
  assert.equal(existsSync(join(root, 'crates/pdd-autopilot')), false, 'redundant Rust autopilot orchestrator crate stays removed');
  assert.equal(existsSync(join(skills, 'pdd/references/WORKFLOW.md')), false, 'autopilot playbooks live outside skills/pdd/');
  assert.equal(existsSync(join(root, 'RUNBOOK.md')), false, 'root RUNBOOK.md mirror removed');
  assert.equal(existsSync(join(root, 'docs/prompting-guide.md')), false, 'docs/prompting-guide.md mirror removed');
  assert.equal(existsSync(join(root, 'docs/story-guide.md')), false, 'docs/story-guide.md mirror removed');
});

test('SKILLS5: pdd-setup embeds canonical skills/pdd/ and skills/autopilot/ directly with zero assets/skills mirror', () => {
  assert.equal(
    existsSync(join(root, 'crates/pdd-setup/assets/skills')),
    false,
    'crates/pdd-setup/assets/skills mirror must stay deleted',
  );
  const bundled = readFileSync(join(root, 'crates/pdd-setup/src/skills/bundled.rs'), 'utf8');
  assert.match(bundled, /pub const PDD_SKILL_NAMES:\s*&\[&str\]\s*=\s*&\["pdd",\s*"autopilot"\];/);
  assert.match(bundled, /"pdd-autopilot"/, 'old pdd-autopilot must stay in RETIRED_SKILL_NAMES');
  const embeds = relPath => {
    const escaped = relPath.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    return new RegExp(`include_str!\\(\\s*"${escaped}"\\s*\\)`).test(bundled);
  };
  for (const rel of ['SKILL.md', ...EXPECTED_PDD_REFERENCES.map(r => `references/${r}`), ...EXPECTED_PDD_EXAMPLES]) {
    assert.ok(
      embeds(`../../../../skills/pdd/${rel}`),
      `bundled.rs must embed canonical skills/pdd/${rel} directly`,
    );
  }
  for (const rel of EXPECTED_AUTOPILOT_FILES) {
    assert.ok(
      embeds(`../../../../skills/autopilot/${rel}`),
      `bundled.rs must embed canonical skills/autopilot/${rel} directly`,
    );
  }
});

test('SKILLS6: built-in pdd lint --ai review checklists stay bounded and wired', () => {
  const source = readFileSync(join(root, 'crates/pdd-lint/src/ai_lint/checklists.rs'), 'utf8');
  const builtins = new Map(
    [...source.matchAll(/pub const CHECKLIST_(\w+)_MD: &str = r####"([\s\S]*?)"####;/g)]
      .map(([, name, text]) => [name.toLowerCase(), text]),
  );
  for (const name of ['contracts', 'coverage', 'security']) {
    assert.ok(builtins.has(name), `checklists.rs defines CHECKLIST_${name.toUpperCase()}_MD`);
    const words = builtins.get(name).trim().split(/\s+/).filter(Boolean).length;
    assert.ok(words > 40 && words <= 400, `CHECKLIST_${name.toUpperCase()}_MD word count (${words}) must be <= 400`);
    assert.match(source, new RegExp(`"${name}" => Some\\(CHECKLIST_${name.toUpperCase()}_MD\\)`), `builtin_checklist_text serves ${name}`);
  }
});

test('SKILLS7: public packaged skills and docs contain zero internal leak tokens', () => {
  const leakPatterns = [
    { label: 'personal maintainer name', re: /\bserhan\b/i },
    { label: 'internal/nonexistent model name', re: /\b(?:claude-opus-5-\d+|gpt-6\.\d+(?:-\w+)?)\b/i },
    { label: 'hardcoded Android test framework scar', re: /\brobolectric\b/i },
    { label: 'local host home path', re: /(?:\/Users\/serhan|\/home\/ubuntu)\b/i },
  ];
  const targets = [
    ...filesUnder(join(skills, 'pdd')),
    ...filesUnder(join(skills, 'autopilot')),
    ...filesUnder(join(root, 'docs')),
  ].filter(f => f.endsWith('.md'));
  assert.ok(targets.length > 0, 'expected packaged autopilot and docs markdown files');

  const violations = [];
  for (const absFile of targets) {
    const rel = absFile.slice(root.length + (root.endsWith('/') ? 0 : 1));
    const lines = readFileSync(absFile, 'utf8').split('\n');
    lines.forEach((line, idx) => {
      for (const { label, re } of leakPatterns) {
        const hit = line.match(re);
        if (hit) violations.push(`${rel}:${idx + 1} (${label}): ${hit[0]}`);
      }
    });
  }
  assert.deepEqual(violations, [], `internal leak token(s) found in public packaged files:\n${violations.join('\n')}`);
});
