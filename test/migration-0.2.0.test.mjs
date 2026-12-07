import './helpers/test-home.mjs';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, lstatSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { setupSkills, syncOwnedUserSkills } from '../src/shared/skills-install.mjs';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const BIN = join(ROOT, 'bin', 'pdd.mjs');

function tempDir(t, prefix) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), prefix)));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function writeMarkedSkill(parent, name, version = '0.1.42') {
  const dir = join(parent, name);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, 'SKILL.md'), `---\nname: ${name}\ndescription: Old skill\nmetadata:\n  pdd-skills: ${version}\n---\n`);
  writeFileSync(join(dir, '.pdd-skill.json'), JSON.stringify({ package: 'pdd', version, digest: 'old-digest' }) + '\n');
}

function writeUnmarkedSkill(parent, name) {
  const dir = join(parent, name);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, 'SKILL.md'), `---\nname: ${name}\ndescription: User-managed skill\n---\n`);
}

function git(cwd, args) {
  const env = {
    ...process.env,
    GIT_AUTHOR_NAME: 'Test',
    GIT_AUTHOR_EMAIL: 'test@example.test',
    GIT_COMMITTER_NAME: 'Test',
    GIT_COMMITTER_EMAIL: 'test@example.test',
  };
  return execFileSync('git', args, { cwd, env, encoding: 'utf8' });
}

test('0.1.42 -> 0.2.0 skill sync removes marked split skills (including under Claude plugin) while preserving unmarked and symlinked folders', t => {
  const sandbox = tempDir(t, 'pdd-mig-skills-');
  const home = join(sandbox, 'home');
  const stateDir = join(sandbox, 'state');
  const externalTarget = join(sandbox, 'external-skill');
  mkdirSync(home, { recursive: true });
  mkdirSync(stateDir, { recursive: true });
  mkdirSync(externalTarget, { recursive: true });
  writeFileSync(join(externalTarget, 'SKILL.md'), '---\nname: pdd-graph\ndescription: Symlinked external\n---\n');

  const agentsSkills = join(home, '.agents', 'skills');
  const claudeBase = join(home, '.claude');
  const claudeSkills = join(claudeBase, 'skills');
  mkdirSync(join(claudeBase, 'plugins'), { recursive: true });
  writeFileSync(
    join(claudeBase, 'plugins', 'installed_plugins.json'),
    JSON.stringify({ plugins: { 'pdd@promptdriven': [{ installPath: join(claudeBase, 'plugins/cache/pdd') }] } }),
  );

  // Seed Codex (~/.agents/skills): marked old split skills + unmarked custom copy + symlinked split skill.
  writeMarkedSkill(agentsSkills, 'pdd-feature', '0.1.42');
  writeMarkedSkill(agentsSkills, 'pdd-bug', '0.1.42');
  writeUnmarkedSkill(agentsSkills, 'pdd-prompting');
  symlinkSync(externalTarget, join(agentsSkills, 'pdd-graph'));

  // Seed Claude (~/.claude/skills) with Claude plugin installed: marked old split skills + unmarked + symlinked.
  writeMarkedSkill(claudeSkills, 'pdd-feature', '0.1.42');
  writeMarkedSkill(claudeSkills, 'pdd-small-change', '0.1.42');
  writeMarkedSkill(claudeSkills, 'pdd-product', '0.1.42');
  writeUnmarkedSkill(claudeSkills, 'pdd-bug');
  symlinkSync(externalTarget, join(claudeSkills, 'pdd-graph'));

  // 1. setupSkills installs /pdd in Codex, skips copying /pdd into plugin-managed Claude,
  //    AND STILL cleans marked retired split skills in BOTH Codex and plugin-managed Claude!
  const results = setupSkills({ packageRoot: ROOT, cwd: sandbox, home, env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: home, PATH: '' } });
  const codex = results.find(r => r.agent === 'Codex');
  const claude = results.find(r => r.agent === 'Claude');
  assert.ok(codex && claude);

  assert.equal(existsSync(join(agentsSkills, 'pdd', 'SKILL.md')), true);
  assert.equal(existsSync(join(agentsSkills, 'pdd-feature')), false);
  assert.equal(existsSync(join(agentsSkills, 'pdd-bug')), false);
  assert.equal(existsSync(join(agentsSkills, 'pdd-prompting', 'SKILL.md')), true, 'unmarked skill preserved');
  assert.equal(lstatSync(join(agentsSkills, 'pdd-graph')).isSymbolicLink(), true, 'symlinked skill preserved');

  assert.equal(claude.pluginManaged, true);
  assert.equal(existsSync(join(claudeSkills, 'pdd')), false, 'plugin-managed Claude must not duplicate /pdd');
  assert.equal(existsSync(join(claudeSkills, 'pdd-feature')), false, 'plugin-managed Claude removes marked retired pdd-feature');
  assert.equal(existsSync(join(claudeSkills, 'pdd-small-change')), false, 'plugin-managed Claude removes marked retired pdd-small-change');
  assert.equal(existsSync(join(claudeSkills, 'pdd-product')), false, 'plugin-managed Claude removes marked retired pdd-product');
  assert.equal(existsSync(join(claudeSkills, 'pdd-bug', 'SKILL.md')), true, 'unmarked skill in Claude preserved');
  assert.equal(lstatSync(join(claudeSkills, 'pdd-graph')).isSymbolicLink(), true, 'symlinked skill in Claude preserved');
  assert.ok(claude.removed.includes(join(claudeSkills, 'pdd-feature')));

  // 2. syncOwnedUserSkills also cleans marked retired split skills in plugin-managed Claude without installing /pdd!
  writeMarkedSkill(claudeSkills, 'pdd-prompting', '0.1.42');
  const synced = syncOwnedUserSkills({ packageRoot: ROOT, home, stateRoot: stateDir, force: true });
  assert.ok(synced.updated.includes(claudeSkills));
  assert.equal(existsSync(join(claudeSkills, 'pdd-prompting')), false);
  assert.equal(existsSync(join(claudeSkills, 'pdd')), false, 'sync must not copy /pdd into plugin-managed Claude');
  assert.equal(existsSync(join(claudeSkills, 'pdd-bug', 'SKILL.md')), true);
  assert.equal(lstatSync(join(claudeSkills, 'pdd-graph')).isSymbolicLink(), true);
});

test('spawned bin/pdd.mjs workflow status prints actionable migration pointer to /pdd, pdd prove, and pdd autopilot', t => {
  const home = tempDir(t, 'pdd-mig-wf-home-');
  const res = spawnSync(process.execPath, [BIN, 'workflow', 'status'], {
    cwd: home,
    env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: home, PDD_STATE_DIR: join(home, 'state'), PATH: process.env.PATH },
    encoding: 'utf8',
    timeout: 15000,
  });
  assert.equal(res.status, 2);
  assert.equal(res.stdout, '');
  assert.match(res.stderr, /pdd workflow was removed/);
  assert.match(res.stderr, /\/pdd/);
  assert.match(res.stderr, /pdd prove/);
  assert.match(res.stderr, /pdd autopilot/);
  assert.doesNotMatch(res.stderr, /Unknown command "workflow"/);
});

test('spawned bin/pdd.mjs lint, lint --diff, native Story lint STORY, and prove --base --test --expect run end-to-end offline', t => {
  const repo = tempDir(t, 'pdd-mig-e2e-repo-');
  const home = tempDir(t, 'pdd-mig-e2e-home-');
  const env = { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: home, PDD_STATE_DIR: join(home, 'state'), PATH: process.env.PATH, PDD_RUNTIME_URL: 'http://127.0.0.1:9' };

  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'src'), { recursive: true });
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'test'), { recursive: true });

  writeFileSync(join(repo, 'package.json'), JSON.stringify({ name: 'demo', type: 'module', scripts: { test: 'node --test test/math.test.mjs' } }, null, 2) + '\n');
  writeFileSync(join(repo, 'prompts', 'math.prompt.md'), '# Math\n\nOwn `src/math.mjs`. Export `add(a, b)` returning `a + b`.\n\n## Dependencies\n\nNone.\n');
  writeFileSync(join(repo, 'src', 'math.mjs'), '// Prompt: prompts/math.prompt.md\nexport function add(a, b) { return a - b; }\n');
  writeFileSync(
    join(repo, 'user_stories', 'add-numbers.md'),
    '# Add numbers\n\nAs a developer, I want `add(2, 3)` to return `5`.\n\n## Acceptance criteria\n\n1. `add(2, 3)` returns `5`.\n',
  );
  writeFileSync(
    join(repo, 'test', 'math.test.mjs'),
    `import test from 'node:test';\nimport assert from 'node:assert/strict';\nimport { add } from '../src/math.mjs';\ntest('add sums integers', () => { assert.equal(add(2, 3), 5, 'BUG_WRONG_SUM'); });\n`,
  );

  git(repo, ['init', '-q', '-b', 'main']);
  git(repo, ['add', '.']);
  git(repo, ['commit', '-q', '-m', 'base with bug']);
  const baseSha = git(repo, ['rev-parse', 'HEAD']).trim();

  // Fix the bug on HEAD so prove --base --test --expect contrasts failing base vs passing head.
  writeFileSync(join(repo, 'src', 'math.mjs'), '// Prompt: prompts/math.prompt.md\nexport function add(a, b) { return a + b; }\n');
  git(repo, ['add', 'src/math.mjs']);
  git(repo, ['commit', '-q', '-m', 'fix add']);

  // 1. Spawned `bin/pdd.mjs lint` (offline, 0 AI/network)
  const lintAll = spawnSync(process.execPath, [BIN, 'lint'], { cwd: repo, env, encoding: 'utf8', timeout: 15000 });
  assert.equal(lintAll.status, 0, lintAll.stderr);
  assert.match(lintAll.stdout, /Lint OK: .*\(0 errors,/);

  // 2. Spawned `bin/pdd.mjs lint --diff <baseSha>`
  const lintDiff = spawnSync(process.execPath, [BIN, 'lint', '--diff', baseSha], { cwd: repo, env, encoding: 'utf8', timeout: 15000 });
  assert.equal(lintDiff.status, 0, lintDiff.stderr);

  // 3. Spawned native Story `bin/pdd.mjs lint user_stories/add-numbers.md`
  const lintStory = spawnSync(process.execPath, [BIN, 'lint', 'user_stories/add-numbers.md'], { cwd: repo, env, encoding: 'utf8', timeout: 15000 });
  assert.equal(lintStory.status, 0, lintStory.stderr);
  assert.match(lintStory.stdout, /Lint OK: .*\(0 errors,/);

  // 4. Spawned `bin/pdd.mjs prove --base <baseSha> --test "node --test test/math.test.mjs" --expect "BUG_WRONG_SUM"`
  const proveRes = spawnSync(
    process.execPath,
    [BIN, 'prove', '--base', baseSha, '--test', 'node --test test/math.test.mjs', '--expect', 'BUG_WRONG_SUM'],
    { cwd: repo, env, encoding: 'utf8', timeout: 30000 },
  );
  assert.equal(proveRes.status, 0, `stdout:\n${proveRes.stdout}\nstderr:\n${proveRes.stderr}`);
  assert.match(proveRes.stdout, /Proved/);
});
