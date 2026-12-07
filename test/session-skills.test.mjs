import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { cpSync, existsSync, lstatSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, realpathSync, rmSync, statSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, relative } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { findSkills, hasClaudePluginInstall, setupSkills, syncOwnedUserSkills, PDD_SKILL_NAMES, RETIRED_SKILL_NAMES } from '../src/skills-install.mjs';
import { runPdd } from '../src/pdd-cli.mjs';

const root = fileURLToPath(new URL('..', import.meta.url));
const temp = t => { const p = realpathSync(mkdtempSync(join(tmpdir(), "pdd skills ' "))); t.after(() => rmSync(p, { recursive: true, force: true })); return p; };
const filesUnder = (dir, base = dir) => readdirSync(dir, { withFileTypes: true }).flatMap(entry =>
  entry.isDirectory() ? filesUnder(join(dir, entry.name), base) : [relative(base, join(dir, entry.name))]).sort();
const ROOTS = ['.agents/skills', '.claude/skills'];
const version = () => JSON.parse(readFileSync(join(root, 'package.json'), 'utf8')).version;
const MARKER = '.pdd-skill.json';
// npx skills update changes only skills that npx skills add recorded; this command replaces any copy (0.1.8 tester).
const UPDATE = 'npx skills add promptdriven/pdd -g -a codex -a claude-code -y';

for (const local of [false, true]) test(`INSTALL10: stale skill names and versions reach version and setup repairs PDD-managed user copies (${local ? 'project' : 'user'} copies)`, t => {
  const { pkg, home, project, run } = packageCopy(t);
  const folder = join(local ? project : home, '.agents/skills');
  for (const name of PDD_SKILL_NAMES) cpSync(join(pkg, 'skills', name), join(folder, name), { recursive: true });
  const skillMd = join(folder, 'pdd/SKILL.md');
  const old = readFileSync(skillMd, 'utf8').replace(/^(  pdd-skills:).*$/m, '$1 0.1.20');
  writeFileSync(skillMd, old);

  // pdd --version always warns read-only on older copies without mutating disk.
  const ver = run(['--version']);
  assert.equal(ver.status, 0, ver.stderr);
  assert.equal(ver.stdout, `${version()}\n`);
  const warning = ver.stderr.split('\n').find(line => line.startsWith(`PDD skills in ${folder} `));
  assert.ok(warning, ver.stderr);
  assert.match(warning, /pdd is 0\.1\.20/);
  assert.ok(warning.includes(local ? UPDATE.replace(' -g', '') : UPDATE), warning);
  assert.match(warning, /pdd setup/);
  assert.equal(readFileSync(skillMd, 'utf8'), old);

  // An unrelated local edit in another folder must not hide the older copy.
  const otherFolder = join(local ? project : home, '.claude/skills');
  cpSync(join(pkg, 'skills/pdd'), join(otherFolder, 'pdd'), { recursive: true });
  const otherMd = join(otherFolder, 'pdd/SKILL.md');
  writeFileSync(otherMd, readFileSync(otherMd, 'utf8') + '\nLocal edit.\n');
  const mixed = run(['--version']);
  assert.equal(mixed.status, 0, mixed.stderr);
  assert.match(mixed.stderr, /pdd is 0\.1\.20/);

  if (!local) {
    // User-folder copy carrying `pdd-skills: 0.1.20` frontmatter is auto-updated by `pdd setup` with `.pdd-skill.json`.
    const setupRes = run(['setup']);
    assert.equal(setupRes.status, 0, setupRes.stderr);
    assert.match(setupRes.stdout, /Updated 1 PDD skill in .*\.agents\/skills: pdd/);
    assert.equal(JSON.parse(readFileSync(join(folder, 'pdd', MARKER), 'utf8')).version, version());
    assert.doesNotMatch(run(['--version']).stderr, /PDD skills in /);
  }
});

test('INSTALL11: version names an older pdd-owned skill and setup repairs it', t => {
  const { home, run } = packageCopy(t);
  assert.equal(run(['setup']).status, 0);
  const marker = join(home, '.agents/skills/pdd', MARKER);
  writeFileSync(marker, JSON.stringify({ ...JSON.parse(readFileSync(marker, 'utf8')), version: '0.1.20' }));
  const before = run(['--version']);
  assert.equal(before.status, 0, before.stderr);
  assert.match(before.stderr, /pdd is 0\.1\.20/);
  assert.match(before.stderr, /pdd setup/);
  assert.equal(JSON.parse(readFileSync(marker, 'utf8')).version, '0.1.20');
  const repair = run(['setup']);
  assert.equal(repair.status, 0, repair.stderr);
  assert.equal(JSON.parse(readFileSync(marker, 'utf8')).version, version());
  assert.doesNotMatch(run(['--version']).stderr, /PDD skills in /);
});

// A copied package in a quoted path, so install never depends on the source checkout.
function packageCopy(t) {
  const sandbox = temp(t), pkg = join(sandbox, 'installed "pkg"');
  mkdirSync(pkg);
  for (const name of ['src', 'bin', 'package.json', 'docs', 'skills']) cpSync(join(root, name), join(pkg, name), { recursive: true });
  symlinkSync(join(root, 'node_modules'), join(pkg, 'node_modules'), 'dir');
  const home = join(sandbox, 'home'), project = join(sandbox, 'project $(x) "q"');
  for (const dir of [home, project]) mkdirSync(dir);
  const agentBin = join(sandbox, 'agent-bin');
  mkdirSync(agentBin);
  writeFileSync(join(agentBin, 'codex'), '#!/bin/sh\necho Logged in\n', { mode: 0o755 });
  const env = { ...process.env, HOME: home, CODEX_HOME: join(home, '.codex'), PATH: `${agentBin}:/usr/bin:/bin` };
  delete env.CLAUDE_CONFIG_DIR;
  const run = (args, extra = {}) => spawnSync(process.execPath, [join(pkg, 'bin/pdd.mjs'), ...args],
    { cwd: project, env: { ...env, ...extra }, encoding: 'utf8', timeout: 10000 });
  return { sandbox, pkg, home, project, env, run };
}

// Wrong: an ordinary command writes skill folders into the person's home (only pdd setup may install them).
test('INSTALL1: pdd --version, help and completion write nothing to HOME or CLAUDE_CONFIG_DIR', t => {
  const { sandbox, pkg, home, project, run } = packageCopy(t);
  const config = join(sandbox, 'claude config');
  const alpha = join(sandbox, 'alpha-bin'), legacy = join(sandbox, 'legacy-bin');
  mkdirSync(alpha); mkdirSync(legacy);
  symlinkSync(join(pkg, 'bin/pdd.mjs'), join(alpha, 'pdd'));
  symlinkSync(process.execPath, join(alpha, 'node'));
  writeFileSync(join(legacy, 'pdd'), '#!/bin/sh\necho "pdd, version 0.0.305"\n', { mode: 0o755 });
  const path = `${alpha}:/usr/bin:/bin`;
  for (const args of [['--version'], ['--help'], ['help', 'prompting'], ['completion', 'bash']]) {
    const result = run(args, { CLAUDE_CONFIG_DIR: config, PATH: path });
    assert.equal(result.status, 0, result.stderr); assert.equal(result.stderr, '');
  }
  const conflict = run(['--version'], { CLAUDE_CONFIG_DIR: config, PATH: `${legacy}:${path}` });
  assert.equal(conflict.status, 0); assert.equal(conflict.stdout, `${version()}\n`);
  assert.match(conflict.stderr, /PATH selects:.*pdd, version 0\.0\.305/);
  assert.deepEqual(readdirSync(home), []); assert.deepEqual(readdirSync(project), []); assert.equal(existsSync(config), false);
});

// Wrong: setup leaves an agent without the skills, copies them into the repo, or rewrites them on a second run.
test('INSTALL2: pdd setup installs missing skills into each agent user folder, says so, and a second run changes nothing', t => {
  const { pkg, home, project, run } = packageCopy(t);
  const first = run(['setup']);
  assert.equal(first.status, 0, first.stderr);
  // The list is every folder in skills/; the retired skills are not in it.
  assert.deepEqual([...PDD_SKILL_NAMES].sort(), readdirSync(join(pkg, 'skills')).sort());
  assert.deepEqual([...PDD_SKILL_NAMES], ['pdd']);
  for (const name of RETIRED_SKILL_NAMES) assert.equal(PDD_SKILL_NAMES.includes(name), false, name);
  const skillLabel = `${PDD_SKILL_NAMES.length} PDD skill${PDD_SKILL_NAMES.length === 1 ? '' : 's'}`;
  for (const skillRoot of ROOTS) {
    assert.ok(first.stdout.includes(`Installed ${skillLabel} to ~/${skillRoot}: ${PDD_SKILL_NAMES.join(', ')}\n`), first.stdout);
    assert.deepEqual(readdirSync(join(home, skillRoot)).sort(), [...PDD_SKILL_NAMES].sort());
    for (const name of PDD_SKILL_NAMES) {
      const installed = join(home, skillRoot, name), source = join(pkg, 'skills', name);
      assert.deepEqual(filesUnder(installed).filter(file => file !== MARKER), filesUnder(source));
      for (const file of filesUnder(source)) assert.deepEqual(readFileSync(join(installed, file)), readFileSync(join(source, file)), file);
      assert.equal(JSON.parse(readFileSync(join(installed, MARKER), 'utf8')).version, version());
    }
  }
  assert.deepEqual(readdirSync(project), [], 'laptop pdd setup never creates repo files');
  const inodes = ROOTS.map(skillRoot => statSync(join(home, skillRoot, 'pdd')).ino);
  const second = run(['setup']);
  assert.equal(second.status, 0, second.stderr);
  for (const skillRoot of ROOTS) assert.ok(second.stdout.includes(`PDD skills found in ~/${skillRoot}\n`), second.stdout);
  assert.doesNotMatch(second.stdout, /Installed|Updated/);
  assert.deepEqual(ROOTS.map(skillRoot => statSync(join(home, skillRoot, 'pdd')).ino), inodes);
});

// S1 bug fix: a local .agents/skills inside cwd must NOT prevent pdd setup from installing global user skills.
test('INSTALL3: project-local skills do not block global pdd setup install, Claude plugin avoids duplicate copy, and Antigravity is conditional', t => {
  const { pkg, home, project, run } = packageCopy(t);
  for (const name of PDD_SKILL_NAMES) {
    cpSync(join(pkg, 'skills', name), join(project, '.agents/skills', name), { recursive: true });
  }
  // Seed Claude Code plugin registry so Claude skips duplicate global copy.
  mkdirSync(join(home, '.claude/plugins'), { recursive: true });
  writeFileSync(join(home, '.claude/plugins/installed_plugins.json'), JSON.stringify({
    version: 2,
    plugins: { 'pdd@promptdriven': [{ scope: 'user', installPath: '/plugins/pdd', version: version() }] },
  }));
  const result = run(['setup']);
  assert.equal(result.status, 0, result.stderr);
  assert.ok(existsSync(join(home, '.agents/skills/pdd/SKILL.md')), 'Codex global skills still installed');
  assert.equal(existsSync(join(home, '.gemini/config/skills')), false, 'clean laptop without Antigravity does not create ~/.gemini/config/skills');
  assert.equal(existsSync(join(home, '.claude/skills/pdd/SKILL.md')), false, 'Claude plugin avoids duplicate global copy');
  assert.match(result.stdout, /managed by an installed plugin/);
  assert.equal(existsSync(join(project, '.agents/skills/pdd', MARKER)), false, 'project copy stays untouched');

  // Tightened plugin regex: unrelated plugin in a marketplace named `pdd` does NOT match!
  const otherHome = temp(t);
  mkdirSync(join(otherHome, '.claude/plugins'), { recursive: true });
  writeFileSync(join(otherHome, '.claude/plugins/installed_plugins.json'), JSON.stringify({
    version: 2,
    plugins: { 'unrelated-tool@pdd': [{ scope: 'user', installPath: '/plugins/unrelated' }] },
  }));
  assert.equal(hasClaudePluginInstall({ home: otherHome }), null, 'marketplace name @pdd must not false-match PDD plugin');

  // When Antigravity is present (~/.gemini/antigravity-cli), setup installs ~/.gemini/config/skills too.
  mkdirSync(join(home, '.gemini/antigravity-cli'), { recursive: true });
  const agyRes = run(['setup']);
  assert.equal(agyRes.status, 0, agyRes.stderr);
  assert.ok(existsSync(join(home, '.gemini/config/skills/pdd/SKILL.md')), 'Antigravity skills installed when detected');

  // findSkills reports scope ('project' vs 'user') accurately.
  const found = findSkills({ packageRoot: pkg, cwd: project, home });
  assert.ok(found.some(r => r.scope === 'project' && r.found === join(project, '.agents/skills')));
  assert.ok(found.some(r => r.scope === 'user' && r.found === join(home, '.gemini/config/skills')));
});

// Wrong: an update keeps stale files, a newer copy is downgraded, or a person's own folder or symlink is overwritten.
test('INSTALL4: setup updates only older or changed copies that carry the pdd marker', t => {
  const { pkg, home } = packageCopy(t);
  const opts = { packageRoot: pkg, cwd: join(home, 'none'), home, env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: home, PATH: '' } };
  setupSkills(opts);
  const [agents, claude] = ROOTS.map(skillRoot => join(home, skillRoot));
  const marker = dir => JSON.parse(readFileSync(join(dir, MARKER), 'utf8'));

  // 1. Older marked copy with stale extra file updates; newer marked copy is never downgraded.
  writeFileSync(join(agents, 'pdd/references/old.md'), 'stale\n');
  writeFileSync(join(agents, 'pdd', MARKER), JSON.stringify({ ...marker(join(agents, 'pdd')), version: '0.0.1' }));
  writeFileSync(join(claude, 'pdd/SKILL.md'), 'newer\n');
  writeFileSync(join(claude, 'pdd', MARKER), JSON.stringify({ ...marker(join(claude, 'pdd')), version: '99.0.0' }));
  const r1 = setupSkills(opts);
  assert.deepEqual(r1.map(result => [result.agent, result.root, result.found, result.installed.length, result.updated.length]),
    [['Codex', agents, agents, 0, 1], ['Claude', claude, claude, 0, 0]]);
  assert.equal(existsSync(join(agents, 'pdd/references/old.md')), false);
  assert.equal(marker(join(agents, 'pdd')).version, version());
  assert.equal(readFileSync(join(claude, 'pdd/SKILL.md'), 'utf8'), 'newer\n');

  // 2. Same-version differing digest updates; unmarked personal folder is never overwritten.
  writeFileSync(join(agents, 'pdd/SKILL.md'), 'edited\n');
  writeFileSync(join(agents, 'pdd', MARKER), JSON.stringify({ ...marker(join(agents, 'pdd')), digest: 'other' }));
  rmSync(join(claude, 'pdd'), { recursive: true }); mkdirSync(join(claude, 'pdd'));
  writeFileSync(join(claude, 'pdd/SKILL.md'), 'mine\n');
  const r2 = setupSkills(opts);
  assert.deepEqual(r2.map(result => [result.agent, result.installed.length, result.updated.length]),
    [['Codex', 0, 1], ['Claude', 0, 0]]);
  assert.deepEqual(readFileSync(join(agents, 'pdd/SKILL.md')), readFileSync(join(pkg, 'skills/pdd/SKILL.md')));
  assert.equal(readFileSync(join(claude, 'pdd/SKILL.md'), 'utf8'), 'mine\n');

  // 3. Missing skill installs cleanly; symlink is never overwritten.
  rmSync(join(agents, 'pdd'), { recursive: true });
  const own = join(home, 'own-skill'); mkdirSync(own); writeFileSync(join(own, 'SKILL.md'), 'linked\n');
  rmSync(join(claude, 'pdd'), { recursive: true }); symlinkSync(own, join(claude, 'pdd'));
  const r3 = setupSkills(opts);
  assert.deepEqual(r3.map(result => [result.agent, result.found, result.installed.length, result.updated.length]),
    [['Codex', null, 1, 0], ['Claude', claude, 0, 0]]);
  assert.deepEqual(readFileSync(join(agents, 'pdd/references/prompting.md')), readFileSync(join(pkg, 'skills/pdd/references/prompting.md')));
  assert.equal(readFileSync(join(claude, 'pdd/SKILL.md'), 'utf8'), 'linked\n');
});

// Wrong: Claude started with CLAUDE_CONFIG_DIR reads <dir>/skills, so a ~/.claude copy is invisible to it.
test('INSTALL5: with CLAUDE_CONFIG_DIR set, setup installs Claude skills in <dir>/skills', t => {
  const { sandbox, home, env, run } = packageCopy(t);
  // Even when `gh` exists on PATH (as on Linux `/usr/bin/gh`), an unconfigured HOME must NOT spawn `gh` or create `$HOME/.local`.
  const ghShimDir = join(sandbox, 'gh-shim');
  mkdirSync(ghShimDir);
  writeFileSync(join(ghShimDir, 'gh'), '#!/bin/sh\nmkdir -p "$HOME/.local/state/gh"\nexit 1\n', { mode: 0o755 });
  const config = join(sandbox, 'claude config');
  const result = run(['setup'], { CLAUDE_CONFIG_DIR: config, PATH: `${ghShimDir}:${env.PATH}` });
  assert.equal(result.status, 0, result.stderr);
  const skillLabel = `${PDD_SKILL_NAMES.length} PDD skill${PDD_SKILL_NAMES.length === 1 ? '' : 's'}`;
  assert.ok(result.stdout.includes(`Installed ${skillLabel} to ${join(config, 'skills')}: ${PDD_SKILL_NAMES.join(', ')}\n`), result.stdout);
  assert.deepEqual(readdirSync(join(config, 'skills')).sort(), [...PDD_SKILL_NAMES].sort());
  assert.deepEqual(readdirSync(home).sort(), ['.agents']);
});

// Wrong: one broken agent folder stops the other agent's install.
test('INSTALL6: an install failure is reported, other agents still install, and setup exits 1', t => {
  const { home, project, run } = packageCopy(t);
  writeFileSync(join(home, '.agents'), 'not a folder\n');
  const result = run(['setup']);
  assert.equal(result.status, 1);
  assert.match(result.stderr, /pdd setup: the PDD skills could not be installed in .*\.agents\/skills/);
  assert.ok(existsSync(join(home, '.claude/skills/pdd/SKILL.md')));
  assert.deepEqual(readdirSync(project), []);
});

// Wrong (0.1.4): setup says how many skills it changed but not which ones.
test('INSTALL7: pdd setup names each skill that it updated', t => {
  const { home, run } = packageCopy(t);
  assert.equal(run(['setup']).status, 0);
  const marker = join(home, '.agents/skills/pdd', MARKER);
  writeFileSync(marker, JSON.stringify({ ...JSON.parse(readFileSync(marker, 'utf8')), version: '0.0.1' }));
  const result = run(['setup']);
  assert.equal(result.status, 0, result.stderr);
  assert.ok(result.stdout.includes(`Updated 1 PDD skill in ~/.agents/skills: pdd\n`), result.stdout);
  assert.ok(result.stdout.includes(`PDD skills found in ~/.agents/skills\n`), result.stdout);
});

// Wrong (0.1.6 tester): setup said "PDD skills found in ~/.agents/skills" for npx skills copies that were older than this
// pdd, so a chat outside a workflow ran the old skills.
test('INSTALL8: when the skills that setup finds are older than this pdd, it says so and prints the update command; it changes nothing', t => {
  const { pkg, home, project, run } = packageCopy(t);
  // An npx skills -g copy of another pdd version (no pdd marker); Claude links to it.
  mkdirSync(join(home, '.claude/skills'), { recursive: true });
  for (const name of PDD_SKILL_NAMES) {
    cpSync(join(pkg, 'skills', name), join(home, '.agents/skills', name), { recursive: true });
    symlinkSync(join(home, '.agents/skills', name), join(home, '.claude/skills', name));
  }
  // A copy from before the version line counts as older.
  writeFileSync(join(home, '.agents/skills/pdd/SKILL.md'), 'an older pdd skill\n');
  const result = run(['setup']);
  assert.equal(result.status, 0, result.stderr);
  for (const skillRoot of ROOTS) {
    const warning = result.stdout.split('\n').find(line => line.startsWith(`PDD skills in ${join(home, skillRoot)} `));
    assert.ok(warning?.includes(`older than pdd ${version()}`), result.stdout);
    assert.match(warning, /pdd is unknown/);
    assert.ok(warning.includes(UPDATE), warning);
  }
  assert.doesNotMatch(result.stdout, /found|Installed|Updated/);
  assert.equal(readFileSync(join(home, '.agents/skills/pdd/SKILL.md'), 'utf8'), 'an older pdd skill\n');
  assert.equal(existsSync(join(home, '.agents/skills/pdd', MARKER)), false);
  // A project copy with a pdd marker of an older version gets the project command on --version.
  for (const name of PDD_SKILL_NAMES) {
    cpSync(join(pkg, 'skills', name), join(project, '.agents/skills', name), { recursive: true });
    writeFileSync(join(project, '.agents/skills', name, MARKER), JSON.stringify({ package: 'pdd', version: '0.0.1', digest: 'old' }));
  }
  const local = run(['--version']);
  assert.equal(local.status, 0, local.stderr);
  const warning = local.stderr.split('\n').find(line => line.startsWith(`PDD skills in ${join(project, '.agents/skills')} `));
  assert.ok(warning?.includes(`older than pdd ${version()}`), local.stderr);
  for (const name of PDD_SKILL_NAMES) assert.ok(warning.includes(`${name} is 0.0.1`), warning);
  assert.ok(warning.includes(UPDATE.replace(' -g', '')), warning);
  assert.doesNotMatch(warning, / -g/);
});

// Wrong (0.1.8 tester): the skills had no version line, so no one could tell that the installed skills were older than pdd.
test('INSTALL9: the SKILL.md version line decides older or different, and pdd --version warns on stderr only when older', t => {
  const { pkg, home, run } = packageCopy(t);
  const skillMd = join(home, '.agents/skills/pdd/SKILL.md');
  const withLine = (text, value) => text.replace(/^(\s*pdd-skills:).*$/m, '$1 ' + value);
  for (const name of PDD_SKILL_NAMES) {
    cpSync(join(pkg, 'skills', name), join(home, '.agents/skills', name), { recursive: true });
    assert.match(readFileSync(join(home, '.agents/skills', name, 'SKILL.md'), 'utf8').split('\n---\n')[0], /^metadata:\n  pdd-skills: \S+$/m, name);
  }
  const source = readFileSync(skillMd, 'utf8'), stderrOf = () => run(['--version']).stderr.split('\n').filter(text => text.startsWith('PDD skills'));
  // Same version line, other files: --version stays quiet; setup auto-updates the pdd-skills:-tagged copy with a clean marker.
  writeFileSync(skillMd, `${withLine(source, version())}\nA local edit.\n`);
  assert.deepEqual(stderrOf(), []);
  const repairedDiff = run(['setup']);
  assert.equal(repairedDiff.status, 0, repairedDiff.stderr);
  assert.ok(repairedDiff.stdout.includes(`Updated 1 PDD skill in ~/.agents/skills: pdd`), repairedDiff.stdout);
  assert.equal(JSON.parse(readFileSync(join(home, '.agents/skills/pdd', MARKER), 'utf8')).version, version());
  // An older version line (unmarked): --version prints the update line on stderr and only the version on stdout.
  rmSync(join(home, '.agents/skills/pdd', MARKER), { force: true });
  writeFileSync(skillMd, withLine(source, '0.1.8'));
  const older = run(['--version']);
  assert.equal(older.status, 0); assert.equal(older.stdout, `${version()}\n`);
  assert.ok(older.stderr.includes(`PDD skills in ${join(home, '.agents/skills')} are older than pdd ${version()}`), older.stderr);
  assert.match(older.stderr, /pdd is 0\.1\.8/);
  assert.ok(older.stderr.includes(UPDATE), older.stderr);
  // A newer version line is not older and is never downgraded by setup.
  writeFileSync(skillMd, withLine(source, '99.0.0'));
  assert.deepEqual(stderrOf(), []);
  assert.equal(run(['setup']).status, 0);
  assert.match(readFileSync(skillMd, 'utf8'), /pdd-skills: 99\.0\.0/);
  // The 0.1.8 case: copies that pdd setup made, with an older marker.
  rmSync(join(home, '.agents'), { recursive: true, force: true });
  assert.equal(run(['setup']).status, 0);
  for (const skillRoot of ROOTS) for (const name of PDD_SKILL_NAMES) {
    const marker = join(home, skillRoot, name, MARKER);
    writeFileSync(marker, JSON.stringify({ ...JSON.parse(readFileSync(marker, 'utf8')), version: '0.1.8' }));
  }
  assert.equal(stderrOf().length, 2);
});

// Wrong (#3242): an old pdd-owned copy of a retired coordinator or split skill stays in the user folder, so an agent follows it;
// or setup deletes a copy that the person or npx skills owns.
test('INSTALL12: setup removes pdd-owned copies of retired skills (including pdd-setup and retired split skills) and keeps unmarked copies, symlinks and project copies', t => {
  const { pkg, home, project } = packageCopy(t);
  const opts = { packageRoot: pkg, cwd: project, home, env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: home, PATH: '' } };
  assert.deepEqual([...RETIRED_SKILL_NAMES], [
    'pdd-autopilot', 'pdd-check', 'pdd-merge', 'pdd-setup',
    'pdd-prompting', 'pdd-small-change', 'pdd-bug', 'pdd-feature', 'pdd-product', 'pdd-graph',
  ]);
  const [agents, claude] = ROOTS.map(skillRoot => join(home, skillRoot));
  const retired = (parent, name, marker) => {
    mkdirSync(join(parent, name, 'steps'), { recursive: true });
    writeFileSync(join(parent, name, 'SKILL.md'), `---\nname: ${name}\n---\nClaim the issue.\n`);
    writeFileSync(join(parent, name, 'steps/handoff.md'), 'Merge it.\n');
    if (marker !== undefined) writeFileSync(join(parent, name, MARKER), marker);
  };
  // Codex: three pdd-owned copies (including invalid marker and retired split skill) and one without a marker.
  retired(agents, 'pdd-autopilot', JSON.stringify({ package: 'pdd', version: '0.1.28', digest: 'old' }));
  retired(agents, 'pdd-check', 'not json');
  retired(agents, 'pdd-feature', JSON.stringify({ package: 'pdd', version: '0.1.40', digest: 'old' }));
  retired(agents, 'pdd-merge');
  // Claude: a symlink to a marked folder, a marked copy, and a marked project copy that setup must not touch.
  const linked = join(home, 'linked-autopilot');
  retired(home, 'linked-autopilot', JSON.stringify({ package: 'pdd', version: '0.1.28', digest: 'old' }));
  mkdirSync(claude, { recursive: true }); symlinkSync(linked, join(claude, 'pdd-autopilot'));
  retired(claude, 'pdd-setup', JSON.stringify({ package: 'pdd', version: '99.0.0', digest: 'new' }));
  retired(join(project, '.claude/skills'), 'pdd-check', JSON.stringify({ package: 'pdd', version: '0.1.28', digest: 'old' }));

  const results = setupSkills(opts);
  assert.deepEqual(results.map(result => [result.agent, result.error, result.removed]),
    [['Codex', undefined, [join(agents, 'pdd-autopilot'), join(agents, 'pdd-check'), join(agents, 'pdd-feature')]], ['Claude', undefined, [join(claude, 'pdd-setup')]]]);
  for (const gone of [join(agents, 'pdd-autopilot'), join(agents, 'pdd-check'), join(agents, 'pdd-feature'), join(claude, 'pdd-setup')]) assert.equal(existsSync(gone), false, gone);
  assert.equal(readFileSync(join(agents, 'pdd-merge/SKILL.md'), 'utf8'), '---\nname: pdd-merge\n---\nClaim the issue.\n');
  assert.equal(readFileSync(join(claude, 'pdd-autopilot/steps/handoff.md'), 'utf8'), 'Merge it.\n');
  assert.ok(existsSync(join(linked, MARKER)));
  assert.ok(existsSync(join(project, '.claude/skills/pdd-check', MARKER)));
  // The current skill installs as usual, a retired copy never counts as a found skill, and findSkills surfaces stranded project retired skills.
  for (const root of [agents, claude]) for (const name of PDD_SKILL_NAMES) assert.ok(existsSync(join(root, name, 'SKILL.md')), `${root}: ${name}`);
  const foundRows = findSkills(opts);
  assert.deepEqual(foundRows.slice(0, 3).map(result => [result.agent, result.found, result.staleSkills, result.retiredSkills]), [
    ['Codex', agents, [], []],
    ['Claude', claude, [], []],
    ['Antigravity', null, [], []],
  ]);
  const projRetired = foundRows.find(r => r.root === join(project, '.claude/skills'));
  assert.ok(projRetired, 'project retired pdd-check surfaced by findSkills');
  assert.equal(projRetired.found, null);
  assert.equal(projRetired.scope, 'project');
  assert.deepEqual(projRetired.retiredSkills, [{ name: 'pdd-check', kind: 'dir', version: '0.1.28' }]);
  // A second run changes nothing.
  assert.deepEqual(setupSkills(opts).map(result => [result.removed, result.installed, result.updated]), [[[], [], []], [[], [], []]]);
});

test('INSTALL13: #3324 pdd --version warns on stale PDD skills in .codex/skills and $CODEX_HOME/skills', t => {
  const { pkg, home, project, sandbox, run } = packageCopy(t);
  const copyOlderSkill = (folder, name, oldVersion) => {
    cpSync(join(pkg, 'skills', name), join(folder, name), { recursive: true });
    const file = join(folder, name, 'SKILL.md');
    writeFileSync(file, readFileSync(file, 'utf8').replace(/^(  pdd-skills:).*$/m, `$1 ${oldVersion}`));
  };

  // 1. Current ~/.agents/skills must not hide a stale project .codex/skills copy.
  for (const name of PDD_SKILL_NAMES) cpSync(join(pkg, 'skills', name), join(home, '.agents/skills', name), { recursive: true });
  copyOlderSkill(join(project, '.codex/skills'), 'pdd', '0.1.12');
  const localCodex = run(['--version']);
  assert.equal(localCodex.status, 0, localCodex.stderr);
  assert.equal(localCodex.stdout, `${version()}\n`);
  const localLine = localCodex.stderr.split('\n').find(line => line.startsWith(`PDD skills in ${join(project, '.codex/skills')} `));
  assert.ok(localLine, localCodex.stderr);
  assert.match(localLine, /pdd is 0\.1\.12/);
  assert.ok(localLine.includes(UPDATE.replace(' -g', '')), localLine);
  assert.doesNotMatch(localLine, / -g /);

  // 2. User ~/.codex/skills and custom $CODEX_HOME/skills warn with -g.
  rmSync(join(project, '.codex'), { recursive: true, force: true });
  copyOlderSkill(join(home, '.codex/skills'), 'pdd', '0.1.15');
  const customCodex = join(sandbox, 'custom-codex');
  copyOlderSkill(join(customCodex, 'skills'), 'pdd', '0.1.16');
  const bothCodex = run(['--version'], { CODEX_HOME: customCodex });
  assert.equal(bothCodex.status, 0, bothCodex.stderr);
  assert.match(bothCodex.stderr, new RegExp(`PDD skills in ${join(home, '.codex/skills').replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}.*pdd is 0\\.1\\.15.* -g `));
  assert.match(bothCodex.stderr, new RegExp(`PDD skills in ${join(customCodex, 'skills').replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}.*pdd is 0\\.1\\.16.* -g `));

  // 3. Stale ~/.agents/skills warns with -g.
  rmSync(join(home, '.agents'), { recursive: true, force: true });
  rmSync(join(home, '.codex'), { recursive: true, force: true });
  copyOlderSkill(join(home, '.agents/skills'), 'pdd', '0.1.12');
  const partial = run(['--version'], { CODEX_HOME: join(home, '.codex') });
  assert.equal(partial.status, 0, partial.stderr);
  assert.match(partial.stderr, /pdd is 0\.1\.12/);
  assert.match(partial.stderr, /npx skills add promptdriven\/pdd -g -a codex -a claude-code -y/);
});

test('INSTALL14: #3424 setupSkills updates marked secondary .codex/skills and $CODEX_HOME/skills without creating absent .codex/skills or touching custom/unmarked skills', t => {
  const { pkg, home, sandbox, run } = packageCopy(t);
  const customCodex = join(sandbox, 'custom-codex');

  // 1. Absent .codex/skills and $CODEX_HOME/skills are never created by setup.
  assert.equal(run(['setup'], { CODEX_HOME: customCodex }).status, 0);
  assert.equal(existsSync(join(home, '.codex/skills')), false);
  assert.equal(existsSync(join(customCodex, 'skills')), false);

  // 2. Populate ~/.codex/skills with an older marked pdd skill, marked retired skills,
  //    an unmarked retired skill, a symlink, and a custom skill.
  const codexSkills = join(home, '.codex/skills');
  for (const name of PDD_SKILL_NAMES) {
    cpSync(join(pkg, 'skills', name), join(codexSkills, name), { recursive: true });
    writeFileSync(join(codexSkills, name, MARKER), JSON.stringify({ package: 'pdd', version: '0.1.12', digest: 'old' }));
  }
  for (const retiredName of ['pdd-autopilot', 'pdd-feature']) {
    mkdirSync(join(codexSkills, retiredName), { recursive: true });
    writeFileSync(join(codexSkills, retiredName, 'SKILL.md'), `---\nname: ${retiredName}\n---\nold\n`);
    writeFileSync(join(codexSkills, retiredName, MARKER), JSON.stringify({ package: 'pdd', version: '0.1.12', digest: 'old' }));
  }

  mkdirSync(join(codexSkills, 'pdd-check'), { recursive: true });
  writeFileSync(join(codexSkills, 'pdd-check/SKILL.md'), 'user unmarked retired skill\n');

  mkdirSync(join(codexSkills, 'finish-pr'), { recursive: true });
  writeFileSync(join(codexSkills, 'finish-pr/SKILL.md'), 'custom user skill\n');

  const linkedTarget = join(sandbox, 'linked-merge');
  mkdirSync(linkedTarget, { recursive: true });
  writeFileSync(join(linkedTarget, 'SKILL.md'), 'linked retired skill\n');
  symlinkSync(linkedTarget, join(codexSkills, 'pdd-merge'));

  // Populate $CODEX_HOME/skills with a marked older skill too.
  const customSkills = join(customCodex, 'skills');
  cpSync(join(pkg, 'skills/pdd'), join(customSkills, 'pdd'), { recursive: true });
  writeFileSync(join(customSkills, 'pdd', MARKER), JSON.stringify({ package: 'pdd', version: '0.1.15', digest: 'old' }));

  const repair = run(['setup'], { CODEX_HOME: customCodex });
  assert.equal(repair.status, 0, repair.stderr);

  for (const folder of [codexSkills, customSkills]) {
    for (const name of PDD_SKILL_NAMES) {
      assert.equal(JSON.parse(readFileSync(join(folder, name, MARKER), 'utf8')).version, version(), `${folder}/${name}`);
    }
  }
  assert.equal(existsSync(join(codexSkills, 'pdd-autopilot')), false);
  assert.equal(existsSync(join(codexSkills, 'pdd-feature')), false);
  assert.equal(readFileSync(join(codexSkills, 'pdd-check/SKILL.md'), 'utf8'), 'user unmarked retired skill\n');
  assert.equal(readFileSync(join(codexSkills, 'finish-pr/SKILL.md'), 'utf8'), 'custom user skill\n');
  assert.equal(readFileSync(join(codexSkills, 'pdd-merge/SKILL.md'), 'utf8'), 'linked retired skill\n');
  assert.equal(run(['--version'], { CODEX_HOME: customCodex }).stderr, '');
});

test('INSTALL15: #3424 syncOwnedUserSkills and post-update CLI auto-sync write zero files on empty/unmarked HOME or discovery/--json routes, and sync marked folders once per version', async t => {
  const { pkg, home, project, sandbox } = packageCopy(t);
  const stateRoot = join(sandbox, 'state-pdd');
  const claudeConfig = join(sandbox, 'claude-cfg');
  const customCodex = join(sandbox, 'codex-cfg');

  // 1. Brand-new empty HOME: zero skill folders created, and sync state is recorded once so subsequent commands do not rescan indefinitely (S1 L188 fix).
  assert.deepEqual(syncOwnedUserSkills({ packageRoot: pkg, home, claudeConfigDir: claudeConfig, codexHome: customCodex, stateRoot }), { updated: [] });
  assert.deepEqual(readdirSync(home), []);
  assert.equal(JSON.parse(readFileSync(join(stateRoot, 'skills-sync.json'), 'utf8')).version, version());
  assert.equal(existsSync(claudeConfig), false);

  // 2. Unmarked skills, symlinks and custom skills only: never modified even when forced.
  cpSync(join(pkg, 'skills/pdd'), join(home, '.agents/skills/pdd'), { recursive: true });
  writeFileSync(join(home, '.agents/skills/pdd/SKILL.md'), 'unmarked older copy\n');
  mkdirSync(join(home, '.agents/skills/pdd-autopilot'), { recursive: true });
  writeFileSync(join(home, '.agents/skills/pdd-autopilot/SKILL.md'), 'custom autopilot\n');
  mkdirSync(join(home, '.agents/skills/finish-pr'), { recursive: true });
  writeFileSync(join(home, '.agents/skills/finish-pr/SKILL.md'), 'custom finish-pr\n');

  assert.deepEqual(syncOwnedUserSkills({ packageRoot: pkg, home, claudeConfigDir: claudeConfig, codexHome: customCodex, stateRoot, force: true }), { updated: [] });
  assert.equal(readFileSync(join(home, '.agents/skills/pdd/SKILL.md'), 'utf8'), 'unmarked older copy\n');
  assert.equal(readFileSync(join(home, '.agents/skills/pdd-autopilot/SKILL.md'), 'utf8'), 'custom autopilot\n');
  assert.equal(readFileSync(join(home, '.agents/skills/finish-pr/SKILL.md'), 'utf8'), 'custom finish-pr\n');

  // 3. Seed older .pdd-skill.json-marked folders across .agents/skills, .codex/skills, $CODEX_HOME/skills and $CLAUDE_CONFIG_DIR/skills.
  rmSync(stateRoot, { recursive: true, force: true });
  rmSync(join(home, '.agents/skills/pdd'), { recursive: true, force: true });
  const targetRoots = [
    join(home, '.agents/skills'),
    join(home, '.codex/skills'),
    join(customCodex, 'skills'),
    join(claudeConfig, 'skills'),
  ];
  for (const skillRoot of targetRoots) {
    for (const name of PDD_SKILL_NAMES) {
      cpSync(join(pkg, 'skills', name), join(skillRoot, name), { recursive: true });
      writeFileSync(join(skillRoot, name, MARKER), JSON.stringify({ package: 'pdd', version: '0.1.12', digest: 'old' }));
    }
  }
  // Marked retired skills in .claude/skills are removed; unmarked pdd-autopilot and finish-pr in .agents/skills stay untouched.
  for (const retiredName of ['pdd-check', 'pdd-feature']) {
    mkdirSync(join(claudeConfig, 'skills', retiredName), { recursive: true });
    writeFileSync(join(claudeConfig, 'skills', retiredName, 'SKILL.md'), 'marked retired\n');
    writeFileSync(join(claudeConfig, 'skills', retiredName, MARKER), JSON.stringify({ package: 'pdd', version: '0.1.12', digest: 'old' }));
  }

  const env = { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: home, CLAUDE_CONFIG_DIR: claudeConfig, CODEX_HOME: customCodex, PDD_STATE_DIR: stateRoot, PDD_NO_UPDATE_CHECK: '1', PATH: '' };
  const capture = (isTTY = false) => ({ text: '', isTTY, write(s) { this.text += s; } });

  // 4. Discovery, completion, status/owner and --json routes skip auto-sync completely.
  for (const argv of [['--help'], ['--version'], ['completion', 'bash'], ['help', 'prompting'], ['accounts', 'status', '--json'], ['status', '--files'], ['owner', 'AGENTS.md']]) {
    const out = capture(true), err = capture(true);
    const useRepo = argv[0] === 'status' || argv[0] === 'owner';
    const code = await runPdd(argv, {
      cwd: useRepo ? root : project,
      packageRoot: pkg,
      env: useRepo ? { ...env, PATH: process.env.PATH } : env,
      stdout: out,
      stderr: err,
      pathDiagnostic: () => [],
    });
    assert.equal(code, 0, `${argv.join(' ')}: ${err.text}`);
    assert.equal(existsSync(join(stateRoot, 'skills-sync.json')), false, `must not sync on ${argv.join(' ')}`);
    assert.equal(JSON.parse(readFileSync(join(home, '.agents/skills/pdd', MARKER), 'utf8')).version, '0.1.12');
  }

  // 5. First normal interactive command syncs all 4 marked folders, removes marked retired skills, preserves unmarked skills, and prints one TTY notice on stderr.
  const ttyOut = capture(true), ttyErr = capture(true);
  const jobCode = await runPdd(['jobs'], {
    cwd: project,
    packageRoot: pkg,
    env,
    stdout: ttyOut,
    stderr: ttyErr,
    runtimeSlots: { jobs: async (_in, { stdout }) => { stdout.write('No active jobs.\n'); return 0; } },
  });
  assert.equal(jobCode, 0);
  assert.equal(ttyOut.text, 'No active jobs.\n');
  assert.equal(ttyErr.text, `Updated PDD skills to ${version()} (${targetRoots.join(', ')}).\n`);
  assert.equal(JSON.parse(readFileSync(join(stateRoot, 'skills-sync.json'), 'utf8')).version, version());

  for (const skillRoot of targetRoots) {
    for (const name of PDD_SKILL_NAMES) {
      assert.equal(JSON.parse(readFileSync(join(skillRoot, name, MARKER), 'utf8')).version, version(), `${skillRoot}/${name}`);
    }
  }
  assert.equal(existsSync(join(claudeConfig, 'skills/pdd-check')), false);
  assert.equal(existsSync(join(claudeConfig, 'skills/pdd-feature')), false);
  assert.equal(readFileSync(join(home, '.agents/skills/pdd-autopilot/SKILL.md'), 'utf8'), 'custom autopilot\n');
  assert.equal(readFileSync(join(home, '.agents/skills/finish-pr/SKILL.md'), 'utf8'), 'custom finish-pr\n');

  // 6. Cached skills-sync.json skips disk work on subsequent commands until CLI version advances.
  writeFileSync(join(home, '.agents/skills/pdd', MARKER), JSON.stringify({ package: 'pdd', version: '0.1.12', digest: 'old' }));
  assert.deepEqual(syncOwnedUserSkills({ packageRoot: pkg, home, claudeConfigDir: claudeConfig, codexHome: customCodex, stateRoot }), { updated: [] });
  assert.equal(JSON.parse(readFileSync(join(home, '.agents/skills/pdd', MARKER), 'utf8')).version, '0.1.12');

  // Non-TTY normal command when CLI version advances updates silently with zero stderr output.
  writeFileSync(join(stateRoot, 'skills-sync.json'), JSON.stringify({ version: '0.1.33' }));
  const quietOut = capture(false), quietErr = capture(false);
  await runPdd(['jobs'], {
    cwd: project,
    packageRoot: pkg,
    env,
    stdout: quietOut,
    stderr: quietErr,
    runtimeSlots: { jobs: async (_in, { stdout }) => { stdout.write('No active jobs.\n'); return 0; } },
  });
  assert.equal(quietErr.text, '');
  assert.equal(JSON.parse(readFileSync(join(home, '.agents/skills/pdd', MARKER), 'utf8')).version, version());

  // Plugin-aware sync: when Claude plugin is installed, syncOwnedUserSkills skips claudeConfig/skills.
  mkdirSync(join(claudeConfig, 'plugins'), { recursive: true });
  writeFileSync(join(claudeConfig, 'plugins/installed_plugins.json'), JSON.stringify({
    version: 2,
    plugins: { 'pdd@promptdriven': [{ scope: 'user', installPath: '/plugins/pdd' }] },
  }));
  writeFileSync(join(claudeConfig, 'skills/pdd', MARKER), JSON.stringify({ package: 'pdd', version: '0.1.12', digest: 'old' }));
  const pluginSync = syncOwnedUserSkills({ packageRoot: pkg, home, claudeConfigDir: claudeConfig, codexHome: customCodex, stateRoot, force: true });
  assert.equal(pluginSync.updated.includes(join(claudeConfig, 'skills')), false, 'plugin-managed Claude skills folder must be skipped during background sync');
  assert.equal(JSON.parse(readFileSync(join(claudeConfig, 'skills/pdd', MARKER), 'utf8')).version, '0.1.12');
});

test('INSTALL16: #3645 unmarked pdd-skills: retired folders and npx-skills/dangling symlinks are surfaced by --version and cleaned safely while preserving custom & git-checkout symlinks', t => {
  const { pkg, home, sandbox, run } = packageCopy(t);
  const agents = join(home, '.agents/skills');
  const claude = join(home, '.claude/skills');
  const agy = join(home, '.gemini/config/skills');
  const stateRoot = join(sandbox, 'state-sync');
  mkdirSync(agents, { recursive: true });
  mkdirSync(claude, { recursive: true });
  mkdirSync(agy, { recursive: true });

  // 1. Seed unmarked pdd-skills: 0.1.39 retired folders + npx-skills symlinks + dangling retired symlink.
  for (const name of ['pdd-bug', 'pdd-feature', 'pdd-prompting']) {
    for (const rootDir of [agents, agy]) {
      mkdirSync(join(rootDir, name), { recursive: true });
      writeFileSync(join(rootDir, name, 'SKILL.md'), `---\nname: ${name}\nmetadata:\n  pdd-skills: 0.1.39\n---\nOld skill.\n`);
    }
    symlinkSync(`../../.agents/skills/${name}`, join(claude, name));
  }
  symlinkSync('../../.agents/skills/pdd-graph', join(claude, 'pdd-graph')); // dangling symlink

  // 2. Seed protected entries: non-PDD skills, unmarked custom pdd-merge without pdd-skills:, and developer git-checkout symlinks.
  mkdirSync(join(agents, 'finish-pr'), { recursive: true });
  writeFileSync(join(agents, 'finish-pr/SKILL.md'), 'non-pdd finish-pr\n');
  mkdirSync(join(agy, 'cot-review'), { recursive: true });
  writeFileSync(join(agy, 'cot-review/SKILL.md'), 'non-pdd cot-review\n');
  mkdirSync(join(agents, 'pdd-merge'), { recursive: true });
  writeFileSync(join(agents, 'pdd-merge/SKILL.md'), '---\nname: pdd-merge\n---\nCustom user folder without pdd-skills\n');

  const devRepo = join(sandbox, 'dev-pdd');
  mkdirSync(join(devRepo, '.git'), { recursive: true });
  mkdirSync(join(devRepo, 'skills/pdd-setup'), { recursive: true });
  writeFileSync(join(devRepo, 'skills/pdd-setup/SKILL.md'), '---\nname: pdd-setup\nmetadata:\n  pdd-skills: 0.1.39\n---\nDev checkout\n');
  symlinkSync(join(devRepo, 'skills/pdd-setup'), join(agents, 'pdd-setup'));

  // 3. Before cleanup: `pdd --version` warns loudly about stranded retired skills across all 3 roots!
  const beforeVer = run(['--version']);
  assert.equal(beforeVer.status, 0);
  assert.equal(beforeVer.stdout, `${version()}\n`);
  assert.match(beforeVer.stderr, /Retired PDD skills remain in .*\.agents\/skills.*pdd-bug \(0\.1\.39\)/);
  assert.match(beforeVer.stderr, /Retired PDD skills remain in .*\.claude\/skills.*pdd-graph/);
  assert.match(beforeVer.stderr, /Retired PDD skills remain in .*\.gemini\/config\/skills.*pdd-feature \(0\.1\.39\)/);
  assert.match(beforeVer.stderr, /Run: pdd setup/);
  assert.doesNotMatch(beforeVer.stderr, /pdd-merge|pdd-setup/);

  // 4. syncOwnedUserSkills cleans all unmarked pdd-skills: retired dirs & symlinks, installs pdd/, preserves protected entries, and writes skills-sync.json cleanly.
  const synced = syncOwnedUserSkills({ packageRoot: pkg, home, stateRoot, env: { HOME: home }, force: true });
  assert.ok(synced.updated.includes(agents));
  assert.ok(synced.updated.includes(claude));
  assert.ok(synced.updated.includes(agy));

  for (const name of ['pdd-bug', 'pdd-feature', 'pdd-prompting']) {
    assert.equal(existsSync(join(agents, name)), false, `agents/${name} removed`);
    assert.equal(existsSync(join(agy, name)), false, `agy/${name} removed`);
    assert.throws(() => statSync(join(claude, name)), { code: 'ENOENT' });
  }
  assert.equal(existsSync(join(claude, 'pdd-graph')), false);
  for (const rootDir of [agents, claude, agy]) {
    assert.equal(JSON.parse(readFileSync(join(rootDir, 'pdd', MARKER), 'utf8')).version, version());
  }
  assert.equal(readFileSync(join(agents, 'finish-pr/SKILL.md'), 'utf8'), 'non-pdd finish-pr\n');
  assert.equal(readFileSync(join(agy, 'cot-review/SKILL.md'), 'utf8'), 'non-pdd cot-review\n');
  assert.match(readFileSync(join(agents, 'pdd-merge/SKILL.md'), 'utf8'), /Custom user folder/);
  assert.equal(readFileSync(join(devRepo, 'skills/pdd-setup/SKILL.md'), 'utf8').includes('Dev checkout'), true);
  assert.equal(existsSync(join(agents, 'pdd-setup')), true, 'developer git-checkout symlink preserved');
  assert.equal(JSON.parse(readFileSync(join(stateRoot, 'skills-sync.json'), 'utf8')).version, version());

  // 5. After cleanup: `pdd --version` prints ZERO stderr warnings!
  const afterVer = run(['--version']);
  assert.equal(afterVer.status, 0);
  assert.equal(afterVer.stdout, `${version()}\n`);
  assert.equal(afterVer.stderr, '');

  // 6. Bug #8: skills-sync.json is NEVER stamped when cleanup fails and retired PDD skills remain.
  const lockedState = join(sandbox, 'state-locked');
  const brokenHome = join(sandbox, 'broken-home');
  mkdirSync(join(brokenHome, '.agents/skills/pdd-bug'), { recursive: true });
  writeFileSync(join(brokenHome, '.agents/skills/pdd-bug/SKILL.md'), '---\nname: pdd-bug\nmetadata:\n  pdd-skills: 0.1.39\n---\n');
  // Point packageRoot at a directory without skills/pdd so sync triggers onError before cleaning.
  const brokenPkg = join(sandbox, 'broken-pkg');
  mkdirSync(brokenPkg, { recursive: true });
  writeFileSync(join(brokenPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: version() }));
  let errCount = 0;
  syncOwnedUserSkills({ packageRoot: brokenPkg, home: brokenHome, stateRoot: lockedState, env: { HOME: brokenHome }, onError: () => { errCount++; } });
  assert.equal(errCount, 1);
  assert.equal(existsSync(join(lockedState, 'skills-sync.json')), false, 'skills-sync.json must not be stamped when sync fails with retired skills remaining');

  // 7. Adversarial security & scope edge cases:
  //    (a) Symlinked SKILL.md inside a real folder must NEVER trigger deletion or overwrite.
  const secHome = join(sandbox, 'sec-home');
  const secAgents = join(secHome, '.agents/skills');
  const secTarget = join(sandbox, 'sec-external');
  mkdirSync(join(secAgents, 'pdd-bug'), { recursive: true });
  mkdirSync(secTarget, { recursive: true });
  writeFileSync(join(secTarget, 'SKILL.md'), '---\nname: pdd-bug\nmetadata:\n  pdd-skills: 0.1.39\n---\nExternal target\n');
  symlinkSync(join(secTarget, 'SKILL.md'), join(secAgents, 'pdd-bug/SKILL.md'));
  writeFileSync(join(secAgents, 'pdd-bug/notes.txt'), 'keep my custom notes\n');

  //    (b) Dangling symlink pointing into a git checkout (even > 6 levels deep!) must NEVER be unlinked.
  const deepGitRepo = join(sandbox, 'deep-git-repo');
  mkdirSync(join(deepGitRepo, '.git'), { recursive: true });
  const deepTarget = join(deepGitRepo, 'a/b/c/d/e/f/g/skills/pdd-feature');
  symlinkSync(deepTarget, join(secAgents, 'pdd-feature'));

  setupSkills({ packageRoot: pkg, cwd: sandbox, home: secHome, env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: secHome, PATH: '' } });
  assert.equal(readFileSync(join(secAgents, 'pdd-bug/notes.txt'), 'utf8'), 'keep my custom notes\n', 'folder with symlinked SKILL.md must stay untouched');
  assert.equal(existsSync(join(secTarget, 'SKILL.md')), true);
  assert.throws(() => statSync(join(secAgents, 'pdd-feature')), { code: 'ENOENT' });
  assert.equal(lstatSync(join(secAgents, 'pdd-feature')).isSymbolicLink(), true, 'dangling git-checkout symlink (>6 levels deep) must stay untouched');

  //    (c) Running `pdd --version` from cwd === home classifies user skill roots as 'user' and advises `Run: pdd setup` (not project instructions).
  const homeCwdSandbox = join(sandbox, 'home-is-cwd');
  mkdirSync(join(homeCwdSandbox, '.agents/skills/pdd-bug'), { recursive: true });
  writeFileSync(join(homeCwdSandbox, '.agents/skills/pdd-bug/SKILL.md'), '---\nname: pdd-bug\nmetadata:\n  pdd-skills: 0.1.39\n---\n');
  const verAtHome = spawnSync(process.execPath, [join(pkg, 'bin/pdd.mjs'), '--version'], {
    cwd: homeCwdSandbox,
    env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: homeCwdSandbox, PATH: '/usr/bin:/bin', PDD_NO_UPDATE_CHECK: '1' },
    encoding: 'utf8',
    timeout: 10000,
  });
  assert.equal(verAtHome.status, 0);
  assert.match(verAtHome.stderr, /Retired PDD skills remain in .*\.agents\/skills.*Run: pdd setup/);
  assert.doesNotMatch(verAtHome.stderr, /Remove these retired PDD skill folders/);

  //    (d) Project-local retired symlink inside a git repo IS surfaced read-only by findSkills().
  const projGit = join(sandbox, 'proj-git');
  mkdirSync(join(projGit, '.git'), { recursive: true });
  mkdirSync(join(projGit, '.agents/skills/pdd-bug'), { recursive: true });
  mkdirSync(join(projGit, '.claude/skills'), { recursive: true });
  writeFileSync(join(projGit, '.agents/skills/pdd-bug/SKILL.md'), '---\nname: pdd-bug\nmetadata:\n  pdd-skills: 0.1.39\n---\n');
  symlinkSync('../../.agents/skills/pdd-bug', join(projGit, '.claude/skills/pdd-bug'));
  const projFound = findSkills({ packageRoot: pkg, cwd: projGit, home: secHome });
  const projClaudeRow = projFound.find(r => r.root === join(projGit, '.claude/skills'));
  assert.ok(projClaudeRow, 'project-local retired symlink inside git repo surfaced by findSkills');
  assert.equal(projClaudeRow.scope, 'project');
  assert.deepEqual(projClaudeRow.retiredSkills, [{ name: 'pdd-bug', kind: 'symlink', version: '0.1.39' }]);

  //    (e) syncOwnedUserSkills with env: {} and explicit home writes skills-sync.json under explicit home (never OS homedir).
  const explicitHome = join(sandbox, 'explicit-home');
  mkdirSync(explicitHome, { recursive: true });
  syncOwnedUserSkills({ packageRoot: pkg, home: explicitHome, env: {} });
  assert.equal(existsSync(join(explicitHome, '.local/state/pdd/skills-sync.json')), true);

  //    (f) Symlinked $HOME with $HOME/.git (dotfiles repo) still cleans dangling retired symlinks inside $HOME.
  const realDotHome = join(sandbox, 'real-dot-home');
  const linkDotHome = join(sandbox, 'link-dot-home');
  mkdirSync(join(realDotHome, '.git'), { recursive: true });
  mkdirSync(join(realDotHome, '.claude/skills'), { recursive: true });
  symlinkSync(realDotHome, linkDotHome);
  symlinkSync('../../.agents/skills/pdd-bug', join(linkDotHome, '.claude/skills/pdd-bug'));
  setupSkills({ packageRoot: pkg, cwd: sandbox, home: linkDotHome, env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: linkDotHome, PATH: '' } });
  assert.throws(() => lstatSync(join(linkDotHome, '.claude/skills/pdd-bug')), { code: 'ENOENT' });

  //    (g) CODEX_HOME pointing inside cwd classifies overlapping retired-only root as 'user' (not 'project').
  const overlapCwd = join(sandbox, 'overlap-cwd');
  const overlapCodex = join(overlapCwd, '.codex');
  mkdirSync(join(overlapCodex, 'skills/pdd-bug'), { recursive: true });
  writeFileSync(join(overlapCodex, 'skills/pdd-bug/SKILL.md'), '---\nname: pdd-bug\nmetadata:\n  pdd-skills: 0.1.39\n---\n');
  const overlapFound = findSkills({ packageRoot: pkg, cwd: overlapCwd, home: secHome, codexHome: overlapCodex });
  const overlapRow = overlapFound.find(r => r.root === join(overlapCodex, 'skills'));
  assert.ok(overlapRow);
  assert.equal(overlapRow.scope, 'user');
  assert.deepEqual(overlapRow.retiredSkills, [{ name: 'pdd-bug', kind: 'dir', version: '0.1.39' }]);
});
