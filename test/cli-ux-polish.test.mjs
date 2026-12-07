import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { formatGitRequiredError, plural, pluralWord, shortenHomePath } from '../src/shared/cli-format.mjs';
import { setupAgentMcp } from '../src/agent-mcp-setup.mjs';
import { initProject } from '../src/project-setup.mjs';
import { formatDoctorReport, runDoctor } from '../src/setup/doctor.mjs';
import { runCliUpdate } from '../src/setup/cli-update.mjs';
import { runProve } from '../src/core/prove.mjs';
import { runCompiledTest } from '../src/compiled-test.mjs';
import { runTargetBoth } from '../src/core/target-both.mjs';
import { runBlindBuild } from '../src/core/blind-build.mjs';
import { formatScreenComparison } from '../src/core/ui/screen-compare.mjs';
import { runPdd } from '../src/pdd-cli.mjs';

const REPO_ROOT = resolve(import.meta.dirname, '..');
const sink = () => ({ text: '', write(chunk) { this.text += String(chunk); return true; } });
const tempDir = (t, prefix) => {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), prefix)));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
};

test('shared cli-format helpers handle plurals, unified non-Git errors, and home path shortening', () => {
  assert.equal(plural(0, 'advisory', 'advisories'), '0 advisories');
  assert.equal(plural(1, 'advisory', 'advisories'), '1 advisory');
  assert.equal(plural(2, 'advisory', 'advisories'), '2 advisories');
  assert.equal(plural(1, 'check'), '1 check');
  assert.equal(plural(3, 'check'), '3 checks');
  assert.equal(pluralWord(1, 'input'), 'input');
  assert.equal(pluralWord(0, 'input'), 'inputs');

  assert.equal(
    formatGitRequiredError('pdd prove'),
    'pdd prove needs a Git repository.\nFix: run it inside your project, or run `git init`.',
  );

  assert.equal(shortenHomePath('/Users/alice', '/Users/alice'), '~');
  assert.equal(shortenHomePath('/Users/alice/.codex/config.toml', '/Users/alice'), '~/.codex/config.toml');
  assert.equal(shortenHomePath('/Users/alice2/file', '/Users/alice'), '/Users/alice2/file');
  assert.equal(shortenHomePath('/etc/hosts', '/Users/alice'), '/etc/hosts');
  assert.equal(shortenHomePath('/etc/hosts', '/'), '/etc/hosts');
  assert.equal(shortenHomePath('/tmp/a', ''), '/tmp/a');
  assert.equal(shortenHomePath('', '/Users/alice'), '');
});

test('pdd setup distinguishes gh missing vs signed out, isolates pre-write symlink failures, and prints 4-agent closing', async t => {
  const sandbox = tempDir(t, 'pdd-ux-setup-');
  const home = join(sandbox, 'home');
  const binNoGh = join(sandbox, 'bin-no-gh');
  const binWithGh = join(sandbox, 'bin-gh');
  const cwd = join(sandbox, 'repo');
  for (const d of [home, binNoGh, binWithGh, cwd]) mkdirSync(d, { recursive: true });
  writeFileSync(join(binWithGh, 'gh'), '#!/bin/sh\nexit 1\n', { mode: 0o755 });

  // 1. gh not installed vs gh installed & not signed in
  const outMissing = sink(), errMissing = sink();
  const code1 = await runPdd(['setup'], {
    cwd,
    packageRoot: REPO_ROOT,
    env: { HOME: home, PATH: binNoGh },
    stdout: outMissing,
    stderr: errMissing,
    setupSkills: () => [],
    setupAgentMcp: async () => 0,
    hostInstallWarnings: () => [],
    pathDiagnostic: () => [],
  });
  assert.equal(code1, 0, errMissing.text);
  assert.match(outMissing.text, /not installed/i);
  assert.match(outMissing.text, /Claude Code, Antigravity, or Gemini.*\$pdd \(Codex\)/);

  const outSignedOut = sink(), errSignedOut = sink();
  const code2 = await runPdd(['setup'], {
    cwd,
    packageRoot: REPO_ROOT,
    env: { HOME: home, PATH: `${binWithGh}:/usr/bin:/bin` },
    stdout: outSignedOut,
    stderr: errSignedOut,
    setupSkills: () => [],
    setupAgentMcp: async () => 0,
    hostInstallWarnings: () => [],
    pathDiagnostic: () => [],
  });
  assert.equal(code2, 0, errSignedOut.text);
  assert.match(outSignedOut.text, /not signed in/i);
  assert.doesNotMatch(outSignedOut.text, /not installed/i);

  // 2. Pre-write symlink appearing on one agent skips ONLY that agent and still writes healthy configs!
  const mcpHome = join(sandbox, 'mcp-home');
  mkdirSync(join(mcpHome, '.codex'), { recursive: true });
  mkdirSync(join(mcpHome, '.claude'), { recursive: true });
  writeFileSync(join(mcpHome, '.codex/config.toml'), '');
  writeFileSync(join(mcpHome, '.claude.json'), '{}\n');
  const realTarget = join(sandbox, 'other.toml');
  writeFileSync(realTarget, '');

  const mcpOut = sink(), mcpErr = sink();
  const mcpCode = await setupAgentMcp(
    { env: { HOME: mcpHome, PATH: '' }, packageRoot: REPO_ROOT },
    {
      stdout: mcpOut,
      stderr: mcpErr,
      interactive: true,
      confirm: async () => {
        // Turn Codex config into a symlink between preview and write.
        rmSync(join(mcpHome, '.codex/config.toml'));
        symlinkSync(realTarget, join(mcpHome, '.codex/config.toml'));
        return 'y';
      },
    },
  );
  assert.equal(mcpCode, 0, mcpErr.text);
  assert.match(mcpErr.text, /warning:.*~\/\.codex\/config\.toml.*symlink/i);
  assert.ok(JSON.parse(readFileSync(join(mcpHome, '.claude.json'), 'utf8')).mcpServers?.pdd, 'healthy Claude config must still be written');
});

test('pdd init writes AGENTS.md + CLAUDE.md when Claude Code is detected (not bare ~/.claude/skills) and deduplicates CLAUDE.md -> AGENTS.md symlink', async t => {
  const sandbox = tempDir(t, 'pdd-ux-init-');
  const repoA = join(sandbox, 'repo-a');
  const repoB = join(sandbox, 'repo-b');
  const homeSkillsOnly = join(sandbox, 'home-skills-only');
  const homeWithClaude = join(sandbox, 'home-claude');
  for (const d of [repoA, repoB, join(homeSkillsOnly, '.claude/skills/pdd'), homeWithClaude]) mkdirSync(d, { recursive: true });
  writeFileSync(join(homeWithClaude, '.claude.json'), '{}\n');

  // Bare ~/.claude/skills does NOT trigger CLAUDE.md creation.
  const resA = await initProject({ cwd: repoA, env: { HOME: homeSkillsOnly, PATH: '' } });
  assert.equal(resA.inGit, false);
  assert.equal(existsSync(join(repoA, 'AGENTS.md')), true);
  assert.equal(existsSync(join(repoA, 'CLAUDE.md')), false);

  // Detected Claude Code (~/.claude.json) creates both AGENTS.md and CLAUDE.md cleanly.
  const resB = await initProject({ cwd: repoB, env: { HOME: homeWithClaude, PATH: '' } });
  assert.equal(resB.changed, true);
  assert.equal(existsSync(join(repoB, 'AGENTS.md')), true);
  assert.equal(existsSync(join(repoB, 'CLAUDE.md')), true);
  assert.equal(resB.updatedFiles.length, 2);

  // Symlinked CLAUDE.md -> AGENTS.md updates AGENTS.md once without duplicating.
  const repoC = join(sandbox, 'repo-c');
  mkdirSync(repoC, { recursive: true });
  writeFileSync(join(repoC, 'AGENTS.md'), '# Rules\n');
  symlinkSync('AGENTS.md', join(repoC, 'CLAUDE.md'));
  const resC = await initProject({ cwd: repoC, env: { HOME: homeWithClaude, PATH: '' } });
  assert.equal(resC.updatedFiles.length, 1);
  const content = readFileSync(join(repoC, 'AGENTS.md'), 'utf8');
  assert.equal(content.match(/<!-- pdd:start -->/g)?.length, 1);
});

test('pdd doctor deduplicates repeated section fix lines, uses plural advisories, shortens --prefix paths, and says live previews', t => {
  const sandbox = tempDir(t, 'pdd-ux-doctor-');
  const home = join(sandbox, 'home');
  const cwd = join(sandbox, 'repo');
  for (const d of [home, cwd, join(home, '.codex'), join(home, '.claude'), join(home, '.gemini')]) mkdirSync(d, { recursive: true });
  writeFileSync(join(home, '.codex/config.toml'), '');
  writeFileSync(join(home, '.claude.json'), '{}\n');
  writeFileSync(join(home, '.gemini/settings.json'), '{}\n');

  const out = sink();
  const res = runDoctor(
    { cwd, env: { HOME: home, PATH: '/usr/bin:/bin', GH_TOKEN: 'gho_demo' }, packageRoot: REPO_ROOT, home, systemRoots: [], checkLoginShells: false },
    { stdout: out, nodeVersion: '22.20.0' },
  );
  assert.equal(res.exitCode, 1);
  const fixMatches = out.text.match(/^\s+fix: pdd setup --yes$/gm) ?? [];
  assert.equal(fixMatches.length, 1, `expected deduplicated single fix line in MCP section, got:\n${out.text}`);
  assert.match(out.text, /ready for live previews/);

  // 2 symlinked MCP configs -> "2 advisories" (not "2 advisory") and --prefix shortened under $HOME without quoting ~
  const syntheticReport = {
    ok: false,
    summary: { issues: 1, advisories: 2 },
    checks: {
      runtime: { status: 'ok', pdd_version: '0.1.56', node_version: '22.20.0', min_node_version: '22.16.0', node_compatible: true, install_kind: 'npm-global', current_bin: join(home, 'bin/pdd'), remediation: null },
      installs: {
        status: 'warn',
        installs: [{ isCurrent: true, path: join(home, 'bin/pdd') }, { isCurrent: false, path: join(home, '.nvm/versions/node/v20/bin/pdd') }],
        duplicates: [{ path: join(home, '.nvm/versions/node/v20/bin/pdd'), version: '0.1.40', kind: 'npm-global', shadowsCurrent: false, remediation: `npm uninstall -g @promptdriven/pdd --prefix '${join(home, '.nvm/versions/node/v20')}'` }],
        shell_splits: [],
        login_shells: [],
        unscoped_npm: { foreign: null, legacy: null, remediation: null },
      },
      skills: { status: 'ok', roots: [] },
      mcp: { status: 'advisory', agents: [{ name: 'Codex' }, { name: 'Gemini' }] },
      gh: { status: 'ok' },
    },
    findings: [
      { check: 'mcp', severity: 'advisory', message: 'Codex (~/.codex/config.toml): symlinked config', remediation: null },
      { check: 'mcp', severity: 'advisory', message: 'Gemini (~/.gemini/settings.json): symlinked config', remediation: null },
    ],
  };
  const formatted = formatDoctorReport(syntheticReport, { home });
  assert.match(formatted, /2 advisories/);
  assert.match(formatted, /--prefix ~\/\.nvm\/versions\/node\/v20\b/);
  assert.doesNotMatch(formatted, /--prefix '~\/\.nvm/);
});

test('pdd prove, --target code, and --blind-build return unified exit 2 outside Git; prove prints base-ref Fix hint', async t => {
  const outside = tempDir(t, 'pdd-ux-nogit-');

  const proveErr = sink();
  const proveRes = await runProve({ cwd: outside }, { stdout: sink(), stderr: proveErr });
  assert.equal(proveRes.exitCode, 2);
  assert.equal(proveErr.text, `${formatGitRequiredError('pdd prove')}\n`);

  const codeErr = sink();
  const codeExit = await runCompiledTest({ root: outside, words: [], json: false }, { stdout: sink(), stderr: codeErr });
  assert.equal(codeExit, 2);
  assert.equal(codeErr.text, `${formatGitRequiredError('pdd test --target code')}\n`);

  const blindErr = sink();
  const blindExit = await runBlindBuild({ root: outside, words: [] }, { stdout: sink(), stderr: blindErr });
  assert.equal(blindExit, 2);
  assert.equal(blindErr.text, `${formatGitRequiredError('pdd test --blind-build')}\n`);

  // Missing base ref in prove prints clear Fix hint
  const repo = tempDir(t, 'pdd-ux-nobase-');
  execFileSync('git', ['init', '-q', '-b', 'feature-only'], { cwd: repo });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd: repo });
  execFileSync('git', ['config', 'user.email', 'test@example.com'], { cwd: repo });
  writeFileSync(join(repo, 'README.md'), '# Demo\n');
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['commit', '-q', '-m', 'init'], { cwd: repo });

  const noBaseOut = sink();
  const noBaseRes = await runProve({ cwd: repo, json: false }, { stdout: noBaseOut, stderr: sink() });
  assert.equal(noBaseRes.exitCode, 3);
  assert.match(noBaseOut.text, /Fix: pdd prove --base <branch> \(for example: pdd prove --base HEAD~1\)/);
});

test('pdd test --target code groups repeated skip reasons, prints hint, exits 5 when nothing ran, and exits 0 with warning in 0-commit repo', async t => {
  const repo = tempDir(t, 'pdd-ux-code-');
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo });
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });
  writeFileSync(join(repo, 'app.mjs'), 'process.stdout.write("ok\\n");\n');
  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({ code: { commands: { 'prompts/app.prompt.md': 'node app.mjs' } } }));
  writeFileSync(join(repo, 'prompts/app.prompt.md'), '# App\n\nPrints ok.\n');
  writeFileSync(join(repo, 'user_stories/demo.md'), '# Demo\n\n## Acceptance criteria\n\n1. Prints ok.\n');
  writeFileSync(join(repo, 'tests/demo.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/demo.md',
    criteria: [{ id: 'AC1', text: 'Prints ok.' }],
    initial_world: {},
    simulation: {},
    context: [],
    steps: [{
      step_id: 's1',
      entry_path: 'prompts/app.prompt.md',
      operation: 'main',
      input: { argv: [] },
      checks: [{ criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'ok\n' }],
    }],
  }));

  // 0-commit repo where all checks pass -> exit 0 + calm stderr note!
  const out0 = sink(), err0 = sink();
  const exit0 = await runCompiledTest({ root: repo, words: ['demo'], json: false }, { stdout: out0, stderr: err0 });
  assert.equal(exit0, 0, `${out0.text}\n${err0.text}`);
  assert.match(out0.text, /^PASSED\s+user_stories\/demo\.md\s+no commits/m);
  assert.match(err0.text, /no commits yet/i);

  // Repeated identical skip reasons collapse into one grouped line + 1-line hint + exit 5!
  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({ code: { commands: {} } }));
  writeFileSync(join(repo, 'tests/demo.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/demo.md',
    criteria: [{ id: 'AC1', text: 'Prints ok.' }],
    initial_world: {},
    simulation: {},
    context: [],
    steps: [1, 2, 3].map(n => ({
      step_id: `s${n}`,
      entry_path: 'prompts/app.prompt.md',
      operation: 'main',
      input: { argv: [] },
      checks: [{ criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'ok\n' }],
    })),
  }));
  const outSkip = sink();
  const exitSkip = await runCompiledTest({ root: repo, words: ['demo'], json: false }, { stdout: outSkip, stderr: sink() });
  assert.equal(exitSkip, 5);
  assert.match(outSkip.text, /3 steps not run:/);
  assert.match(outSkip.text, /Hint: --target code is for stateless CLI prompts/);

  // --target both also groups repeated identical not-compared step reasons!
  const bothOut = sink();
  const bothExit = await runTargetBoth(
    { root: repo, words: ['demo'], json: false },
    {
      stdout: bothOut,
      stderr: sink(),
      check: async (_input, { stdout }) => {
        stdout.write(JSON.stringify({ rows: [{ test: 'tests/demo.json', state: 'passed', calls: 1 }] }) + '\n');
        return 0;
      },
    },
  );
  assert.equal(bothExit, 1);
  assert.match(bothOut.text, /1 interpreter call$/m);
  assert.match(bothOut.text, /3 steps not compared: code not run:/);
});

test('pdd test --blind-build deduplicates skip reasons, exits 2 when binary missing, and leases/releases parent Cloud seat without leaking GH_TOKEN', async t => {
  const repo = tempDir(t, 'pdd-ux-blind-');
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd: repo });
  execFileSync('git', ['config', 'user.email', 'test@example.com'], { cwd: repo });
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });
  writeFileSync(join(repo, 'prompts/app.prompt.md'), '# App\n\nPrints ok.\n');
  writeFileSync(join(repo, 'user_stories/demo.md'), '# Demo\n\n## Acceptance criteria\n\n1. Prints ok.\n');
  writeFileSync(join(repo, 'tests/demo.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/demo.md',
    criteria: [{ id: 'AC1', text: 'Prints ok.' }],
    initial_world: {},
    simulation: {},
    context: [],
    steps: Array.from({ length: 10 }, (_, i) => ({
      step_id: `step-${i + 1}`,
      entry_path: 'prompts/app.prompt.md',
      operation: 'main',
      input: { argv: [] },
      checks: [{ criterion_id: 'AC1', target: 'result', path: '/stdout', op: 'equals', value: 'ok\n' }],
    })),
  }));
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['commit', '-q', '-m', 'seed'], { cwd: repo });

  // 1. 10 repeated identical skip reasons collapse cleanly into one concise entry!
  const dupErr = sink();
  const dupCode = await runBlindBuild({ root: repo, words: ['demo'] }, { stdout: sink(), stderr: dupErr });
  assert.equal(dupCode, 2);
  assert.match(dupErr.text, /user_stories\/demo\.md \(10 steps\):/);
  assert.ok(dupErr.text.length < 400, `expected deduplicated message < 400 chars, got ${dupErr.text.length}`);

  // 2. Missing agent binary exits 2 before creating manifest
  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({ code: { commands: { 'prompts/app.prompt.md': 'node app.mjs' } } }));
  const missErr = sink();
  const missCode = await runBlindBuild(
    { root: repo, words: ['demo'], agent: 'agy' },
    { stdout: sink(), stderr: missErr, executableMissing: () => true },
  );
  assert.equal(missCode, 2);
  assert.match(missErr.text, /Antigravity.*agy.*not found/i);
  assert.equal(existsSync(join(repo, '.pdd/blind-build')), false);

  // 3. Parent-process Cloud seat lease injects seat env, strips GH_TOKEN, and releases in finally
  let seatAcquired = false, seatReleased = false, childEnvSeen = null;
  const runCode = await runBlindBuild(
    { root: repo, words: ['demo'], agent: 'codex' },
    {
      stdout: sink(),
      stderr: sink(),
      env: { HOME: repo, PATH: process.env.PATH, GH_TOKEN: 'gho_parent_secret' },
      acquireAgentSeat: async ({ agent, env }) => {
        seatAcquired = agent.id === 'codex' && env.GH_TOKEN === 'gho_parent_secret';
        return {
          env: { CODEX_HOME: '/tmp/leased-codex-seat', GH_TOKEN: 'gho_never_leak' },
          release: async () => { seatReleased = true; },
        };
      },
      runAgent: async ({ cwd, env }) => {
        childEnvSeen = env;
        writeFileSync(join(cwd, 'app.mjs'), 'process.stdout.write("ok\\n");\n');
        writeFileSync(join(cwd, 'pdd-decisions.json'), '[]');
        return { code: 0 };
      },
    },
  );
  assert.equal(runCode, 0);
  assert.equal(seatAcquired, true);
  assert.equal(seatReleased, true);
  assert.equal(childEnvSeen?.CODEX_HOME, '/tmp/leased-codex-seat');
  assert.equal(childEnvSeen?.GH_TOKEN, undefined);
});

test('pdd update shortens checkout path under $HOME, screen formatter shows repo-relative path, and focused --help works across all updated commands', async t => {
  const sandbox = tempDir(t, 'pdd-ux-misc-');
  const home = join(sandbox, 'home');
  const checkout = join(home, 'dev/pdd');
  mkdirSync(join(checkout, '.git'), { recursive: true });

  const upErr = sink();
  const upRes = await runCliUpdate({ packageRoot: checkout, home, env: { HOME: home }, stdout: sink(), stderr: upErr });
  assert.equal(upRes.exitCode, 1);
  assert.match(upErr.text, /~\/dev\/pdd/);
  assert.equal(upErr.text.includes(home), false);

  // Repo-relative drawing path in formatScreenComparison
  const screenText = formatScreenComparison({
    drawing: join(checkout, 'prompts/app.ui.svg'),
    viewport: { width: 800, height: 600 },
    passed: true,
    rows: [{ part: '#header-bar', kind: 'id', expected: 'visible at (400, 30)', actual: 'visible at (400, 30)', status: 'pass' }],
  });
  assert.match(screenText, /Screen vs drawing \(prompts\/app\.ui\.svg, 800 × 600\)/);
  assert.ok(screenText.includes('| #header-bar |'));

  // Concise focused --help checks for update, doctor, prove, init, setup
  for (const [argv, pattern] of [
    [['update', '--help'], /cargo install --locked --git/],
    [['doctor', '--help'], /Exit codes:/],
    [['prove', '--help'], /Bug-fix proof/],
    [['init', '--help'], /Optional for teams/],
    [['setup', '--help'], /--skills-dir PATH/],
  ]) {
    const out = sink(), err = sink();
    assert.equal(await runPdd(argv, { stdout: out, stderr: err }), 0, argv.join(' '));
    assert.equal(err.text, '');
    assert.match(out.text, pattern);
  }
  const upHelp = sink();
  await runPdd(['update', '--help'], { stdout: upHelp, stderr: sink() });
  assert.equal(upHelp.text.trimEnd().split('\n').length, 6);
  void spawnSync;
});
