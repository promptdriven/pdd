import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { cpSync, existsSync, mkdtempSync, mkdirSync, readFileSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { hasLegacyUnscopedPdd, runCliUpdate } from '../src/setup/cli-update.mjs';
import { runPdd } from '../src/pdd-cli.mjs';
import { PDD_SKILL_NAMES } from '../src/skills-install.mjs';

const packageRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const captureStream = () => ({ text: '', write(s) { this.text += s; } });

test('#3424/#3645 pdd update updates global CLI via npm-first, spawns newly installed binary setup --update, clears release-check.json, handles repeated updates, and pins --main SHA', async t => {
  const sandbox = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-cli-update-')));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));

  const prefix = join(sandbox, 'global');
  const globalPkg = join(prefix, 'lib/node_modules/@promptdriven/pdd');
  const home = join(sandbox, 'home');
  const repoDir = join(sandbox, 'repo');
  const binDir = join(prefix, 'bin');
  const competingPrefix = join(sandbox, 'competing');
  const competingBin = join(competingPrefix, 'bin/pdd');
  const env = { HOME: home, PATH: binDir };
  const updatePorts = {
    uid: process.getuid(),
    // Install discovery also checks system directories and login shells outside PATH.
    hostInstallPorts: { systemRoots: [competingBin], checkLoginShells: false },
  };
  mkdirSync(globalPkg, { recursive: true });
  mkdirSync(binDir, { recursive: true });
  mkdirSync(home, { recursive: true });
  mkdirSync(repoDir, { recursive: true });
  for (const part of ['bin', 'src', 'skills']) cpSync(join(packageRoot, part), join(globalPkg, part), { recursive: true });
  symlinkSync(join(globalPkg, 'bin/pdd.mjs'), join(binDir, 'pdd'));
  symlinkSync(join(packageRoot, 'node_modules'), join(globalPkg, 'node_modules'), 'dir');
  writeFileSync(join(globalPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.1.12', bin: { pdd: 'bin/pdd.mjs' } }));

  const targetVersion = JSON.parse(readFileSync(join(packageRoot, 'package.json'), 'utf8')).version;
  const releaseCache = join(home, '.local/state/pdd/release-check.json');
  mkdirSync(dirname(releaseCache), { recursive: true });
  writeFileSync(releaseCache, JSON.stringify({ checkedAt: Date.now(), latestTag: `alpha-v${targetVersion}`, latestVersion: targetVersion }));

  // Seed older .pdd-skill.json-marked folders in .agents/skills, .codex/skills and .claude/skills + retired skills + custom skills.
  const marker = '.pdd-skill.json';
  for (const rel of ['.agents/skills', '.codex/skills', '.claude/skills']) {
    const folder = join(home, rel);
    for (const name of PDD_SKILL_NAMES) {
      cpSync(join(packageRoot, 'skills', name), join(folder, name), { recursive: true });
      writeFileSync(join(folder, name, marker), JSON.stringify({ package: 'pdd', version: '0.1.12', digest: 'old' }));
    }
  }
  for (const retiredName of ['pdd-check', 'pdd-feature']) {
    mkdirSync(join(home, '.agents/skills', retiredName), { recursive: true });
    writeFileSync(join(home, '.agents/skills', retiredName, 'SKILL.md'), 'old retired\n');
    writeFileSync(join(home, '.agents/skills', retiredName, marker), JSON.stringify({ package: 'pdd', version: '0.1.12', digest: 'old' }));
  }
  mkdirSync(join(home, '.agents/skills/pdd-autopilot'), { recursive: true });
  writeFileSync(join(home, '.agents/skills/pdd-autopilot/SKILL.md'), 'user custom autopilot\n');
  mkdirSync(join(home, '.codex/skills/finish-pr'), { recursive: true });
  writeFileSync(join(home, '.codex/skills/finish-pr/SKILL.md'), 'user custom finish-pr\n');

  const { spawnSync: realSpawnSync } = await import('node:child_process');
  const spawned = [];
  const spawnSyncImpl = (file, args, opts) => {
    spawned.push([file, ...args]);
    if (file === 'npm') {
      writeFileSync(join(globalPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: targetVersion, bin: { pdd: 'bin/pdd.mjs' } }));
      return { status: 0, stdout: 'updated\n', stderr: '' };
    }
    // Delegate real `node <globalPkg>/bin/pdd.mjs setup --update` to the actual installed binary!
    return realSpawnSync(file, args, opts);
  };
  const fetchImpl = async url => ({
    ok: true,
    json: async () => url.includes('/commits/main')
      ? { sha: '0123456789abcdef0123456789abcdef01234567' }
      : [{ tag_name: `alpha-v${targetVersion}`, draft: false, prerelease: true, published_at: '2026-11-15T12:00:00Z' }],
  });

  // 1. Run `pdd update` via CLI dispatcher.
  const out1 = captureStream(), err1 = captureStream();
  const code1 = await runPdd(['update'], {
    cwd: repoDir,
    packageRoot: globalPkg,
    env,
    stdout: out1,
    stderr: err1,
    cliUpdatePorts: updatePorts,
    cliUpdate: {
      runCliUpdate: (opts, ports) => runCliUpdate({ ...opts, spawnSyncImpl, fetchImpl }, ports),
    },
  });
  assert.equal(code1, 0, err1.text);
  assert.equal(err1.text, '');
  assert.ok(out1.text.includes(`Updated pdd 0.1.12 -> ${targetVersion} (alpha-v${targetVersion}).`), out1.text);
  assert.match(out1.text, /Updated 1 PDD skill in .*\.agents\/skills: pdd/);
  assert.match(out1.text, /Removed retired PDD skills from .*\.agents\/skills: pdd-check, pdd-feature/);
  assert.equal(existsSync(releaseCache), false);
  assert.ok(spawned.some(cmd => cmd[0] === 'npm' && cmd.includes('--ignore-scripts') && !cmd.includes('--allow-git=root') && cmd.includes(`@promptdriven/pdd@${targetVersion}`)));
  assert.ok(spawned.some(cmd => cmd[0] === process.execPath && cmd[1] === join(globalPkg, 'bin/pdd.mjs') && cmd[2] === 'setup' && cmd[3] === '--update'));

  for (const rel of ['.agents/skills', '.codex/skills', '.claude/skills']) {
    for (const name of PDD_SKILL_NAMES) {
      assert.equal(JSON.parse(readFileSync(join(home, rel, name, marker), 'utf8')).version, targetVersion, `${rel}/${name}`);
    }
  }
  assert.equal(existsSync(join(home, '.agents/skills/pdd-check')), false);
  assert.equal(existsSync(join(home, '.agents/skills/pdd-feature')), false);
  assert.equal(readFileSync(join(home, '.agents/skills/pdd-autopilot/SKILL.md'), 'utf8'), 'user custom autopilot\n');
  assert.equal(readFileSync(join(home, '.codex/skills/finish-pr/SKILL.md'), 'utf8'), 'user custom finish-pr\n');

  // 2. Repeated update skips npm and delegates cleanly to `setup --update` (already current).
  spawned.length = 0;
  const out2 = captureStream(), err2 = captureStream();
  const res2 = await runCliUpdate({
    env,
    stdout: out2,
    stderr: err2,
    spawnSyncImpl,
    fetchImpl,
    packageRoot: globalPkg,
    home,
    cwd: repoDir,
  }, updatePorts);
  assert.equal(res2.exitCode, 0, err2.text);
  assert.equal(err2.text, '');
  assert.equal(res2.cliUpdated, false);
  assert.deepEqual(res2.updatedSkills, []);
  assert.equal(spawned.some(cmd => cmd[0] === 'npm'), false, 'must not spawn npm when already up to date');
  assert.equal(out2.text, `pdd ${targetVersion} is already up to date. PDD skills are current.\n`);

  // 2b. When project-local retired skills remain in cwd, `pdd update` must NOT falsely say "PDD skills are current."!
  mkdirSync(join(repoDir, '.agents/skills/pdd-bug'), { recursive: true });
  writeFileSync(join(repoDir, '.agents/skills/pdd-bug/SKILL.md'), '---\nname: pdd-bug\nmetadata:\n  pdd-skills: 0.1.39\n---\n');
  const outProj = captureStream(), errProj = captureStream();
  const resProj = await runCliUpdate({
    env,
    stdout: outProj,
    stderr: errProj,
    spawnSyncImpl,
    fetchImpl,
    packageRoot: globalPkg,
    home,
    cwd: repoDir,
  }, updatePorts);
  assert.equal(resProj.exitCode, 0, errProj.text);
  assert.equal(outProj.text.includes('PDD skills are current.'), false, outProj.text);
  assert.match(outProj.text, /Retired PDD skills remain in .*repo\/\.agents\/skills/);
  rmSync(join(repoDir, '.agents'), { recursive: true, force: true });

  // 3. `pdd update --main` pins exact 40-char commit SHA with --ignore-scripts (never mutable #main).
  const outMain = captureStream(), errMain = captureStream();
  const resMain = await runCliUpdate({
    env,
    stdout: outMain,
    stderr: errMain,
    main: true,
    spawnSyncImpl,
    fetchImpl,
    packageRoot: globalPkg,
    home,
    cwd: repoDir,
  }, updatePorts);
  assert.equal(resMain.exitCode, 0, errMain.text);
  assert.ok(spawned.some(cmd => cmd[0] === 'npm' && cmd.includes('--ignore-scripts') && cmd.includes('--allow-git=root') && cmd.includes('github:promptdriven/pdd#0123456789abcdef0123456789abcdef01234567')));
  assert.ok(!spawned.some(cmd => cmd.includes('github:promptdriven/pdd#main')));

  // A distinct executable in the fixture's system bin still triggers a warning.
  const competingPkg = join(competingPrefix, 'lib/node_modules/@promptdriven/pdd');
  cpSync(globalPkg, competingPkg, { recursive: true });
  mkdirSync(dirname(competingBin), { recursive: true });
  symlinkSync(join(competingPkg, 'bin/pdd.mjs'), competingBin);

  // 4. Release channel registry failure falls back to github: tag WITH --allow-git=root (primary registry attempt has NO --allow-git).
  writeFileSync(join(globalPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: '0.1.12', bin: { pdd: 'bin/pdd.mjs' } }));
  const fallbackNpmCalls = [];
  const outFb = captureStream(), errFb = captureStream();
  const resFb = await runCliUpdate({
    env,
    stdout: outFb,
    stderr: errFb,
    fetchImpl,
    spawnSyncImpl: (file, args, opts) => {
      if (file === 'npm') {
        fallbackNpmCalls.push(args);
        const spec = args.at(-1);
        if (spec.startsWith('@promptdriven/pdd@')) {
          return { status: 1, stdout: '', stderr: 'npm error E404 Not Found' };
        }
        if (!args.includes('--allow-git=root')) {
          return { status: 1, stdout: '', stderr: 'npm error code EALLOWGIT' };
        }
        writeFileSync(join(globalPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: targetVersion, bin: { pdd: 'bin/pdd.mjs' } }));
        return { status: 0, stdout: 'added 2 packages\n', stderr: '' };
      }
      return realSpawnSync(file, args, opts);
    },
    packageRoot: globalPkg,
    home,
    cwd: repoDir,
  }, updatePorts);
  assert.equal(resFb.exitCode, 0, errFb.text);
  assert.equal(fallbackNpmCalls.length, 2);
  assert.equal(fallbackNpmCalls[0].at(-1), `@promptdriven/pdd@${targetVersion}`);
  assert.equal(fallbackNpmCalls[0].some(a => a.startsWith('--allow-git')), false);
  assert.equal(fallbackNpmCalls[1].at(-1), `github:promptdriven/pdd#alpha-v${targetVersion}`);
  assert.ok(fallbackNpmCalls[1].includes('--allow-git=root'));
  assert.ok(errFb.text.includes(competingBin), errFb.text);
});

test('#3424/#3645 pdd update passes env to skillsInstall port, handles exit-2 older binary fallback, reports failures, and refuses git checkout', async t => {
  const sandbox = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-cli-update-cases-')));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));

  const targetVersion = JSON.parse(readFileSync(join(packageRoot, 'package.json'), 'utf8')).version;
  const prefix = join(sandbox, 'global');
  const globalPkg = join(prefix, 'lib/node_modules/@promptdriven/pdd');
  mkdirSync(join(globalPkg, 'bin'), { recursive: true });
  cpSync(join(packageRoot, 'skills'), join(globalPkg, 'skills'), { recursive: true });
  writeFileSync(join(globalPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd', version: targetVersion, bin: { pdd: 'bin/pdd.mjs' } }));
  writeFileSync(join(globalPkg, 'bin/pdd.mjs'), '#!/usr/bin/env node\n');

  const fetchImpl = async () => ({
    ok: true,
    json: async () => [{ tag_name: `alpha-v${targetVersion}`, draft: false, prerelease: true, published_at: '2026-11-15T12:00:00Z' }],
  });

  // Case A: Injected ports.skillsInstall receives env cleanly and surfaces failed folder with exit 1.
  const homeA = join(sandbox, 'home-a');
  mkdirSync(homeA, { recursive: true });
  let receivedEnv = null;
  const outFail = captureStream(), errFail = captureStream();
  const testEnv = { HOME: homeA, XDG_STATE_HOME: join(sandbox, 'xdg-state') };
  const resFail = await runCliUpdate({
    env: testEnv,
    stdout: outFail,
    stderr: errFail,
    fetchImpl,
    spawnSyncImpl: () => ({ status: 0, stdout: '', stderr: '' }),
    packageRoot: globalPkg,
    home: homeA,
    cwd: join(sandbox, 'empty-cwd'),
  }, {
    uid: process.getuid(),
    skillsInstall: {
      syncOwnedUserSkills: ({ env, onError }) => {
        receivedEnv = env;
        onError(join(homeA, '.codex/skills'), Object.assign(Error('permission denied'), { code: 'EACCES' }));
        return { updated: [] };
      },
      findSkills: () => [],
    },
  });
  assert.equal(resFail.exitCode, 1);
  assert.equal(receivedEnv, testEnv, 'syncOwnedUserSkills must receive env');
  assert.match(errFail.text, /Failed to update PDD skills in .*\.codex\/skills \(EACCES\)\. To recover, run: pdd setup/);

  // Case B: A target that rejects both setup flags falls back to local skills sync.
  const homeB = join(sandbox, 'home-b');
  cpSync(join(packageRoot, 'skills/pdd'), join(homeB, '.agents/skills/pdd'), { recursive: true });
  writeFileSync(join(homeB, '.agents/skills/pdd/.pdd-skill.json'), JSON.stringify({ package: 'pdd', version: '0.1.12', digest: 'old' }));
  const outB = captureStream(), errB = captureStream();
  const setupFlags = [];
  const resB = await runCliUpdate({
    env: { HOME: homeB, PDD_STATE_DIR: join(sandbox, 'state-b') },
    stdout: outB,
    stderr: errB,
    fetchImpl,
    spawnSyncImpl: (file, args) => {
      if (args[1] === 'setup') {
        const flag = args[2];
        setupFlags.push(flag);
        return { status: 2, stdout: '', stderr: `Unknown option "${flag}". Run pdd setup --help.\n` };
      }
      return { status: 0, stdout: '', stderr: '' };
    },
    packageRoot: globalPkg,
    home: homeB,
    cwd: join(sandbox, 'empty-cwd'),
  }, { uid: process.getuid() });
  assert.equal(resB.exitCode, 0, errB.text);
  assert.deepEqual(setupFlags, ['--update', '--upgrade']);
  assert.equal(JSON.parse(readFileSync(join(homeB, '.agents/skills/pdd/.pdd-skill.json'), 'utf8')).version, targetVersion);

  // Case C: Git checkout / non-global packageRoot refuses cleanly with 4-part remediation.
  const outCheckout = captureStream(), errCheckout = captureStream();
  const resCheckout = await runCliUpdate({
    env: { HOME: homeA },
    stdout: outCheckout,
    stderr: errCheckout,
    packageRoot,
    home: homeA,
  });
  assert.equal(resCheckout.exitCode, 1);
  assert.match(errCheckout.text, /git pull && npm install/);
});

test('#3474 hasLegacyUnscopedPdd guards reject unrelated packages, symlinks, .git checkouts, and dangling bin links', async t => {
  const sandbox = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-legacy-unscoped-3474-')));
  t.after(() => rmSync(sandbox, { recursive: true, force: true }));

  const guardRoot = join(sandbox, 'guards');
  const foreignPkgPrefix = join(guardRoot, 'unrelated-pdd');
  mkdirSync(join(foreignPkgPrefix, 'lib/node_modules/pdd'), { recursive: true });
  writeFileSync(join(foreignPkgPrefix, 'lib/node_modules/pdd/package.json'), JSON.stringify({ name: 'pdd', version: '2.0.0', bin: { pdd: 'cli.js' } }));
  assert.equal(hasLegacyUnscopedPdd(foreignPkgPrefix), false, 'unrelated npm package named pdd without bin/pdd.mjs must not match');

  const danglingPrefix = join(guardRoot, 'dangling-link');
  mkdirSync(join(danglingPrefix, 'bin'), { recursive: true });
  symlinkSync('../lib/node_modules/pdd/bin/pdd.mjs', join(danglingPrefix, 'bin/pdd'));
  assert.equal(hasLegacyUnscopedPdd(danglingPrefix), false, 'standalone/dangling bin/pdd symlink without node_modules/pdd must not match');

  const symlinkPkgTarget = join(guardRoot, 'real-target');
  mkdirSync(join(symlinkPkgTarget, 'bin'), { recursive: true });
  writeFileSync(join(symlinkPkgTarget, 'package.json'), JSON.stringify({ name: 'pdd', version: '0.1.31', bin: 'bin/pdd.mjs' }));
  writeFileSync(join(symlinkPkgTarget, 'bin/pdd.mjs'), '#!/usr/bin/env node\n');
  const symlinkPrefix = join(guardRoot, 'symlink-pkg');
  mkdirSync(join(symlinkPrefix, 'lib/node_modules'), { recursive: true });
  symlinkSync(symlinkPkgTarget, join(symlinkPrefix, 'lib/node_modules/pdd'));
  assert.equal(hasLegacyUnscopedPdd(symlinkPrefix), false, 'symlinked node_modules/pdd must not match');

  const gitPkgPrefix = join(guardRoot, 'git-pkg');
  mkdirSync(join(gitPkgPrefix, 'lib/node_modules/pdd/bin'), { recursive: true });
  mkdirSync(join(gitPkgPrefix, 'lib/node_modules/pdd/.git'), { recursive: true });
  writeFileSync(join(gitPkgPrefix, 'lib/node_modules/pdd/package.json'), JSON.stringify({ name: 'pdd', version: '0.1.31', bin: './bin/pdd.mjs' }));
  writeFileSync(join(gitPkgPrefix, 'lib/node_modules/pdd/bin/pdd.mjs'), '#!/usr/bin/env node\n');
  assert.equal(hasLegacyUnscopedPdd(gitPkgPrefix), false, '.git checkout inside node_modules/pdd must not match');
});
