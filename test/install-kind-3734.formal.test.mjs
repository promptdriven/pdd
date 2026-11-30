import './helpers/test-home.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  formatNpmInstallCommand,
  isGitInstallSpec,
  npmCommandForInstall,
} from '../src/shared/install-kind.mjs';

const REPO_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const PY_NO_BYTECODE_ENV = { ...process.env, PYTHONDONTWRITEBYTECODE: '1' };

function mulberry32(seed) {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function findPython3() {
  for (const cmd of ['python3', 'python']) {
    const res = spawnSync(cmd, ['-B', '-c', 'import sys; assert sys.version_info >= (3, 9); print(sys.executable)'], {
      env: PY_NO_BYTECODE_ENV,
      encoding: 'utf8',
    });
    if (!res.error && res.status === 0 && res.stdout.trim()) return res.stdout.trim();
  }
  return null;
}

const pick = (rng, list) => list[Math.floor(rng() * list.length)];
const randIdent = (rng, min = 2, max = 10) => {
  const first = 'abcdefghijklmnopqrstuvwxyz0123456789';
  const rest = 'abcdefghijklmnopqrstuvwxyz0123456789-_';
  const len = min + Math.floor(rng() * (max - min + 1));
  let out = first[Math.floor(rng() * first.length)];
  for (let i = 1; i < len; i += 1) out += rest[Math.floor(rng() * rest.length)];
  return out.replace(/-+$/, 'a');
};

const randHostLabel = (rng, min = 2, max = 10) => {
  const first = 'abcdefghijklmnopqrstuvwxyz0123456789';
  const rest = 'abcdefghijklmnopqrstuvwxyz0123456789-';
  const len = min + Math.floor(rng() * (max - min + 1));
  let out = first[Math.floor(rng() * first.length)];
  for (let i = 1; i < len; i += 1) out += rest[Math.floor(rng() * rest.length)];
  return out.replace(/-+$/, 'a');
};

test('#3734 formal Tier-1 seeded PRNG invariants: fail-closed security, least-privilege --allow-git=root, and JS/Python classifier parity', () => {
  const rng = mulberry32(0x3734cafe);
  const installs = [
    { kind: 'volta', npmBin: '/v/bin/npm', voltaHome: '/v', prefix: '/v' },
    { kind: 'npm-global', prefix: '/opt/npm' },
  ];
  const refs = ['', '#main', '#v0.1.56', '#0123456789abcdef0123456789abcdef01234567', '#semver:^1.2.0', '#path:packages/a'];
  const paritySamples = [];

  // 1. Valid Git spec families (120 generated cases): always true, always --allow-git=root on install, never on uninstall.
  for (let i = 0; i < 120; i += 1) {
    const org = randIdent(rng);
    const repo = randIdent(rng);
    const sub = randIdent(rng);
    const hostLabel = randHostLabel(rng);
    const ref = pick(rng, refs);
    const kind = i % 10;
    let spec;
    if (kind === 0) spec = `${pick(rng, ['github', 'GITHUB', 'bitbucket', 'gitlab'])}:${org}/${repo}${ref}`;
    else if (kind === 1) spec = `gitlab:${org}/${sub}/${repo}${ref}`;
    else if (kind === 2) spec = `gist:${rng() < 0.5 ? `${org}/` : ''}${repo}${ref}`;
    else if (kind === 3) spec = `sourcehut:~${org}/${repo}${ref}`;
    else if (kind === 4) spec = `${org}/${repo}${rng() < 0.3 ? '.git' : ''}${ref}`;
    else if (kind === 5) spec = `${pick(rng, ['git+https://', 'git+http://', 'git://', 'ssh://git@', 'git+ssh://git@'])}git.${hostLabel}.example${rng() < 0.4 ? ':2222' : ''}/${org}/${repo}${rng() < 0.5 ? '.git' : ''}${ref}`;
    else if (kind === 6) spec = `git@git.${hostLabel}.example:${org}/${repo}${rng() < 0.5 ? '.git' : ''}${ref}`;
    else if (kind === 7) spec = `https://${rng() < 0.3 ? 'www.' : ''}${pick(rng, ['github.com', 'gitlab.com', 'bitbucket.org'])}/${org}/${repo}${ref}`;
    else if (kind === 8) spec = `https://git.${hostLabel}.example/${org}/${repo}.git${rng() < 0.4 ? '/' : ''}${ref}`;
    else spec = `${rng() < 0.5 ? `@${org}/${repo}` : repo}@github:${org}/${repo}${ref}`;

    assert.equal(isGitInstallSpec(spec), true, `valid git spec failed: ${spec}`);
    paritySamples.push([spec, true]);

    const install = installs[i % installs.length];
    const installCmd = npmCommandForInstall(install, 'install', spec, {});
    assert.ok(installCmd.args.includes('--allow-git=root'), `missing --allow-git=root for ${spec}`);
    assert.equal(installCmd.args.includes('--allow-git=all'), false, `must never use --allow-git=all for ${spec}`);
    const uninstallCmd = npmCommandForInstall(install, 'uninstall', spec, {});
    assert.equal(uninstallCmd.args.some(a => a.startsWith('--allow-git')), false, `uninstall must not pass --allow-git for ${spec}`);
    assert.ok(formatNpmInstallCommand(install, spec).includes('--allow-git=root'), `formatted command missing --allow-git=root for ${spec}`);
  }

  // 2. Non-Git specs (100 generated cases): registry, *.git names, file:, local paths, archives, web non-repo URLs.
  for (let i = 0; i < 100; i += 1) {
    const a = randIdent(rng);
    const b = randIdent(rng);
    const kind = i % 8;
    let spec;
    if (kind === 0) spec = `${a}.git`;
    else if (kind === 1) spec = `@${a}/${b}.git`;
    else if (kind === 2) spec = `@${a}/${b}@1.2.${i % 10}`;
    else if (kind === 3) spec = `${pick(rng, ['file:./', 'file:///tmp/', './', '../', '/', '~/'])}${a}/${b}.git`;
    else if (kind === 4) spec = `npm:@${a}/${b}@1.0.0`;
    else if (kind === 5) spec = `https://${a}.example/${b}.${pick(rng, ['tgz', 'tar.gz', 'tar', 'zip'])}`;
    else if (kind === 6) spec = `https://github.com/${a}/${b}/${pick(rng, ['issues', 'releases', 'blob', 'archive'])}/${a}`;
    else spec = `${a}/${b}/${randIdent(rng)}`;

    assert.equal(isGitInstallSpec(spec), false, `non-git spec false-positive: ${spec}`);
    paritySamples.push([spec, false]);

    const install = installs[i % installs.length];
    assert.equal(npmCommandForInstall(install, 'install', spec, {}).args.some(arg => arg.startsWith('--allow-git')), false);
    assert.doesNotMatch(formatNpmInstallCommand(install, spec), /--allow-git/);
  }

  // 3. Hostile / flag-smuggling / control-char / shell-injection mutations (120 generated cases): ALWAYS false.
  const hostilePayloads = [
    spec => `--registry=${spec}`,
    spec => `-${spec}`,
    spec => `${spec} --evil`,
    spec => ` ${spec}`,
    spec => `${spec}\t`,
    spec => `${spec}\nrm -rf /`,
    spec => `${spec}\r\n--allow-git=all`,
    spec => `${spec}\u0000tail`,
    spec => `${spec};id`,
    spec => `${spec}|cat`,
    spec => `${spec}&id`,
    spec => `${spec}$(id)`,
    spec => `${spec}\`id\``,
    spec => `${spec}'quoted'`,
    spec => `${spec}"quoted"`,
    spec => `${spec}\\escaped`,
  ];
  for (let i = 0; i < 120; i += 1) {
    const base = `github:${randIdent(rng)}/${randIdent(rng)}#v1`;
    const mutated = hostilePayloads[i % hostilePayloads.length](base);
    assert.equal(isGitInstallSpec(mutated), false, `hostile spec accepted: ${JSON.stringify(mutated)}`);
    paritySamples.push([mutated, false]);
    const install = installs[i % installs.length];
    const cmd = npmCommandForInstall(install, 'install', mutated, {});
    assert.equal(cmd.args.slice(0, -1).some(arg => arg.startsWith('--allow-git')), false);
    const formatted = formatNpmInstallCommand(install, mutated);
    assert.doesNotMatch(formatted, /--ignore-scripts --allow-git=root/);
    assert.ok(formatted.includes("--ignore-scripts '"), `hostile spec must be shell-quoted: ${formatted}`);
  }

  // 4. Verify 100% JS <-> Python parity across all 340 generated worlds in a single clean `-B` process.
  const py = findPython3();
  if (py) {
    const pythonRoot = join(REPO_ROOT, 'python');
    const pyScript = [
      'import json, sys',
      `sys.path.insert(0, ${JSON.stringify(pythonRoot)})`,
      'from pdd_cli.cli import _is_git_install_spec',
      'samples = json.loads(sys.stdin.read())',
      'bad = [(s, exp, _is_git_install_spec(s)) for s, exp in samples if _is_git_install_spec(s) is not exp]',
      'assert not bad, f"JS/Python parity mismatch: {bad[:5]}"',
    ].join('\n');
    const res = spawnSync(py, ['-B', '-I', '-c', pyScript], {
      input: JSON.stringify(paritySamples),
      env: PY_NO_BYTECODE_ENV,
      encoding: 'utf8',
    });
    assert.equal(res.status, 0, res.stderr || res.stdout);
    assert.equal(existsSync(join(pythonRoot, 'pdd_cli', '__pycache__')), false, 'formal parity check must not write __pycache__');
  }
});
