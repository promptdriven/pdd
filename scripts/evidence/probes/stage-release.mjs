import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { basename, dirname, join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const parseTriple = v => String(v || '').match(/(\d+)\.(\d+)\.(\d+)/)?.slice(1).map(Number) || [0, 0, 0];
const isNewer = (cand, old) => {
  const a = parseTriple(cand), b = parseTriple(old);
  return a[0] > b[0] || (a[0] === b[0] && (a[1] > b[1] || (a[1] === b[1] && a[2] > b[2])));
};
const readTarballManifest = tgz => JSON.parse(execFileSync('tar', ['-xzOf', tgz, 'package/package.json'], { encoding: 'utf8' }));

// Unpack a tarball, let `edit` change files under `package/`, and pack it again as `out`.
function repack(tgz, workDir, out, edit) {
  mkdirSync(workDir, { recursive: true });
  execFileSync('tar', ['-xzf', tgz, '-C', workDir]);
  const pkgDir = join(workDir, 'package');
  const pkg = JSON.parse(readFileSync(join(pkgDir, 'package.json'), 'utf8'));
  edit(pkg, pkgDir);
  writeFileSync(join(pkgDir, 'package.json'), `${JSON.stringify(pkg, null, 2)}\n`);
  execFileSync('tar', ['-czf', out, '-C', workDir, 'package']);
  return pkg;
}

// A normal PR has candidate version == installed version, so `pdd update` would see nothing new.
// Then give the candidate the next patch version, in a temp copy only. pdd 0.1.65+ runs only with
// the native package of the same version, so the local `file:` native tarballs get that version too.
// Returns { targetVersion, tarball, pkg }. Throws `not-proved` when a native package would come
// from the registry, because no registry has the synthetic version.
export function prepareUpgradeCandidate(candTarball, oldVersion, workDir) {
  const cand = resolve(candTarball);
  const pkg = readTarballManifest(cand);
  if (isNewer(pkg.version, oldVersion)) return { targetVersion: pkg.version, tarball: cand, pkg };
  const [maj, min, pat] = parseTriple(oldVersion);
  const targetVersion = `${maj}.${min}.${pat + 1}`;
  const optionalDependencies = { ...(pkg.optionalDependencies ?? {}) };
  for (const [name, spec] of Object.entries(optionalDependencies)) {
    if (!name.startsWith('@promptdriven/pdd-')) continue;
    const file = String(spec).startsWith('file:') ? resolve(dirname(cand), String(spec).slice(5)) : null;
    if (!file || !existsSync(file)) {
      throw new Error(`not-proved: ${name}@${spec} is not a local tarball, so it cannot get synthetic version ${targetVersion}`);
    }
    const out = join(workDir, `${basename(file).replace(/\.t(?:ar\.)?gz$/i, '')}-${targetVersion}.tgz`);
    repack(file, join(workDir, `native-${basename(out)}`), out, native => { native.version = targetVersion; });
    optionalDependencies[name] = `file:${out}`;
  }
  const tarball = join(workDir, `cand-bumped-${targetVersion}.tgz`);
  const bumped = repack(cand, join(workDir, 'root'), tarball, (root, pkgDir) => {
    root.version = targetVersion;
    if (root.optionalDependencies) root.optionalDependencies = optionalDependencies;
    for (const skill of ['pdd', 'autopilot']) {
      const skillMd = join(pkgDir, 'skills', skill, 'SKILL.md');
      if (existsSync(skillMd)) {
        writeFileSync(skillMd, readFileSync(skillMd, 'utf8').replace(/^(  pdd-skills:\s*).+$/m, `$1${targetVersion}`));
      }
    }
  });
  return { targetVersion, tarball, pkg: bumped };
}

// The release workflow uses this same probe at the 0.1.60 compatibility boundary.
export function installedUpdateCommand(pddBin, env = process.env) {
  const help = spawnSync(pddBin, ['update', '--help'], { env, stdio: 'ignore', timeout: 30_000 });
  return help.status === 0 ? 'update' : 'upgrade';
}

// Stage the same GitHub release list for the JS fetch and the Rust gh fallback.
export function stageRelease(baseEnv, { shimDir, targetVersion, command }) {
  mkdirSync(shimDir, { recursive: true });
  const releaseList = JSON.stringify([{
    tag_name: `alpha-v${targetVersion}`,
    draft: false,
    prerelease: false,
  }]);
  const preload = join(shimDir, 'update-preload.mjs');
  writeFileSync(preload, `
if (process.argv[2] === ${JSON.stringify(command)}) {
  const origFetch = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    if (String(url).includes('api.github.com/repos/promptdriven/pdd/releases')) {
      return new Response(${JSON.stringify(releaseList)}, { status: 200, headers: { 'content-type': 'application/json' } });
    }
    return origFetch(url, init);
  };
} else {
  // npm, gh, and the installed CLI's setup run with the original environment.
  for (const [key, value] of Object.entries(JSON.parse(process.env.PDD_EVIDENCE_UPDATE_ENV))) {
    if (value === null) delete process.env[key];
    else process.env[key] = value;
  }
  delete process.env.PDD_EVIDENCE_UPDATE_ENV;
}
`);

  // Rust does its own HTTPS request. Fail that request so it uses its gh API fallback.
  const ghShim = join(shimDir, 'gh');
  writeFileSync(ghShim, `#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
const args = process.argv.slice(2);
if (args[0] === 'api' && args[1] === 'repos/promptdriven/pdd/releases?per_page=10') {
  console.log(${JSON.stringify(releaseList)});
} else {
  process.exit(spawnSync('gh', args, { stdio: 'inherit' }).status ?? 1);
}
`, { mode: 0o755 });

  const proxy = 'http://127.0.0.1:1';
  const overrides = {
    PATH: `${shimDir}:${baseEnv.PATH}`,
    NODE_OPTIONS: [baseEnv.NODE_OPTIONS, `--import=${pathToFileURL(preload)}`].filter(Boolean).join(' '),
    HTTPS_PROXY: proxy,
    https_proxy: proxy,
    NO_PROXY: '',
    no_proxy: '',
  };
  const original = Object.fromEntries(Object.keys(overrides).map(key => [key, baseEnv[key] ?? null]));
  const env = { ...baseEnv, ...overrides, PDD_EVIDENCE_UPDATE_ENV: JSON.stringify(original) };
  delete env.PDD_NO_UPDATE_CHECK;
  return env;
}
