import { execFileSync } from 'node:child_process';
import { chmodSync, copyFileSync, cpSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { NATIVE_BINARIES, resolvePlatformBinaryDir, selectPlatforms, validateBinaryHeader } from './stage-native-packages.mjs';

const DEFAULT_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');

export function normalizeReleaseTag(tag) {
  if (typeof tag !== 'string') return null;
  const trimmed = tag.trim().replace(/^refs\/tags\//, '');
  const match = /^(?:alpha-)?v?(\d+\.\d+\.\d+(?:[-+][\w.-]+)?)$/.exec(trimmed);
  return match ? match[1] : null;
}

/** Convert a SemVer version (including -alpha/-beta/-rc prereleases) to its PEP 440 PyPI equivalent. */
export function toPep440Version(version) {
  const raw = String(version).trim();
  const match = /^(\d+\.\d+\.\d+)-(alpha|a|beta|b|rc)\.?(\d+)$/i.exec(raw);
  if (!match) return raw;
  const [, base, label, num] = match;
  const l = label.toLowerCase();
  return `${base}${l.startsWith('a') ? 'a' : l.startsWith('b') ? 'b' : 'rc'}${num}`;
}

/** Select npm dist-tag matching .github/workflows/release.yml. */
export function npmDistTagForVersion(version) {
  const raw = String(version).trim().toLowerCase();
  if (!raw.includes('-')) return 'latest';
  if (/-rc(?:\.|\d|$)/.test(raw)) return 'next';
  if (/-beta(?:\.|\d|$)/.test(raw)) return 'beta';
  if (/-alpha(?:\.|\d|$)/.test(raw)) return 'alpha';
  return 'alpha';
}

export function readPyprojectField(pyprojectText, fieldName) {
  const lines = String(pyprojectText).split(/\r?\n/);
  const pattern = new RegExp(`^${fieldName}\\s*=\\s*"([^"]+)"\\s*(?:#.*)?$`);
  let inProject = false;
  for (const raw of lines) {
    const line = raw.trim();
    if (!line || line.startsWith('#')) continue;
    if (line.startsWith('[')) {
      inProject = line === '[project]';
      continue;
    }
    if (inProject) {
      const match = pattern.exec(line);
      if (match) return match[1];
    }
  }
  return null;
}

export function readPyprojectVersion(pyprojectText) {
  return readPyprojectField(pyprojectText, 'version');
}

export function readPythonInitVersion(initText) {
  const match = /^__version__\s*=\s*"([^"]+)"/m.exec(String(initText));
  return match ? match[1] : null;
}

export function readCargoWorkspaceVersion(cargoTomlText) {
  const lines = String(cargoTomlText).split(/\r?\n/);
  let inWorkspacePkg = false;
  for (const raw of lines) {
    const line = raw.trim();
    if (!line || line.startsWith('#')) continue;
    if (line.startsWith('[')) {
      inWorkspacePkg = line === '[workspace.package]';
      continue;
    }
    if (inWorkspacePkg) {
      const match = /^version\s*=\s*"([^"]+)"\s*(?:#.*)?$/.exec(line);
      if (match) return match[1];
    }
  }
  return null;
}

function readCargoWorkspaceMemberNames(root, cargoTomlText) {
  const names = new Set();
  const lines = String(cargoTomlText).split(/\r?\n/);
  let inWorkspace = false;
  let inMembers = false;
  const memberDirs = [];
  for (const raw of lines) {
    const line = raw.trim();
    if (!line || line.startsWith('#')) continue;
    if (line.startsWith('[')) {
      inWorkspace = line === '[workspace]';
      inMembers = false;
      continue;
    }
    if (!inWorkspace) continue;
    if (!inMembers && /^members\s*=\s*\[/.test(line)) {
      inMembers = true;
    }
    if (inMembers) {
      for (const m of line.matchAll(/"([^"]+)"/g)) {
        memberDirs.push(m[1]);
      }
      if (line.includes(']')) inMembers = false;
    }
  }
  for (const relDir of memberDirs) {
    const memberCargo = join(root, relDir, 'Cargo.toml');
    let pkgName = null;
    if (existsSync(memberCargo)) {
      const text = readFileSync(memberCargo, 'utf8');
      let inPkg = false;
      for (const raw of text.split(/\r?\n/)) {
        const line = raw.trim();
        if (!line || line.startsWith('#')) continue;
        if (line.startsWith('[')) {
          inPkg = line === '[package]';
          continue;
        }
        if (inPkg) {
          const match = /^name\s*=\s*"([^"]+)"/.exec(line);
          if (match) {
            pkgName = match[1];
            break;
          }
        }
      }
    }
    names.add(pkgName || relDir.split('/').at(-1));
  }
  return names;
}

export function readSkillFrontmatterVersion(skillText) {
  const match = /^\s*pdd-skills:\s*([^\s#]+)\s*$/m.exec(String(skillText));
  return match ? match[1] : null;
}

/** Bundled skills whose `pdd-skills:` frontmatter follows package.json. */
export const BUNDLED_SKILL_NAMES = ['pdd', 'pdd-autopilot'];
const RUST_SKILLS_DIR = join('crates', 'pdd-setup', 'assets', 'skills');

/** Existing SKILL.md paths (relative to root) under `skills/` or the Rust setup assets. */
export function bundledSkillPaths(root, { source = true, rust = true } = {}) {
  return BUNDLED_SKILL_NAMES.flatMap(name => [
    ...(source ? [join('skills', name, 'SKILL.md')] : []),
    ...(rust ? [join(RUST_SKILLS_DIR, name, 'SKILL.md')] : []),
  ]).filter(rel => existsSync(join(root, rel)));
}

function setSkillVersions(root, version, which) {
  const updated = [];
  for (const rel of bundledSkillPaths(root, which)) {
    const rawSkill = readFileSync(join(root, rel), 'utf8');
    if (/^(\s*pdd-skills:\s*).+$/m.test(rawSkill)) {
      writeFileSync(join(root, rel), rawSkill.replace(/^(\s*pdd-skills:\s*).+$/m, `$1${version}`));
      updated.push(rel);
    }
  }
  return updated;
}

function syncRustWorkspaceFiles({ root, version }) {
  const updated = [];
  const cargoPath = join(root, 'Cargo.toml');
  if (existsSync(cargoPath)) {
    const cargoText = readFileSync(cargoPath, 'utf8');
    let inWorkspacePkg = false;
    let replacedCargo = false;
    const updatedCargo = cargoText
      .split(/\r?\n/)
      .map(line => {
        const trimmed = line.trim();
        if (trimmed.startsWith('[')) {
          inWorkspacePkg = trimmed === '[workspace.package]';
          return line;
        }
        if (inWorkspacePkg && !replacedCargo && /^version\s*=\s*"[^"]+"/.test(trimmed)) {
          replacedCargo = true;
          return line.replace(/version\s*=\s*"[^"]+"/, `version = "${version}"`);
        }
        return line;
      })
      .join('\n');
    if (replacedCargo) {
      writeFileSync(cargoPath, updatedCargo);
      updated.push('Cargo.toml');

      const cargoLockPath = join(root, 'Cargo.lock');
      if (existsSync(cargoLockPath)) {
        const memberNames = readCargoWorkspaceMemberNames(root, cargoText);
        if (memberNames.size > 0) {
          const lockText = readFileSync(cargoLockPath, 'utf8');
          let currentName = null;
          let updatedBlock = false;
          let changedLock = false;
          const updatedLock = lockText
            .split(/\r?\n/)
            .map(line => {
              const trimmed = line.trim();
              if (trimmed === '[[package]]') {
                currentName = null;
                updatedBlock = false;
                return line;
              }
              const nameMatch = /^name\s*=\s*"([^"]+)"$/.exec(trimmed);
              if (nameMatch) {
                currentName = nameMatch[1];
                return line;
              }
              if (currentName && memberNames.has(currentName) && !updatedBlock && /^version\s*=\s*"[^"]+"$/.test(trimmed)) {
                updatedBlock = true;
                const nextLine = line.replace(/version\s*=\s*"[^"]+"/, `version = "${version}"`);
                if (nextLine !== line) changedLock = true;
                return nextLine;
              }
              return line;
            })
            .join('\n');
          if (changedLock) {
            writeFileSync(cargoLockPath, updatedLock);
            updated.push('Cargo.lock');
          }
        }
      }
    }
  }

  updated.push(...setSkillVersions(root, version, { source: false, rust: true }));

  return updated;
}

export function checkVersionParity({ root = DEFAULT_ROOT, tag = null } = {}) {
  const pkgPath = join(root, 'package.json');
  const pyprojectPath = join(root, 'python', 'pyproject.toml');
  const pyInitPath = join(root, 'python', 'pdd_cli', '__init__.py');
  const cargoPath = join(root, 'Cargo.toml');
  const rustSkillPath = join(root, RUST_SKILLS_DIR, 'pdd', 'SKILL.md');

  const pkg = JSON.parse(readFileSync(pkgPath, 'utf8'));
  const npmVersion = pkg.version;
  const pyprojectVersion = readPyprojectVersion(readFileSync(pyprojectPath, 'utf8'));
  const pyInitVersion = readPythonInitVersion(readFileSync(pyInitPath, 'utf8'));
  const cargoVersion = existsSync(cargoPath) ? readCargoWorkspaceVersion(readFileSync(cargoPath, 'utf8')) : null;
  const rustSkillVersion = existsSync(rustSkillPath) ? readSkillFrontmatterVersion(readFileSync(rustSkillPath, 'utf8')) : null;

  const problems = [];
  if (typeof npmVersion !== 'string' || !npmVersion) {
    problems.push('package.json is missing a valid version string.');
  }
  const expectedPyVersion = typeof npmVersion === 'string' && npmVersion ? toPep440Version(npmVersion) : npmVersion;
  if (pyprojectVersion !== expectedPyVersion) {
    problems.push(`python/pyproject.toml version (${pyprojectVersion ?? 'missing'}) != expected PEP 440 version (${expectedPyVersion}) for package.json (${npmVersion}).`);
  }
  if (pyInitVersion !== expectedPyVersion) {
    problems.push(`python/pdd_cli/__init__.py __version__ (${pyInitVersion ?? 'missing'}) != expected PEP 440 version (${expectedPyVersion}) for package.json (${npmVersion}).`);
  }
  if (existsSync(cargoPath) && cargoVersion !== npmVersion) {
    problems.push(`Cargo.toml [workspace.package] version (${cargoVersion ?? 'missing'}) != package.json version (${npmVersion}).`);
  }
  const skillVersions = {};
  for (const rel of bundledSkillPaths(root)) {
    const skillVersion = readSkillFrontmatterVersion(readFileSync(join(root, rel), 'utf8'));
    skillVersions[rel] = skillVersion;
    if (skillVersion !== npmVersion) {
      problems.push(`${rel} pdd-skills (${skillVersion ?? 'missing'}) != package.json version (${npmVersion}).`);
    }
  }
  if (tag !== null && tag !== undefined && String(tag).trim() !== '') {
    const tagVersion = normalizeReleaseTag(tag);
    if (!tagVersion) {
      problems.push(`Release tag "${tag}" does not contain a valid semver version.`);
    } else if (tagVersion !== npmVersion) {
      problems.push(`Release tag "${tag}" (${tagVersion}) != package.json version (${npmVersion}).`);
    }
  }

  return {
    ok: problems.length === 0,
    version: npmVersion,
    pyVersion: expectedPyVersion,
    pyprojectVersion,
    pyInitVersion,
    cargoVersion,
    rustSkillVersion,
    skillVersions,
    tagVersion: tag ? normalizeReleaseTag(tag) : null,
    problems,
  };
}

export function syncPypiVersion({ root = DEFAULT_ROOT } = {}) {
  const pkg = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'));
  const version = pkg.version;
  if (typeof version !== 'string' || !version) {
    throw new Error('package.json is missing a valid version string.');
  }
  const pyVersion = toPep440Version(version);

  const pyprojectPath = join(root, 'python', 'pyproject.toml');
  const pyprojectText = readFileSync(pyprojectPath, 'utf8');
  let inProject = false;
  let replacedPyproject = false;
  const updatedPyproject = pyprojectText
    .split(/\r?\n/)
    .map(line => {
      const trimmed = line.trim();
      if (trimmed.startsWith('[')) {
        inProject = trimmed === '[project]';
        return line;
      }
      if (inProject && !replacedPyproject && /^version\s*=\s*"[^"]+"/.test(trimmed)) {
        replacedPyproject = true;
        return line.replace(/version\s*=\s*"[^"]+"/, `version = "${pyVersion}"`);
      }
      return line;
    })
    .join('\n');
  if (!replacedPyproject) {
    throw new Error('Could not find [project] version = "..." in python/pyproject.toml.');
  }
  writeFileSync(pyprojectPath, updatedPyproject);

  const pyInitPath = join(root, 'python', 'pdd_cli', '__init__.py');
  const pyInitText = readFileSync(pyInitPath, 'utf8');
  if (!/^__version__\s*=\s*"[^"]+"/m.test(pyInitText)) {
    throw new Error('Could not find __version__ = "..." in python/pdd_cli/__init__.py.');
  }
  const updatedInit = pyInitText.replace(/^__version__\s*=\s*"[^"]+"/m, `__version__ = "${pyVersion}"`);
  writeFileSync(pyInitPath, updatedInit);

  syncRustWorkspaceFiles({ root, version });
  setSkillVersions(root, version, { source: true, rust: false });

  return pyVersion;
}

const STRICT_SEMVER_RE = /^\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?$/;

/** Atomically update version strings across npm, lockfile, PyPI wrapper, Rust workspace, and bundled skill metadata
 *  for a clean 1-commit `X.Y.Z-rc.N` cut or `release/X.Y.Z` promotion commit. */
export function setReleaseVersion({ root = DEFAULT_ROOT, version } = {}) {
  const next = String(version ?? '').trim();
  if (!STRICT_SEMVER_RE.test(next)) {
    throw new Error(`Invalid release version "${version}". Expected SemVer such as 0.1.53-rc.1 or 0.1.53.`);
  }
  const updatedFiles = [];

  const pkgPath = join(root, 'package.json');
  const pkg = JSON.parse(readFileSync(pkgPath, 'utf8'));
  pkg.version = next;
  writeFileSync(pkgPath, `${JSON.stringify(pkg, null, 2)}\n`);
  updatedFiles.push('package.json');

  const lockPath = join(root, 'package-lock.json');
  if (existsSync(lockPath)) {
    const lock = JSON.parse(readFileSync(lockPath, 'utf8'));
    lock.version = next;
    if (lock.packages && typeof lock.packages[''] === 'object' && lock.packages[''] !== null) {
      lock.packages[''].version = next;
    }
    writeFileSync(lockPath, `${JSON.stringify(lock, null, 2)}\n`);
    updatedFiles.push('package-lock.json');
  }

  const pyVersion = syncPypiVersion({ root });
  updatedFiles.push('python/pyproject.toml', 'python/pdd_cli/__init__.py');
  for (const rel of ['Cargo.toml', 'Cargo.lock', ...bundledSkillPaths(root, { source: false, rust: true }), ...bundledSkillPaths(root, { source: true, rust: false })]) {
    if (existsSync(join(root, rel))) updatedFiles.push(rel);
  }

  return { version: next, pyVersion, updatedFiles };
}

const PYTHON_COPY_SKIP = new Set(['_bin', 'build', 'dist', '__pycache__']);

/** Build one platform-tagged `pdd-cli` wheel per native platform, plus one `py3-none-any` fallback.
 *  Each platform wheel carries the same `pdd`, `pdd-codex`, `pdd-claude` and `pdd-agy` binaries as the
 *  matching npm platform package. pip picks the fallback only when no platform wheel matches; its
 *  commands say how to build pdd with cargo. Needs the Python `build` and `wheel` packages. */
export function buildPypiWheels({
  root = DEFAULT_ROOT,
  nativeDir,
  outDir,
  platforms = null,
  python = process.env.PYTHON || 'python3',
  env = process.env,
} = {}) {
  if (!nativeDir || !outDir) throw new Error('Missing required options: --native-dir <dir> --out-dir <dir>.');
  const parity = checkVersionParity({ root });
  if (!parity.ok) throw new Error(`Cannot build PyPI wheels:\n${parity.problems.join('\n')}`);
  const outResolved = resolve(outDir);
  mkdirSync(outResolved, { recursive: true });
  const scratch = mkdtempSync(join(tmpdir(), 'pdd-pypi-wheel-'));
  const run = args => execFileSync(python, args, { env: { ...env, PYTHONDONTWRITEBYTECODE: '1' }, stdio: ['ignore', 'inherit', 'inherit'] });
  // Build a pure wheel from a copy of python/ (plus `_bin/` files), and give it its platform tag.
  const buildWheel = (name, binaries, pypiTag) => {
    const pyDir = join(scratch, name);
    cpSync(join(root, 'python'), pyDir, {
      recursive: true,
      filter: src => !PYTHON_COPY_SKIP.has(basename(src)) && !src.endsWith('.egg-info'),
    });
    if (binaries.length) mkdirSync(join(pyDir, 'pdd_cli', '_bin'));
    for (const [src, file] of binaries) {
      copyFileSync(src, join(pyDir, 'pdd_cli', '_bin', file));
      chmodSync(join(pyDir, 'pdd_cli', '_bin', file), 0o755);
    }
    const built = join(scratch, `${name}-dist`);
    run(['-m', 'build', '--wheel', '--outdir', built, pyDir]);
    // `wheel tags` keeps compound tags such as `manylinux_2_17_x86_64.musllinux_1_1_x86_64`.
    if (pypiTag) run(['-m', 'wheel', 'tags', '--remove', '--platform-tag', pypiTag, join(built, readdirSync(built)[0])]);
    const [wheel] = readdirSync(built);
    copyFileSync(join(built, wheel), join(outResolved, wheel));
  };
  try {
    const staged = selectPlatforms(platforms).map(platform => {
      const srcBinDir = resolvePlatformBinaryDir(resolve(nativeDir), platform);
      return [platform, NATIVE_BINARIES.map(bin => {
        const file = `${bin}${platform.ext}`;
        validateBinaryHeader(join(srcBinDir, file), platform);
        return [join(srcBinDir, file), file];
      })];
    });
    for (const [platform, binaries] of staged) buildWheel(platform.platformKey, binaries, platform.pypiTag);
    buildWheel('any', [], null);
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
  return readdirSync(outResolved).filter(name => name.endsWith('.whl')).sort();
}

function parseCliArgs(argv) {
  let check = false;
  let buildWheels = false;
  let nativeDir = null;
  let outDir = null;
  let platforms = null;
  let setVersion = null;
  let tag = null;
  let root = DEFAULT_ROOT;

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--check') check = true;
    else if (arg === '--build-wheels') buildWheels = true;
    else if (arg === '--native-dir') nativeDir = argv[++i] ?? '';
    else if (arg === '--out-dir') outDir = argv[++i] ?? '';
    else if (arg === '--platforms') platforms = argv[++i] ?? '';
    else if (arg === '--set') setVersion = argv[++i] ?? '';
    else if (arg.startsWith('--set=')) setVersion = arg.slice('--set='.length);
    else if (arg === '--tag') tag = argv[++i] ?? '';
    else if (arg.startsWith('--tag=')) tag = arg.slice('--tag='.length);
    else if (arg === '--root') root = resolve(argv[++i] ?? '.');
    else if (arg.startsWith('--root=')) root = resolve(arg.slice('--root='.length));
    else throw new Error(`Unknown argument: ${arg}`);
  }
  return { check, buildWheels, nativeDir, outDir, platforms, setVersion, tag, root };
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const opts = parseCliArgs(process.argv.slice(2));
    if (opts.setVersion !== null) {
      const res = setReleaseVersion({ root: opts.root, version: opts.setVersion });
      console.log(`Set release version to ${res.version} (PyPI: ${res.pyVersion}) in: ${res.updatedFiles.join(', ')}.`);
    } else if (opts.buildWheels) {
      const wheels = buildPypiWheels({ root: opts.root, nativeDir: opts.nativeDir, outDir: opts.outDir, platforms: opts.platforms });
      console.log(`Built PyPI wheels in ${opts.outDir}: ${wheels.join(', ')}`);
    } else if (opts.check) {
      const parity = checkVersionParity({ root: opts.root, tag: opts.tag });
      if (!parity.ok) {
        for (const p of parity.problems) console.error(p);
        console.error('Run `node scripts/sync-pypi-version.mjs` to sync Python package versions with package.json.');
        process.exit(1);
      }
      const tagSuffix = parity.tagVersion ? ` (release tag: ${opts.tag})` : '';
      console.log(`Version parity verified: ${parity.version}${tagSuffix}`);
    } else {
      const version = syncPypiVersion({ root: opts.root });
      console.log(`Synced Python wrapper version to ${version}.`);
    }
  } catch (err) {
    console.error(err?.message || String(err));
    process.exit(1);
  }
}
