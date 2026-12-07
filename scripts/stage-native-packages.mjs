import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import {
  chmodSync,
  closeSync,
  copyFileSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  openSync,
  readFileSync,
  readSync,
  renameSync,
  rmSync,
  statSync,
  writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const DEFAULT_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');

export const NATIVE_BINARIES = Object.freeze(['pdd', 'pdd-codex', 'pdd-claude', 'pdd-agy']);

// Keep aligned 1-to-1 with src/shared/native-launcher.mjs (PLATFORM_MAP) and .github/workflows/rust-matrix.yml.
// `pypiTag` is the platform tag of the matching pdd-cli wheel (scripts/sync-pypi-version.mjs --build-wheels);
// the static musl Linux binaries get one wheel tagged for both glibc (manylinux) and Alpine (musllinux).
// Tags are listed in the sorted order `wheel tags` writes into the file name.
// Linux packages ship static musl binaries that run on both glibc and musl distros, so we intentionally
// omit npm's `libc` restriction (adding `"libc": ["musl"]` would skip installation on Ubuntu/Debian).
export const NATIVE_PLATFORMS = Object.freeze([
  Object.freeze({
    artifactKey: 'darwin-arm64',
    platformKey: 'darwin-arm64',
    npmPkg: '@promptdriven/pdd-darwin-arm64',
    os: 'darwin',
    cpu: 'arm64',
    target: 'aarch64-apple-darwin',
    ext: '',
    releaseAsset: 'pdd-darwin-arm64',
    pypiTag: 'macosx_11_0_arm64',
    label: 'macOS arm64',
  }),
  Object.freeze({
    artifactKey: 'darwin-x64',
    platformKey: 'darwin-x64',
    npmPkg: '@promptdriven/pdd-darwin-x64',
    os: 'darwin',
    cpu: 'x64',
    target: 'x86_64-apple-darwin',
    ext: '',
    releaseAsset: 'pdd-darwin-x64',
    pypiTag: 'macosx_10_12_x86_64',
    label: 'macOS x64',
  }),
  Object.freeze({
    artifactKey: 'linux-x64-musl',
    platformKey: 'linux-x64',
    npmPkg: '@promptdriven/pdd-linux-x64',
    os: 'linux',
    cpu: 'x64',
    target: 'x86_64-unknown-linux-musl',
    ext: '',
    releaseAsset: 'pdd-linux-x64-musl',
    pypiTag: 'manylinux2014_x86_64.manylinux_2_17_x86_64.musllinux_1_1_x86_64',
    label: 'Linux x64 (static musl)',
  }),
  Object.freeze({
    artifactKey: 'linux-arm64-musl',
    platformKey: 'linux-arm64',
    npmPkg: '@promptdriven/pdd-linux-arm64',
    os: 'linux',
    cpu: 'arm64',
    target: 'aarch64-unknown-linux-musl',
    ext: '',
    releaseAsset: 'pdd-linux-arm64-musl',
    pypiTag: 'manylinux2014_aarch64.manylinux_2_17_aarch64.musllinux_1_1_aarch64',
    label: 'Linux arm64 (static musl)',
  }),
  Object.freeze({
    artifactKey: 'win32-x64',
    platformKey: 'win32-x64',
    npmPkg: '@promptdriven/pdd-win32-x64',
    os: 'win32',
    cpu: 'x64',
    target: 'x86_64-pc-windows-msvc',
    ext: '.exe',
    releaseAsset: 'pdd-win32-x64.exe',
    pypiTag: 'win_amd64',
    label: 'Windows x64',
  }),
]);

const MACHO_MAGICS = new Set([
  'feedface',
  'cefaedfe',
  'feedfacf',
  'cffaedfe',
  'cafebabe',
  'bebafeca',
  'cafebabf',
  'bfbafeca',
]);

const SCRUB_ENV_EXACT = new Set([
  'NPM_TOKEN',
  'NODE_AUTH_TOKEN',
  'PYPI_API_TOKEN',
  'TWINE_PASSWORD',
  'TWINE_USERNAME',
]);

function cleanPackEnv(sourceEnv, cacheDir) {
  const env = { ...sourceEnv };
  for (const key of Object.keys(env)) {
    if (SCRUB_ENV_EXACT.has(key) || /^npm_config_/i.test(key)) {
      delete env[key];
    }
  }
  env.npm_config_cache = cacheDir;
  env.COPYFILE_DISABLE = '1';
  return env;
}

function sha256File(filePath) {
  return createHash('sha256').update(readFileSync(filePath)).digest('hex');
}

export function validateBinaryHeader(filePath, platform) {
  if (!existsSync(filePath)) {
    throw new Error(`Missing native binary for ${platform.platformKey}: ${filePath}`);
  }
  const st = statSync(filePath);
  if (!st.isFile() || st.size < 32) {
    throw new Error(`Invalid native binary (not a regular file or too small: ${st.size} bytes): ${filePath}`);
  }
  let fd;
  const buf = Buffer.alloc(64);
  let n = 0;
  try {
    fd = openSync(filePath, 'r');
    n = readSync(fd, buf, 0, 64, 0);
  } finally {
    if (fd !== undefined) closeSync(fd);
  }

  if (platform.os === 'darwin') {
    const hex = buf.subarray(0, 4).toString('hex');
    if (n < 32 || !MACHO_MAGICS.has(hex)) {
      throw new Error(`Expected Mach-O executable for ${platform.platformKey}, got magic 0x${hex}: ${filePath}`);
    }
    return;
  }
  if (platform.os === 'linux') {
    if (n < 64 || buf[0] !== 0x7f || buf[1] !== 0x45 || buf[2] !== 0x4c || buf[3] !== 0x46) {
      throw new Error(`Expected ELF executable for ${platform.platformKey}: ${filePath}`);
    }
    if (buf[5] !== 1) {
      throw new Error(`Expected little-endian ELF executable for ${platform.platformKey}: ${filePath}`);
    }
    const machine = buf.readUInt16LE(18);
    const expectedMachine = platform.cpu === 'x64' ? 0x3e : 0xb7;
    if (machine !== expectedMachine) {
      throw new Error(
        `ELF architecture mismatch for ${platform.platformKey}: got e_machine=0x${machine.toString(16)}, expected 0x${expectedMachine.toString(16)}: ${filePath}`,
      );
    }
    return;
  }
  if (platform.os === 'win32') {
    if (n < 64 || buf[0] !== 0x4d || buf[1] !== 0x5a) {
      throw new Error(`Expected PE (MZ) executable for ${platform.platformKey}: ${filePath}`);
    }
    return;
  }
  throw new Error(`Unsupported platform OS "${platform.os}" for ${platform.platformKey}.`);
}

export function buildPlatformManifest(platform, version, rootPkg = {}) {
  return {
    name: platform.npmPkg,
    version,
    description: `Native ${platform.label} binaries for @promptdriven/pdd (pdd, pdd-codex, pdd-claude, pdd-agy)`,
    license: rootPkg.license || 'MIT',
    os: [platform.os],
    cpu: [platform.cpu],
    preferUnplugged: true,
    ...(rootPkg.repository ? { repository: rootPkg.repository } : {}),
    ...(rootPkg.homepage ? { homepage: rootPkg.homepage } : {}),
    ...(rootPkg.bugs ? { bugs: rootPkg.bugs } : {}),
    files: ['bin/', 'LICENSE', 'README.md', 'SHA256SUMS.txt'],
    publishConfig: {
      access: 'public',
    },
  };
}

export function buildOptionalDependenciesMap(version, platforms = NATIVE_PLATFORMS) {
  const deps = {};
  for (const platform of platforms) {
    deps[platform.npmPkg] = version;
  }
  return deps;
}

export function resolvePlatformBinaryDir(nativeDir, platform) {
  const candidates = [
    join(nativeDir, platform.artifactKey),
    join(nativeDir, `pdd-native-${platform.artifactKey}`),
    join(nativeDir, platform.platformKey),
    join(nativeDir, `pdd-native-${platform.platformKey}`),
  ];
  for (const dir of candidates) {
    if (existsSync(join(dir, `pdd${platform.ext}`))) return dir;
  }
  throw new Error(
    `Could not locate native binaries for ${platform.platformKey} under ${nativeDir} (checked: ${candidates.join(', ')}).`,
  );
}

export function stampRootTarballOptionalDeps({
  tarballPath,
  version,
  optionalDependencies = buildOptionalDependenciesMap(version),
  env: sourceEnv = process.env,
} = {}) {
  const absTarball = resolve(tarballPath);
  if (!existsSync(absTarball)) {
    throw new Error(`Root npm tarball not found: ${absTarball}`);
  }
  const scratch = mkdtempSync(join(tmpdir(), 'pdd-stamp-root-'));
  try {
    const cacheDir = join(scratch, 'npm-cache');
    const extractDir = join(scratch, 'extract');
    const repackDir = join(scratch, 'repack');
    mkdirSync(cacheDir, { recursive: true });
    mkdirSync(extractDir, { recursive: true });
    mkdirSync(repackDir, { recursive: true });

    const env = cleanPackEnv(sourceEnv, cacheDir);
    execFileSync('tar', ['-xzf', absTarball, '-C', extractDir], { env });

    const pkgDir = join(extractDir, 'package');
    const pkgPath = join(pkgDir, 'package.json');
    const pkg = JSON.parse(readFileSync(pkgPath, 'utf8'));
    if (version && pkg.version !== version) {
      throw new Error(`Root tarball version (${pkg.version}) != expected version (${version}).`);
    }
    pkg.optionalDependencies = {
      ...(pkg.optionalDependencies ?? {}),
      ...optionalDependencies,
    };
    writeFileSync(pkgPath, `${JSON.stringify(pkg, null, 2)}\n`);

    const packOut = execFileSync('npm', ['pack', '--ignore-scripts', '--json', '--pack-destination', repackDir], {
      cwd: pkgDir,
      env,
      encoding: 'utf8',
      maxBuffer: 16 * 1024 * 1024,
    });
    const packed = JSON.parse(packOut)[0];
    if (!packed?.filename) {
      throw new Error('`npm pack --json` did not report a filename while repacking root tarball.');
    }
    const repackedPath = join(repackDir, packed.filename);
    const tmpDest = `${absTarball}.tmp-${process.pid}`;
    copyFileSync(repackedPath, tmpDest);
    renameSync(tmpDest, absTarball);
    return { tarballPath: absTarball, version: pkg.version, optionalDependencies: pkg.optionalDependencies };
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
}

export function selectPlatforms(platformFilter = null) {
  if (!platformFilter) return [...NATIVE_PLATFORMS];
  const requested = Array.isArray(platformFilter)
    ? platformFilter
    : String(platformFilter)
        .split(',')
        .map(s => s.trim())
        .filter(Boolean);
  if (requested.length === 0) return [...NATIVE_PLATFORMS];

  const selected = [];
  for (const key of requested) {
    const found = NATIVE_PLATFORMS.find(p => p.platformKey === key || p.artifactKey === key || p.npmPkg === key);
    if (!found) {
      const valid = NATIVE_PLATFORMS.map(p => p.platformKey).join(', ');
      throw new Error(`Unknown native platform "${key}". Expected one of: ${valid}`);
    }
    if (!selected.includes(found)) selected.push(found);
  }
  return selected;
}

export function stageNativePackages({
  root = DEFAULT_ROOT,
  nativeDir,
  outDir,
  version = null,
  platforms = null,
  stampRootTarball = null,
  env: sourceEnv = process.env,
} = {}) {
  if (!nativeDir) throw new Error('Missing required option: --native-dir <dir>.');
  if (!outDir) throw new Error('Missing required option: --out-dir <dir>.');

  const rootResolved = resolve(root);
  const nativeResolved = resolve(nativeDir);
  const outResolved = resolve(outDir);
  const rootPkg = JSON.parse(readFileSync(join(rootResolved, 'package.json'), 'utf8'));
  const targetVersion = version || rootPkg.version;
  if (typeof targetVersion !== 'string' || !targetVersion.trim()) {
    throw new Error('Could not determine release version from package.json.');
  }

  const chosenPlatforms = selectPlatforms(platforms);
  const npmPlatformOut = join(outResolved, 'npm-platform');
  const ghReleaseOut = join(outResolved, 'github-release');
  mkdirSync(npmPlatformOut, { recursive: true });
  mkdirSync(ghReleaseOut, { recursive: true });

  const scratch = mkdtempSync(join(tmpdir(), 'pdd-native-stage-'));
  try {
    const cacheDir = join(scratch, 'npm-cache');
    mkdirSync(cacheDir, { recursive: true });
    const env = cleanPackEnv(sourceEnv, cacheDir);

    const licensePath = join(rootResolved, 'LICENSE');
    const manifestEntries = [];
    const ghReleaseChecksums = [];

    for (const platform of chosenPlatforms) {
      const srcBinDir = resolvePlatformBinaryDir(nativeResolved, platform);
      const pkgStageDir = join(scratch, platform.platformKey);
      const pkgBinDir = join(pkgStageDir, 'bin');
      mkdirSync(pkgBinDir, { recursive: true });

      const pkgChecksums = [];
      for (const bin of NATIVE_BINARIES) {
        const binFile = `${bin}${platform.ext}`;
        const srcBin = join(srcBinDir, binFile);
        validateBinaryHeader(srcBin, platform);
        const dstBin = join(pkgBinDir, binFile);
        copyFileSync(srcBin, dstBin);
        if (platform.os !== 'win32') {
          chmodSync(dstBin, 0o755);
        }
        const digest = sha256File(dstBin);
        pkgChecksums.push(`${digest}  bin/${binFile}`);

        if (bin === 'pdd') {
          const releaseAssetPath = join(ghReleaseOut, platform.releaseAsset);
          copyFileSync(srcBin, releaseAssetPath);
          if (platform.os !== 'win32') {
            chmodSync(releaseAssetPath, 0o755);
          }
          ghReleaseChecksums.push(`${digest}  ${platform.releaseAsset}`);
        }
      }

      writeFileSync(join(pkgStageDir, 'SHA256SUMS.txt'), `${pkgChecksums.join('\n')}\n`);
      if (existsSync(licensePath)) {
        copyFileSync(licensePath, join(pkgStageDir, 'LICENSE'));
      }
      writeFileSync(
        join(pkgStageDir, 'README.md'),
        [
          `# ${platform.npmPkg}`,
          '',
          `Native ${platform.label} binaries (\`pdd\`, \`pdd-codex\`, \`pdd-claude\`, \`pdd-agy\`) for [\`@promptdriven/pdd\`](https://www.npmjs.com/package/@promptdriven/pdd).`,
          '',
          'This package is installed automatically as an optional dependency of `@promptdriven/pdd`.',
          '',
        ].join('\n'),
      );
      const platformManifest = buildPlatformManifest(platform, targetVersion, rootPkg);
      writeFileSync(join(pkgStageDir, 'package.json'), `${JSON.stringify(platformManifest, null, 2)}\n`);

      const packOut = execFileSync('npm', ['pack', '--ignore-scripts', '--json', '--pack-destination', npmPlatformOut], {
        cwd: pkgStageDir,
        env,
        encoding: 'utf8',
        maxBuffer: 16 * 1024 * 1024,
      });
      const packed = JSON.parse(packOut)[0];
      if (!packed?.filename) {
        throw new Error(`npm pack failed to emit filename for ${platform.npmPkg}.`);
      }

      manifestEntries.push({
        name: platform.npmPkg,
        version: targetVersion,
        platformKey: platform.platformKey,
        artifactKey: platform.artifactKey,
        os: platform.os,
        cpu: platform.cpu,
        target: platform.target,
        tarball: `npm-platform/${packed.filename}`,
        tarballPath: join(npmPlatformOut, packed.filename),
        releaseAsset: `github-release/${platform.releaseAsset}`,
      });
    }

    writeFileSync(join(ghReleaseOut, 'SHA256SUMS.txt'), `${ghReleaseChecksums.join('\n')}\n`);

    let stampedRoot = null;
    if (stampRootTarball) {
      stampedRoot = stampRootTarballOptionalDeps({
        tarballPath: stampRootTarball,
        version: targetVersion,
        optionalDependencies: buildOptionalDependenciesMap(targetVersion, NATIVE_PLATFORMS),
        env: sourceEnv,
      });
    }

    const manifest = {
      schema: 'pdd.native-packages.v1',
      version: targetVersion,
      packages: manifestEntries.map(({ tarballPath: _unused, ...rest }) => rest),
      githubReleaseDir: 'github-release',
      rootTarballStamped: Boolean(stampedRoot),
    };
    const manifestPath = join(outResolved, 'native-manifest.json');
    writeFileSync(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`);

    return {
      version: targetVersion,
      manifestPath,
      manifest,
      packages: manifestEntries,
      githubReleaseDir: ghReleaseOut,
      stampedRoot,
    };
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
}

function parseCliArgs(argv) {
  const opts = {
    root: DEFAULT_ROOT,
    nativeDir: null,
    outDir: null,
    version: null,
    platforms: null,
    stampRootTarball: null,
    help: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '-h' || arg === '--help') opts.help = true;
    else if (arg === '--root') opts.root = resolve(argv[++i] ?? '.');
    else if (arg.startsWith('--root=')) opts.root = resolve(arg.slice('--root='.length));
    else if (arg === '--native-dir') opts.nativeDir = argv[++i] ?? '';
    else if (arg.startsWith('--native-dir=')) opts.nativeDir = arg.slice('--native-dir='.length);
    else if (arg === '--out-dir') opts.outDir = argv[++i] ?? '';
    else if (arg.startsWith('--out-dir=')) opts.outDir = arg.slice('--out-dir='.length);
    else if (arg === '--version') opts.version = argv[++i] ?? '';
    else if (arg.startsWith('--version=')) opts.version = arg.slice('--version='.length);
    else if (arg === '--platforms') opts.platforms = argv[++i] ?? '';
    else if (arg.startsWith('--platforms=')) opts.platforms = arg.slice('--platforms='.length);
    else if (arg === '--stamp-root-tarball') opts.stampRootTarball = argv[++i] ?? '';
    else if (arg.startsWith('--stamp-root-tarball=')) opts.stampRootTarball = arg.slice('--stamp-root-tarball='.length);
    else throw new Error(`Unknown argument: ${arg}`);
  }
  return opts;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const opts = parseCliArgs(process.argv.slice(2));
    if (opts.help) {
      console.log(
        [
          'Usage: node scripts/stage-native-packages.mjs --native-dir <dir> --out-dir <dir> [options]',
          '',
          'Options:',
          '  --native-dir <dir>            Directory containing per-platform native binaries',
          '  --out-dir <dir>               Output directory (writes npm-platform/, github-release/, native-manifest.json)',
          '  --stamp-root-tarball <path>   Inject exact optionalDependencies into packed @promptdriven/pdd tarball',
          '  --platforms <csv>             Optional comma-separated subset of platforms (default: all 5)',
          '  --version <semver>            Override version (default: package.json version)',
          '  --root <dir>                  Repository root (default: repo root)',
        ].join('\n'),
      );
      process.exit(0);
    }
    const res = stageNativePackages(opts);
    console.log(
      `Staged ${res.packages.length} native npm platform package(s) and GitHub Release binaries for v${res.version} in ${resolve(opts.outDir)} (${res.packages.map(p => basename(p.tarball)).join(', ')}).`,
    );
  } catch (err) {
    console.error(err?.message || String(err));
    process.exit(1);
  }
}
