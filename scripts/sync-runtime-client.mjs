#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import { existsSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

const DEFAULT_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
export const DEFAULT_NPM_REGISTRY = 'https://registry.npmjs.org';
const DEFAULT_FETCH_TIMEOUT_MS = 15_000;
const EXACT_STABLE_RE = /^(\d+)\.(\d+)\.(\d+)$/;
const EXACT_SEMVER_RE = /^(\d+)\.(\d+)\.(\d+)(?:-([0-9A-Za-z.-]+))?(?:\+[0-9A-Za-z.-]+)?$/;
const CARET_STABLE_RE = /^\^([1-9]\d*)\.(\d+)\.(\d+)$/;
const SHA512_SRI_RE = /^sha512-[A-Za-z0-9+/]+=*$/;

function hasControlChar(text) {
  for (let i = 0; i < text.length; i++) {
    const code = text.charCodeAt(i);
    if (code <= 0x1f || code === 0x7f) return true;
  }
  return false;
}

const SCRUB_ENV_KEYS = [
  'NPM_TOKEN',
  'NODE_AUTH_TOKEN',
  'PYPI_API_TOKEN',
  'TWINE_PASSWORD',
  'TWINE_USERNAME',
  'GH_TOKEN',
  'GITHUB_TOKEN',
  'npm_config_userconfig',
  'npm_config_globalconfig',
  'npm_config_registry',
  'npm_config_dry_run',
  'npm_config_tag',
];

export const SEAM_CORE_TEST = 'test/runtime-seam.test.mjs';
export const SEAM_SMOKE_TESTS = Object.freeze([
  'test/runtime-client-113.test.mjs',
  'test/runtime-client-upgrade-3594.test.mjs',
  'test/emit-v1-write-and-adaptive-poll.test.mjs',
  'test/publish-release.test.mjs',
  'test/p0-alpha-bugs.test.mjs',
  'test/sync-runtime-client.test.mjs',
]);

const USAGE = `Usage: node scripts/sync-runtime-client.mjs [options]

Check, apply, and contract-smoke-test compatible same-major updates for the
runtime-client dependency declared in package.json.

Options:
  --check             Check npm registry for compatible updates (default mode)
  --apply             Update package.json and package-lock.json to target version
  --install           Also install updated dependency into node_modules (with --apply)
  --smoke             Run architecture checks and fast runtime-seam contract smoke tests
  --full              Include exhaustive SEAM26 option-probe during --smoke (slower)
  --version <X.Y.Z>   Explicit target version (must stay on current major unless --allow-major)
  --allow-major       Allow upgrading across a semver major boundary (off by default)
  --range <mode>      Dependency range strategy: "caret" (^X.Y.Z, default) or "exact" (X.Y.Z)
  --registry <url>    npm registry base URL (default: ${DEFAULT_NPM_REGISTRY})
  --root <dir>        Repository root directory (default: current repo)
  --json              Emit machine-readable JSON output
  -h, --help          Show this help text`;

export function parseSemver(raw) {
  const match = EXACT_SEMVER_RE.exec(String(raw ?? '').trim());
  if (!match) return null;
  return {
    major: Number(match[1]),
    minor: Number(match[2]),
    patch: Number(match[3]),
    prerelease: match[4] ? match[4].split('.') : [],
  };
}

export function compareSemver(leftRaw, rightRaw) {
  const left = parseSemver(leftRaw);
  const right = parseSemver(rightRaw);
  if (!left || !right) return null;
  for (const field of ['major', 'minor', 'patch']) {
    if (left[field] !== right[field]) return left[field] < right[field] ? -1 : 1;
  }
  if (left.prerelease.length === 0 && right.prerelease.length === 0) return 0;
  if (left.prerelease.length === 0) return 1;
  if (right.prerelease.length === 0) return -1;
  const len = Math.max(left.prerelease.length, right.prerelease.length);
  for (let i = 0; i < len; i++) {
    const a = left.prerelease[i];
    const b = right.prerelease[i];
    if (a === undefined) return -1;
    if (b === undefined) return 1;
    if (a === b) continue;
    const aNum = /^\d+$/.test(a);
    const bNum = /^\d+$/.test(b);
    if (aNum && bNum) return Number(a) < Number(b) ? -1 : 1;
    if (aNum !== bNum) return aNum ? -1 : 1;
    return a < b ? -1 : 1;
  }
  return 0;
}

/** Parse supported runtime-client specs: exact X.Y.Z or same-major caret ^X.Y.Z (major >= 1). */
export function parseVersionSpec(raw) {
  if (typeof raw !== 'string') return null;
  const trimmed = raw.trim();
  const caret = CARET_STABLE_RE.exec(trimmed);
  if (caret) {
    const major = Number(caret[1]);
    const minor = Number(caret[2]);
    const patch = Number(caret[3]);
    return {
      kind: 'caret',
      raw: trimmed,
      floor: `${major}.${minor}.${patch}`,
      major,
      minor,
      patch,
    };
  }
  const exact = EXACT_STABLE_RE.exec(trimmed);
  if (exact) {
    const major = Number(exact[1]);
    const minor = Number(exact[2]);
    const patch = Number(exact[3]);
    return {
      kind: 'exact',
      raw: trimmed,
      floor: `${major}.${minor}.${patch}`,
      major,
      minor,
      patch,
    };
  }
  return null;
}

export function versionSatisfiesSpec(version, spec) {
  const parsedSpec = typeof spec === 'string' ? parseVersionSpec(spec) : spec;
  const parsedVer = parseSemver(version);
  if (!parsedSpec || !parsedVer || parsedVer.prerelease.length > 0) return false;
  if (parsedSpec.kind === 'exact') return version === parsedSpec.floor;
  return parsedVer.major === parsedSpec.major && compareSemver(version, parsedSpec.floor) >= 0;
}

export function formatDesiredSpec(version, range = 'caret') {
  const parsed = EXACT_STABLE_RE.exec(String(version ?? '').trim());
  if (!parsed) throw new Error(`Target version "${version}" must be a stable X.Y.Z semver.`);
  if (range === 'exact') return version.trim();
  if (range === 'caret') {
    if (Number(parsed[1]) < 1) {
      throw new Error(`Caret range requires major >= 1 (got "${version}"). Use --range exact for 0.x versions.`);
    }
    return `^${version.trim()}`;
  }
  throw new Error(`Invalid --range mode "${range}". Expected "caret" or "exact".`);
}

export function normalizeRegistryUrl(raw = DEFAULT_NPM_REGISTRY) {
  const text = String(raw ?? '').trim();
  if (!text || hasControlChar(text)) {
    throw new Error(`Invalid npm registry URL: "${raw}"`);
  }
  let parsed;
  try {
    parsed = new URL(text);
  } catch {
    throw new Error(`Invalid npm registry URL: "${raw}"`);
  }
  const isLoopback = ['127.0.0.1', 'localhost', '[::1]', '::1'].includes(parsed.hostname.toLowerCase());
  if (parsed.protocol !== 'https:' && !(parsed.protocol === 'http:' && isLoopback)) {
    throw new Error(`Refusing non-HTTPS npm registry URL "${text}" (only HTTPS or loopback HTTP is allowed).`);
  }
  return parsed.href.replace(/\/+$/, '');
}

export function scrubSubprocessEnv(env = process.env) {
  const clean = { ...env };
  const drop = new Set(SCRUB_ENV_KEYS.map(k => k.toLowerCase()));
  for (const key of Object.keys(clean)) {
    if (drop.has(key.toLowerCase())) delete clean[key];
  }
  return clean;
}

// src/ keeps runtime-client as a dev dependency; older manifests list it under dependencies.
function runtimeClientSection(pkg) {
  return Object.keys(pkg.devDependencies ?? {}).some(name => name.endsWith('/runtime-client')) ? 'devDependencies' : 'dependencies';
}

export function discoverRuntimeClientPackage(root = DEFAULT_ROOT) {
  const pkgPath = join(root, 'package.json');
  const pkg = JSON.parse(readFileSync(pkgPath, 'utf8'));
  const section = runtimeClientSection(pkg);
  const packageName = Object.keys(pkg[section] ?? {}).find(name => name.endsWith('/runtime-client')) ?? null;
  if (!packageName) {
    throw new Error(`Could not find a */runtime-client dependency in ${pkgPath}.`);
  }
  const rawSpec = pkg[section][packageName];
  const spec = parseVersionSpec(rawSpec);
  if (!spec) {
    throw new Error(`Unsupported version spec ${JSON.stringify(rawSpec)} for ${packageName} in ${pkgPath}. Expected X.Y.Z or ^X.Y.Z.`);
  }
  const lockPath = join(root, 'package-lock.json');
  let lockedVersion = null;
  let lockedIntegrity = null;
  let lockedResolved = null;
  if (existsSync(lockPath)) {
    const lock = JSON.parse(readFileSync(lockPath, 'utf8'));
    const entry = lock?.packages?.[`node_modules/${packageName}`];
    if (entry && typeof entry.version === 'string') {
      lockedVersion = entry.version;
      lockedIntegrity = typeof entry.integrity === 'string' ? entry.integrity : null;
      lockedResolved = typeof entry.resolved === 'string' ? entry.resolved : null;
    }
  }
  return { packageName, spec, lockedVersion, lockedIntegrity, lockedResolved };
}

export async function fetchRegistryMetadata({
  packageName,
  npmRegistry = DEFAULT_NPM_REGISTRY,
  fetchImpl = globalThis.fetch,
  timeoutMs = DEFAULT_FETCH_TIMEOUT_MS,
} = {}) {
  const baseUrl = normalizeRegistryUrl(npmRegistry);
  const url = `${baseUrl}/${encodeURIComponent(packageName)}`;
  const res = await fetchImpl(url, {
    headers: { Accept: 'application/json', 'User-Agent': 'pdd-runtime-client-sync' },
    signal: AbortSignal.timeout(timeoutMs),
  });
  if (!res || res.ok === false) {
    throw new Error(`npm registry request failed for ${packageName} at ${url} (HTTP ${res?.status ?? 'unknown'}).`);
  }
  const data = await res.json();
  if (!data || typeof data !== 'object' || typeof data.versions !== 'object') {
    throw new Error(`Unexpected npm registry metadata payload for ${packageName}.`);
  }
  return data;
}

export function selectCompatibleRelease({
  metadata,
  currentSpec,
  lockedVersion = null,
  range = 'caret',
  allowMajor = false,
  targetVersion = null,
  npmRegistry = DEFAULT_NPM_REGISTRY,
} = {}) {
  const parsedCurrent = typeof currentSpec === 'string' ? parseVersionSpec(currentSpec) : currentSpec;
  if (!parsedCurrent) {
    throw new Error(`Invalid current version spec: ${JSON.stringify(currentSpec)}`);
  }
  const registryBase = normalizeRegistryUrl(npmRegistry);
  const registryOrigin = new URL(registryBase).origin;
  const effectiveCurrent = lockedVersion && parseSemver(lockedVersion) ? lockedVersion : parsedCurrent.floor;

  const validReleases = [];
  for (const [ver, info] of Object.entries(metadata?.versions ?? {})) {
    if (!EXACT_STABLE_RE.test(ver)) continue;
    const tarball = info?.dist?.tarball;
    const integrity = info?.dist?.integrity;
    if (typeof tarball !== 'string' || typeof integrity !== 'string') continue;
    if (!SHA512_SRI_RE.test(integrity)) continue;
    let tarballUrl;
    try {
      tarballUrl = new URL(tarball);
    } catch {
      continue;
    }
    if (tarballUrl.origin !== registryOrigin) continue;
    validReleases.push({
      version: ver,
      parsed: parseSemver(ver),
      tarball: tarballUrl.href,
      integrity,
      publishedAt: metadata?.time?.[ver] ?? null,
    });
  }

  if (validReleases.length === 0) {
    throw new Error(`No verified stable releases with sha512 integrity found on ${registryBase}.`);
  }
  validReleases.sort((a, b) => compareSemver(a.version, b.version));

  const latestOverall = validReleases.at(-1);
  const sameMajor = validReleases.filter(item => item.parsed.major === parsedCurrent.major);
  const latestCompatible = sameMajor.at(-1) ?? null;

  let chosen = null;
  if (targetVersion) {
    const requested = String(targetVersion).trim();
    if (!EXACT_STABLE_RE.test(requested)) {
      throw new Error(`Explicit --version "${targetVersion}" must be a stable X.Y.Z semver.`);
    }
    const found = validReleases.find(item => item.version === requested);
    if (!found) {
      throw new Error(`Target version ${requested} was not found with valid sha512 integrity on ${registryBase}.`);
    }
    if (!allowMajor && found.parsed.major !== parsedCurrent.major) {
      throw new Error(
        `Refusing cross-major jump ${effectiveCurrent} -> ${requested} without --allow-major (current major line is v${parsedCurrent.major}.x).`,
      );
    }
    chosen = found;
  } else {
    chosen = allowMajor ? latestOverall : latestCompatible;
  }

  if (!chosen) {
    throw new Error(`No compatible stable release found for major line v${parsedCurrent.major}.x on ${registryBase}.`);
  }

  const desiredSpec = formatDesiredSpec(chosen.version, range);
  const versionCmp = compareSemver(chosen.version, effectiveCurrent);
  const lockMissingOrMismatched = !lockedVersion || lockedVersion !== chosen.version;
  const specDiffers = parsedCurrent.raw !== desiredSpec;
  const needsUpdate = (versionCmp > 0) || (versionCmp === 0 && (specDiffers || lockMissingOrMismatched));
  const majorUpdateAvailable = latestOverall.parsed.major > parsedCurrent.major;

  let status = 'up-to-date';
  if (needsUpdate) {
    status = versionCmp > 0 ? 'update-available' : 'spec-sync-available';
  } else if (majorUpdateAvailable) {
    status = 'major-update-pending';
  }

  return {
    status,
    needsUpdate,
    currentSpec: parsedCurrent.raw,
    currentMajor: parsedCurrent.major,
    currentLocked: lockedVersion,
    effectiveCurrent,
    targetVersion: chosen.version,
    desiredSpec,
    tarball: chosen.tarball,
    integrity: chosen.integrity,
    publishedAt: chosen.publishedAt,
    latestCompatible: latestCompatible?.version ?? null,
    latestOverall: latestOverall.version,
    majorUpdateAvailable,
    allowMajor,
    range,
  };
}

export function verifyLockfileIntegrity({
  root = DEFAULT_ROOT,
  packageName,
  expectedSpec,
  expectedVersion,
  expectedIntegrity = null,
  npmRegistry = DEFAULT_NPM_REGISTRY,
} = {}) {
  const pkgPath = join(root, 'package.json');
  const lockPath = join(root, 'package-lock.json');
  const pkg = JSON.parse(readFileSync(pkgPath, 'utf8'));
  const section = runtimeClientSection(pkg);
  const actualSpec = pkg[section]?.[packageName];
  const problems = [];

  if (actualSpec !== expectedSpec) {
    problems.push(`package.json ${section}["${packageName}"] is ${JSON.stringify(actualSpec)}, expected ${JSON.stringify(expectedSpec)}.`);
  }
  const parsedSpec = parseVersionSpec(actualSpec);
  if (!parsedSpec || !versionSatisfiesSpec(expectedVersion, parsedSpec)) {
    problems.push(`Expected version ${expectedVersion} does not satisfy spec ${JSON.stringify(actualSpec)}.`);
  }

  if (!existsSync(lockPath)) {
    problems.push(`Missing ${lockPath}.`);
    return { ok: false, problems };
  }

  const lock = JSON.parse(readFileSync(lockPath, 'utf8'));
  const rootDepSpec = lock?.packages?.['']?.[section]?.[packageName];
  if (rootDepSpec !== expectedSpec) {
    problems.push(`package-lock.json root dependency is ${JSON.stringify(rootDepSpec)}, expected ${JSON.stringify(expectedSpec)}.`);
  }
  const entry = lock?.packages?.[`node_modules/${packageName}`];
  if (!entry || typeof entry !== 'object') {
    problems.push(`package-lock.json is missing packages["node_modules/${packageName}"].`);
    return { ok: false, problems };
  }
  if (entry.version !== expectedVersion) {
    problems.push(`package-lock.json version is ${JSON.stringify(entry.version)}, expected ${JSON.stringify(expectedVersion)}.`);
  }
  const registryOrigin = new URL(normalizeRegistryUrl(npmRegistry)).origin;
  let resolvedOk = false;
  try {
    resolvedOk = typeof entry.resolved === 'string' && new URL(entry.resolved).origin === registryOrigin;
  } catch {
    resolvedOk = false;
  }
  if (!resolvedOk) {
    problems.push(`package-lock.json resolved URL ${JSON.stringify(entry.resolved)} does not match ${registryOrigin}.`);
  }
  if (typeof entry.integrity !== 'string' || !SHA512_SRI_RE.test(entry.integrity)) {
    problems.push(`package-lock.json integrity ${JSON.stringify(entry.integrity)} is missing or not a valid sha512 SRI hash.`);
  } else if (expectedIntegrity && entry.integrity !== expectedIntegrity) {
    problems.push(`package-lock.json integrity ${entry.integrity} does not match registry integrity ${expectedIntegrity}.`);
  }

  return { ok: problems.length === 0, problems, locked: entry };
}

function defaultRunCommand(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, {
    cwd: opts.cwd,
    env: opts.env ?? process.env,
    encoding: 'utf8',
    stdio: opts.stdio ?? ['ignore', 'pipe', 'pipe'],
    maxBuffer: opts.maxBuffer ?? 32 * 1024 * 1024,
  });
  return {
    status: res.status ?? (res.error ? 1 : 0),
    stdout: res.stdout ?? '',
    stderr: res.stderr ?? '',
    error: res.error ?? null,
  };
}

export function applyRuntimeClientUpdate({
  root = DEFAULT_ROOT,
  packageName,
  targetVersion,
  desiredSpec,
  expectedIntegrity = null,
  install = false,
  npmRegistry = DEFAULT_NPM_REGISTRY,
  env = process.env,
  runCommand = defaultRunCommand,
} = {}) {
  const registryBase = normalizeRegistryUrl(npmRegistry);
  const pkgPath = join(root, 'package.json');
  const lockPath = join(root, 'package-lock.json');
  const origPkg = readFileSync(pkgPath, 'utf8');
  const origLock = existsSync(lockPath) ? readFileSync(lockPath, 'utf8') : null;

  const restore = () => {
    writeFileSync(pkgPath, origPkg);
    if (origLock !== null) writeFileSync(lockPath, origLock);
  };

  try {
    const pkg = JSON.parse(origPkg);
    const section = runtimeClientSection(pkg);
    pkg[section] = { ...pkg[section], [packageName]: desiredSpec };
    writeFileSync(pkgPath, `${JSON.stringify(pkg, null, 2)}\n`);

    const npmArgs = ['install', '--ignore-scripts', '--no-audit', '--no-fund', '--registry', registryBase];
    if (!install) npmArgs.push('--package-lock-only');

    const res = runCommand('npm', npmArgs, { cwd: root, env: scrubSubprocessEnv(env) });
    if (res.status !== 0) {
      throw new Error(`npm ${npmArgs.join(' ')} failed (exit ${res.status}): ${(res.stderr || res.stdout || '').trim()}`);
    }

    const check = verifyLockfileIntegrity({
      root,
      packageName,
      expectedSpec: desiredSpec,
      expectedVersion: targetVersion,
      expectedIntegrity,
      npmRegistry: registryBase,
    });
    if (!check.ok) {
      throw new Error(`Lockfile integrity verification failed:\n- ${check.problems.join('\n- ')}`);
    }

    return {
      ok: true,
      packageName,
      desiredSpec,
      targetVersion,
      integrity: check.locked.integrity,
      resolved: check.locked.resolved,
      installed: install,
    };
  } catch (error) {
    restore();
    throw error;
  }
}

export function runSeamContractSmoke({
  root = DEFAULT_ROOT,
  full = false,
  env = process.env,
  runCommand = defaultRunCommand,
} = {}) {
  const cleanEnv = scrubSubprocessEnv(env);
  const hasCoreSeam = existsSync(join(root, SEAM_CORE_TEST));
  const existingTests = SEAM_SMOKE_TESTS.filter(rel => existsSync(join(root, rel)));
  if (!hasCoreSeam && existingTests.length === 0) {
    throw new Error(`No seam smoke test files found under ${root}.`);
  }

  const steps = [
    { name: 'check:arch', cmd: 'npm', args: ['run', 'check:arch'] },
  ];
  if (hasCoreSeam) {
    const coreArgs = [
      '--import', './test/helpers/test-home.mjs',
      '--import', './test/helpers/test-net-guard.mjs',
      '--test',
    ];
    if (!full) coreArgs.push('--test-skip-pattern=SEAM26');
    coreArgs.push(SEAM_CORE_TEST);
    steps.push({ name: 'seam-core-surface', cmd: process.execPath, args: coreArgs });
  }
  if (existingTests.length > 0) {
    steps.push({
      name: 'seam-contract-tests',
      cmd: process.execPath,
      args: [
        '--import', './test/helpers/test-home.mjs',
        '--import', './test/helpers/test-net-guard.mjs',
        '--test',
        ...existingTests,
      ],
    });
  }

  const results = [];
  for (const step of steps) {
    const res = runCommand(step.cmd, step.args, { cwd: root, env: cleanEnv });
    results.push({
      name: step.name,
      ok: res.status === 0,
      status: res.status,
      stdout: res.stdout,
      stderr: res.stderr,
    });
    if (res.status !== 0) {
      return { ok: false, failedStep: step.name, steps: results };
    }
  }
  return { ok: true, failedStep: null, steps: results };
}

export function parseSyncArgs(argv) {
  let parsed;
  try {
    parsed = parseArgs({
      args: argv,
      strict: true,
      allowPositionals: false,
      options: {
        check: { type: 'boolean', default: false },
        apply: { type: 'boolean', default: false },
        install: { type: 'boolean', default: false },
        smoke: { type: 'boolean', default: false },
        full: { type: 'boolean', default: false },
        'allow-major': { type: 'boolean', default: false },
        json: { type: 'boolean', default: false },
        version: { type: 'string' },
        range: { type: 'string', default: 'caret' },
        registry: { type: 'string', default: DEFAULT_NPM_REGISTRY },
        root: { type: 'string' },
        help: { type: 'boolean', short: 'h', default: false },
      },
    });
  } catch (error) {
    throw Object.assign(new Error(error.message), { exitCode: 2 });
  }

  const v = parsed.values;
  if (v.range !== 'caret' && v.range !== 'exact') {
    throw Object.assign(new Error(`Invalid --range value "${v.range}". Expected "caret" or "exact".`), { exitCode: 2 });
  }
  if (v.install && !v.apply) {
    throw Object.assign(new Error('--install requires --apply.'), { exitCode: 2 });
  }
  if (v.full && !v.smoke) {
    throw Object.assign(new Error('--full requires --smoke.'), { exitCode: 2 });
  }
  if (v.check && v.apply) {
    throw Object.assign(new Error('Cannot combine --check and --apply.'), { exitCode: 2 });
  }
  const mode = v.apply ? 'apply' : (v.smoke && !v.check ? 'smoke' : 'check');
  return {
    mode,
    runSmoke: Boolean(v.smoke),
    fullSmoke: Boolean(v.full),
    install: Boolean(v.install),
    allowMajor: Boolean(v['allow-major']),
    json: Boolean(v.json),
    targetVersion: v.version ? v.version.trim() : null,
    range: v.range,
    npmRegistry: normalizeRegistryUrl(v.registry),
    root: v.root ? resolve(v.root) : DEFAULT_ROOT,
    help: Boolean(v.help),
  };
}

export async function runCli(argv, ports = {}) {
  const opts = parseSyncArgs(argv);
  const stdout = ports.stdout ?? process.stdout;
  const stderr = ports.stderr ?? process.stderr;
  if (opts.help) {
    stdout.write(`${USAGE}\n`);
    return 0;
  }

  if (opts.mode === 'smoke') {
    const smoke = runSeamContractSmoke({ root: opts.root, full: opts.fullSmoke, env: ports.env, runCommand: ports.runCommand });
    if (opts.json) {
      stdout.write(`${JSON.stringify({ mode: 'smoke', ok: smoke.ok, failedStep: smoke.failedStep, steps: smoke.steps.map(s => ({ name: s.name, ok: s.ok, status: s.status })) }, null, 2)}\n`);
    } else if (smoke.ok) {
      stdout.write(`Seam contract smoke passed (${smoke.steps.map(s => s.name).join(', ')}).\n`);
    } else {
      const fail = smoke.steps.find(s => !s.ok);
      stderr.write(`Seam contract smoke failed at ${smoke.failedStep} (exit ${fail?.status}):\n${fail?.stderr || fail?.stdout || ''}\n`);
    }
    return smoke.ok ? 0 : 1;
  }

  const discovered = discoverRuntimeClientPackage(opts.root);
  const metadata = await fetchRegistryMetadata({
    packageName: discovered.packageName,
    npmRegistry: opts.npmRegistry,
    fetchImpl: ports.fetchImpl,
  });
  const plan = selectCompatibleRelease({
    metadata,
    currentSpec: discovered.spec,
    lockedVersion: discovered.lockedVersion,
    range: opts.range,
    allowMajor: opts.allowMajor,
    targetVersion: opts.targetVersion,
    npmRegistry: opts.npmRegistry,
  });

  const payload = {
    mode: opts.mode,
    packageName: discovered.packageName,
    ...plan,
    applied: false,
    smoke: null,
  };

  if (opts.mode === 'apply' && plan.needsUpdate) {
    const applied = applyRuntimeClientUpdate({
      root: opts.root,
      packageName: discovered.packageName,
      targetVersion: plan.targetVersion,
      desiredSpec: plan.desiredSpec,
      expectedIntegrity: plan.integrity,
      install: opts.install,
      npmRegistry: opts.npmRegistry,
      env: ports.env,
      runCommand: ports.runCommand,
    });
    payload.applied = true;
    payload.integrity = applied.integrity;
    payload.resolved = applied.resolved;
  }

  if (opts.runSmoke) {
    const smoke = runSeamContractSmoke({ root: opts.root, full: opts.fullSmoke, env: ports.env, runCommand: ports.runCommand });
    payload.smoke = { ok: smoke.ok, failedStep: smoke.failedStep };
    if (!smoke.ok) {
      if (opts.json) stdout.write(`${JSON.stringify(payload, null, 2)}\n`);
      else stderr.write(`Seam contract smoke failed at ${smoke.failedStep}.\n`);
      return 1;
    }
  }

  if (opts.json) {
    stdout.write(`${JSON.stringify(payload, null, 2)}\n`);
  } else {
    const summary = plan.needsUpdate
      ? (payload.applied
        ? `Updated ${discovered.packageName}: ${plan.currentSpec} (locked ${plan.currentLocked ?? 'none'}) -> ${plan.desiredSpec} (locked ${plan.targetVersion})`
        : `Update available for ${discovered.packageName}: ${plan.currentSpec} (locked ${plan.currentLocked ?? 'none'}) -> ${plan.desiredSpec} (latest compatible ${plan.targetVersion})`)
      : `${discovered.packageName} is up to date on v${plan.currentMajor}.x (${plan.currentSpec}, locked ${plan.currentLocked ?? plan.effectiveCurrent}).`;
    stdout.write(`${summary}\n`);
    if (plan.majorUpdateAvailable && !opts.allowMajor) {
      stdout.write(`Note: newer major release ${plan.latestOverall} exists on npm (requires manual major migration PR).\n`);
    }
  }
  return 0;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  runCli(process.argv.slice(2))
    .then(code => process.exit(code))
    .catch(err => {
      process.stderr.write(`${err?.message || String(err)}\n`);
      process.exit(err?.exitCode ?? 1);
    });
}
