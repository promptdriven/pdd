import './helpers/test-home.mjs';
import './helpers/test-net-guard.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import http from 'node:http';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  applyRuntimeClientUpdate,
  compareSemver,
  discoverRuntimeClientPackage,
  formatDesiredSpec,
  normalizeRegistryUrl,
  parseSyncArgs,
  parseVersionSpec,
  runCli,
  runSeamContractSmoke,
  scrubSubprocessEnv,
  selectCompatibleRelease,
  verifyLockfileIntegrity,
  versionSatisfiesSpec,
} from '../scripts/sync-runtime-client.mjs';

const REPO_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const FAKE_PKG = discoverRuntimeClientPackage(REPO_ROOT).packageName;
const SHA_200 = 'sha512-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA==';
const SHA_201 = 'sha512-BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB==';
const SHA_123 = 'sha512-CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC==';
const SHA_300 = 'sha512-DDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDD==';

function makeFixtureRepo(t, { spec = '^2.0.0', lockedVersion = '2.0.0', integrity = SHA_200, registry = 'https://registry.npmjs.org' } = {}) {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-sync-rc-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  writeFileSync(
    join(dir, 'package.json'),
    `${JSON.stringify({
      name: '@promptdriven/pdd',
      version: '0.1.57',
      type: 'module',
      dependencies: { [FAKE_PKG]: spec },
    }, null, 2)}\n`,
  );
  if (lockedVersion !== null) {
    writeFileSync(
      join(dir, 'package-lock.json'),
      `${JSON.stringify({
        name: '@promptdriven/pdd',
        version: '0.1.57',
        lockfileVersion: 3,
        packages: {
          '': { name: '@promptdriven/pdd', version: '0.1.57', dependencies: { [FAKE_PKG]: spec } },
          [`node_modules/${FAKE_PKG}`]: {
            version: lockedVersion,
            resolved: `${registry}/${FAKE_PKG}/-/runtime-client-${lockedVersion}.tgz`,
            integrity,
          },
        },
      }, null, 2)}\n`,
    );
  }
  return dir;
}

function makePackument(registry = 'https://registry.npmjs.org') {
  return {
    name: FAKE_PKG,
    'dist-tags': { latest: '2.0.1' },
    versions: {
      '1.2.2': { dist: { tarball: `${registry}/${FAKE_PKG}/-/runtime-client-1.2.2.tgz`, integrity: SHA_123 } },
      '1.2.3': { dist: { tarball: `${registry}/${FAKE_PKG}/-/runtime-client-1.2.3.tgz`, integrity: SHA_123 } },
      '2.0.0': { dist: { tarball: `${registry}/${FAKE_PKG}/-/runtime-client-2.0.0.tgz`, integrity: SHA_200 } },
      '2.0.1-alpha.1': { dist: { tarball: `${registry}/${FAKE_PKG}/-/runtime-client-2.0.1-alpha.1.tgz`, integrity: SHA_201 } },
      '2.0.1': { dist: { tarball: `${registry}/${FAKE_PKG}/-/runtime-client-2.0.1.tgz`, integrity: SHA_201 } },
      '2.0.2': { dist: { tarball: 'https://evil.example/runtime-client-2.0.2.tgz', integrity: SHA_201 } },
      '2.0.3': { dist: { tarball: `${registry}/${FAKE_PKG}/-/runtime-client-2.0.3.tgz`, integrity: 'md5-insecure' } },
      '3.0.0': { dist: { tarball: `${registry}/${FAKE_PKG}/-/runtime-client-3.0.0.tgz`, integrity: SHA_300 } },
    },
    time: {
      '1.2.3': '2026-12-01T07:48:29.385Z',
      '2.0.0': '2026-12-01T10:01:52.480Z',
      '2.0.1': '2026-12-01T21:00:00.000Z',
      '3.0.0': '2026-12-02T00:00:00.000Z',
    },
  };
}

function captureStream() {
  return {
    text: '',
    write(chunk) {
      this.text += String(chunk);
      return true;
    },
  };
}

test('parseVersionSpec, versionSatisfiesSpec, formatDesiredSpec, and normalizeRegistryUrl enforce strict bounds', () => {
  assert.deepEqual(parseVersionSpec('2.0.0'), { kind: 'exact', raw: '2.0.0', floor: '2.0.0', major: 2, minor: 0, patch: 0 });
  assert.deepEqual(parseVersionSpec('^2.0.1'), { kind: 'caret', raw: '^2.0.1', floor: '2.0.1', major: 2, minor: 0, patch: 1 });
  for (const invalid of ['*', 'latest', '>=2.0.0', '~2.0.0', '^0.1.0', '^2.0.0-alpha.1', 'github:promptdriven/runtime-client', '']) {
    assert.equal(parseVersionSpec(invalid), null, `expected invalid spec ${JSON.stringify(invalid)}`);
  }

  assert.equal(versionSatisfiesSpec('2.0.1', '^2.0.0'), true);
  assert.equal(versionSatisfiesSpec('2.0.0', '^2.0.1'), false);
  assert.equal(versionSatisfiesSpec('3.0.0', '^2.0.0'), false);
  assert.equal(versionSatisfiesSpec('2.0.1-alpha.1', '^2.0.0'), false);
  assert.equal(versionSatisfiesSpec('2.0.0', '2.0.0'), true);
  assert.equal(versionSatisfiesSpec('2.0.1', '2.0.0'), false);

  assert.equal(compareSemver('1.10.0', '1.2.3'), 1);
  assert.equal(formatDesiredSpec('2.0.1', 'caret'), '^2.0.1');
  assert.equal(formatDesiredSpec('2.0.1', 'exact'), '2.0.1');
  assert.throws(() => formatDesiredSpec('0.9.0', 'caret'), /major >= 1/);

  assert.equal(normalizeRegistryUrl('https://registry.npmjs.org/'), 'https://registry.npmjs.org');
  assert.equal(normalizeRegistryUrl('http://127.0.0.1:4873/'), 'http://127.0.0.1:4873');
  assert.throws(() => normalizeRegistryUrl('http://registry.npmjs.org'), /Refusing non-HTTPS/);
  assert.throws(() => normalizeRegistryUrl('https://registry.npmjs.org\nfoo'), /Invalid npm registry URL/);
});

test('selectCompatibleRelease stays strictly on current major, skips bad origins/integrity/prereleases, and flags pending major', () => {
  const metadata = makePackument();

  // On v2.x (^2.0.0 locked 2.0.0): picks 2.0.1, rejects 2.0.2 (foreign origin), 2.0.3 (md5), 2.0.1-alpha.1, and 3.0.0 (major).
  const planV2 = selectCompatibleRelease({ metadata, currentSpec: '^2.0.0', lockedVersion: '2.0.0', range: 'caret' });
  assert.equal(planV2.status, 'update-available');
  assert.equal(planV2.needsUpdate, true);
  assert.equal(planV2.targetVersion, '2.0.1');
  assert.equal(planV2.desiredSpec, '^2.0.1');
  assert.equal(planV2.integrity, SHA_201);
  assert.equal(planV2.latestOverall, '3.0.0');
  assert.equal(planV2.majorUpdateAvailable, true);

  // Already on ^2.0.1 locked 2.0.1: no update, reports major-update-pending for 3.0.0.
  const upToDateV2 = selectCompatibleRelease({ metadata, currentSpec: '^2.0.1', lockedVersion: '2.0.1', range: 'caret' });
  assert.equal(upToDateV2.needsUpdate, false);
  assert.equal(upToDateV2.status, 'major-update-pending');
  assert.equal(upToDateV2.majorUpdateAvailable, true);

  // On v1.x exact pin 1.2.2: picks 1.2.3 (same major), flags 3.0.0 as pending major.
  const planV1 = selectCompatibleRelease({ metadata, currentSpec: '1.2.2', lockedVersion: '1.2.2', range: 'caret' });
  assert.equal(planV1.needsUpdate, true);
  assert.equal(planV1.targetVersion, '1.2.3');
  assert.equal(planV1.desiredSpec, '^1.2.3');
  assert.equal(planV1.majorUpdateAvailable, true);

  // Exact pin 2.0.1 -> caret ^2.0.1 triggers spec-sync-available.
  const caretSync = selectCompatibleRelease({ metadata, currentSpec: '2.0.1', lockedVersion: '2.0.1', range: 'caret' });
  assert.equal(caretSync.needsUpdate, true);
  assert.equal(caretSync.status, 'spec-sync-available');
  assert.equal(caretSync.desiredSpec, '^2.0.1');

  // Explicit cross-major target refuses without --allow-major and succeeds with --allow-major.
  assert.throws(
    () => selectCompatibleRelease({ metadata, currentSpec: '^2.0.0', lockedVersion: '2.0.0', targetVersion: '3.0.0' }),
    /Refusing cross-major jump/,
  );
  const explicitMajor = selectCompatibleRelease({
    metadata,
    currentSpec: '^2.0.0',
    lockedVersion: '2.0.0',
    targetVersion: '3.0.0',
    allowMajor: true,
  });
  assert.equal(explicitMajor.targetVersion, '3.0.0');
  assert.equal(explicitMajor.desiredSpec, '^3.0.0');
});

test('applyRuntimeClientUpdate updates package.json & lockfile with scrubbed env and rolls back on integrity mismatch', t => {
  const dir = makeFixtureRepo(t, { spec: '2.0.0', lockedVersion: '2.0.0', integrity: SHA_200 });
  let seenEnv = null;
  let seenArgs = null;

  const applied = applyRuntimeClientUpdate({
    root: dir,
    packageName: FAKE_PKG,
    targetVersion: '2.0.1',
    desiredSpec: '^2.0.1',
    expectedIntegrity: SHA_201,
    install: false,
    env: { ...process.env, NPM_TOKEN: 'secret-npm', GH_TOKEN: 'secret-gh', npm_config_registry: 'https://override.test' },
    runCommand: (cmd, args, opts) => {
      assert.equal(cmd, 'npm');
      seenArgs = args;
      seenEnv = opts.env;
      writeFileSync(
        join(dir, 'package-lock.json'),
        `${JSON.stringify({
          name: '@promptdriven/pdd',
          version: '0.1.57',
          lockfileVersion: 3,
          packages: {
            '': { name: '@promptdriven/pdd', version: '0.1.57', dependencies: { [FAKE_PKG]: '^2.0.1' } },
            [`node_modules/${FAKE_PKG}`]: {
              version: '2.0.1',
              resolved: `https://registry.npmjs.org/${FAKE_PKG}/-/runtime-client-2.0.1.tgz`,
              integrity: SHA_201,
            },
          },
        }, null, 2)}\n`,
      );
      return { status: 0, stdout: '', stderr: '' };
    },
  });

  assert.equal(applied.ok, true);
  assert.equal(applied.desiredSpec, '^2.0.1');
  assert.equal(applied.targetVersion, '2.0.1');
  assert.ok(seenArgs.includes('--ignore-scripts'));
  assert.ok(seenArgs.includes('--package-lock-only'));
  assert.equal(seenEnv.NPM_TOKEN, undefined);
  assert.equal(seenEnv.GH_TOKEN, undefined);
  assert.equal(seenEnv.npm_config_registry, undefined);
  assert.equal(JSON.parse(readFileSync(join(dir, 'package.json'), 'utf8')).dependencies[FAKE_PKG], '^2.0.1');

  // Integrity mismatch must fail closed AND restore original package.json & package-lock.json atomically.
  const badDir = makeFixtureRepo(t, { spec: '2.0.0', lockedVersion: '2.0.0', integrity: SHA_200 });
  const beforePkg = readFileSync(join(badDir, 'package.json'), 'utf8');
  const beforeLock = readFileSync(join(badDir, 'package-lock.json'), 'utf8');
  assert.throws(
    () => applyRuntimeClientUpdate({
      root: badDir,
      packageName: FAKE_PKG,
      targetVersion: '2.0.1',
      desiredSpec: '^2.0.1',
      expectedIntegrity: SHA_201,
      runCommand: () => {
        writeFileSync(
          join(badDir, 'package-lock.json'),
          `${JSON.stringify({
            lockfileVersion: 3,
            packages: {
              '': { dependencies: { [FAKE_PKG]: '^2.0.1' } },
              [`node_modules/${FAKE_PKG}`]: {
                version: '2.0.1',
                resolved: `https://registry.npmjs.org/${FAKE_PKG}/-/runtime-client-2.0.1.tgz`,
                integrity: SHA_200, // wrong hash!
              },
            },
          }, null, 2)}\n`,
        );
        return { status: 0, stdout: '', stderr: '' };
      },
    }),
    /Lockfile integrity verification failed/,
  );
  assert.equal(readFileSync(join(badDir, 'package.json'), 'utf8'), beforePkg);
  assert.equal(readFileSync(join(badDir, 'package-lock.json'), 'utf8'), beforeLock);
});

test('runCli --check --json works end-to-end against loopback npm registry and discovers real repo metadata', async t => {
  const discoveredReal = discoverRuntimeClientPackage(REPO_ROOT);
  assert.equal(discoveredReal.packageName, FAKE_PKG);
  assert.ok(discoveredReal.spec);
  assert.ok(discoveredReal.lockedVersion);

  const server = http.createServer((req, res) => {
    const origin = `http://127.0.0.1:${server.address().port}`;
    if (req.url === `/${encodeURIComponent(FAKE_PKG)}`) {
      res.writeHead(200, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify(makePackument(origin)));
      return;
    }
    res.writeHead(404);
    res.end('{}');
  });
  await new Promise(ok => server.listen(0, '127.0.0.1', ok));
  t.after(() => new Promise(ok => server.close(ok)));

  const registry = `http://127.0.0.1:${server.address().port}`;
  const dir = makeFixtureRepo(t, { spec: '^2.0.0', lockedVersion: '2.0.0', integrity: SHA_200, registry });
  const stdout = captureStream();
  const stderr = captureStream();
  const code = await runCli(['--check', '--json', '--root', dir, '--registry', registry], { stdout, stderr });
  assert.equal(code, 0, stderr.text);
  const parsed = JSON.parse(stdout.text);
  assert.equal(parsed.mode, 'check');
  assert.equal(parsed.packageName, FAKE_PKG);
  assert.equal(parsed.needsUpdate, true);
  assert.equal(parsed.targetVersion, '2.0.1');
  assert.equal(parsed.desiredSpec, '^2.0.1');
  assert.equal(parsed.majorUpdateAvailable, true);
  assert.equal(parsed.latestOverall, '3.0.0');

  // Invalid CLI combinations fail closed with exitCode 2.
  assert.throws(() => parseSyncArgs(['--check', '--apply']), err => err.exitCode === 2);
  assert.throws(() => parseSyncArgs(['--install']), err => err.exitCode === 2);
  assert.throws(() => parseSyncArgs(['--full']), err => err.exitCode === 2);
  assert.throws(() => parseSyncArgs(['--range', 'tilde']), err => err.exitCode === 2);

  // Verify lockfile verifier catches missing sha512 and foreign origin.
  const badLock = verifyLockfileIntegrity({
    root: dir,
    packageName: FAKE_PKG,
    expectedSpec: '^2.0.0',
    expectedVersion: '2.0.0',
    expectedIntegrity: SHA_201,
    npmRegistry: registry,
  });
  assert.equal(badLock.ok, false);
  assert.ok(badLock.problems.some(p => p.includes('does not match registry integrity')));

  // Verify smoke runner executes check:arch, fast core seam surface, and contract tests with scrubbed env.
  const smokeCalls = [];
  const smokeRes = runSeamContractSmoke({
    root: REPO_ROOT,
    env: { ...process.env, NPM_TOKEN: 'leaked-token' },
    runCommand: (cmd, args, opts) => {
      smokeCalls.push({ cmd, args, hasToken: opts.env.NPM_TOKEN !== undefined });
      return { status: 0, stdout: 'ok', stderr: '' };
    },
  });
  assert.equal(smokeRes.ok, true);
  assert.equal(smokeCalls.length, 3);
  assert.equal(smokeCalls[0].cmd, 'npm');
  assert.deepEqual(smokeCalls[0].args, ['run', 'check:arch']);
  assert.equal(smokeCalls[0].hasToken, false);
  assert.ok(smokeCalls[1].args.includes('test/runtime-seam.test.mjs'));
  assert.ok(smokeCalls[1].args.includes('--test-skip-pattern=SEAM26'));
  assert.ok(smokeCalls[2].args.includes('test/runtime-client-upgrade-3594.test.mjs'));
  assert.equal(scrubSubprocessEnv({ NPM_TOKEN: 'a', PATH: '/bin' }).NPM_TOKEN, undefined);
});

test('.github/workflows/sync-runtime-client.yml enforces same-major safe automation, pre-PR verification, and never auto-merges', () => {
  const wfPath = join(REPO_ROOT, '.github/workflows/sync-runtime-client.yml');
  const text = readFileSync(wfPath, 'utf8');
  assert.match(text, /cron:\s*'\*\/30 \* \* \* \*'/);
  assert.match(text, /repository_dispatch:\s*[\r\n]+[\s\S]*runtime-client-published/);
  assert.match(text, /workflow_dispatch:/);
  assert.match(text, /persist-credentials:\s*false/);
  assert.match(text, /scripts\/sync-runtime-client\.mjs --check/);
  assert.match(text, /scripts\/sync-runtime-client\.mjs --apply --install/);
  assert.match(text, /scripts\/sync-runtime-client\.mjs --smoke/);
  assert.match(text, /run:\s*npm test/);
  assert.match(text, /gh pr create/);
  assert.doesNotMatch(text, /gh pr merge|--auto\b|git push[^\n]*--force|git push[^\n]* -f\b/);
});
