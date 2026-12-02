import './helpers/test-home.mjs';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { spawnSync } from 'node:child_process';
import { chmodSync, mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  detectPlatform,
  isShadowSafeCommand,
  normalizeShadowText,
  resolveNativeBinary,
  resolveShadowLogPath,
  runNativeOrJs,
} from '../src/shared/native-launcher.mjs';

const PDD_BIN = fileURLToPath(new URL('../bin/pdd.mjs', import.meta.url));
const PKG_VERSION = JSON.parse(readFileSync(new URL('../package.json', import.meta.url), 'utf8')).version;

test('detectPlatform covers all 5 release matrix targets', () => {
  assert.equal(detectPlatform('darwin', 'arm64')?.pkg, '@promptdriven/pdd-darwin-arm64');
  assert.equal(detectPlatform('darwin', 'x64')?.pkg, '@promptdriven/pdd-darwin-x64');
  assert.equal(detectPlatform('linux', 'x64')?.pkg, '@promptdriven/pdd-linux-x64');
  assert.equal(detectPlatform('linux', 'arm64')?.pkg, '@promptdriven/pdd-linux-arm64');
  assert.equal(detectPlatform('win32', 'x64')?.pkg, '@promptdriven/pdd-win32-x64');
  assert.equal(detectPlatform('win32', 'x64')?.ext, '.exe');
  assert.equal(detectPlatform('freebsd', 'x64'), null);
});

test('resolveNativeBinary prefers PDD_NATIVE_BIN then npm optional package then bundled bin/native', () => {
  const dir = mkdtempSync(path.join(tmpdir(), 'pdd-launcher-test-'));
  try {
    const pkgRoot = path.join(dir, 'pkg');
    const optPkg = path.join(pkgRoot, 'node_modules', '@promptdriven', 'pdd-linux-x64');
    const bundledDir = path.join(pkgRoot, 'bin', 'native', 'linux-x64');
    const overrideBin = path.join(dir, 'override-pdd');
    mkdirSync(path.join(optPkg, 'bin'), { recursive: true });
    mkdirSync(bundledDir, { recursive: true });

    writeFileSync(path.join(optPkg, 'package.json'), JSON.stringify({ name: '@promptdriven/pdd-linux-x64', version: PKG_VERSION }));
    const optBin = path.join(optPkg, 'bin', 'pdd');
    const bundledBin = path.join(bundledDir, 'pdd');
    for (const f of [optBin, bundledBin, overrideBin]) {
      writeFileSync(f, '#!/bin/sh\necho ok\n');
      chmodSync(f, 0o755);
    }

    const r1 = resolveNativeBinary('pdd', { pkgRoot, env: { PDD_NATIVE_BIN: overrideBin }, platform: 'linux', arch: 'x64' });
    assert.equal(r1?.path, overrideBin);
    assert.equal(r1?.source, 'env:PDD_NATIVE_BIN');

    const r2 = resolveNativeBinary('pdd', { pkgRoot, env: {}, platform: 'linux', arch: 'x64' });
    assert.equal(r2?.path, optBin);
    assert.equal(r2?.source, 'npm-optional:@promptdriven/pdd-linux-x64');

    rmSync(optBin);
    const r3 = resolveNativeBinary('pdd', { pkgRoot, env: {}, platform: 'linux', arch: 'x64' });
    assert.equal(r3?.path, bundledBin);
    assert.equal(r3?.source, 'bundled:bin/native');
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('PDD_USE_JS=1 instant rollback never executes a native binary even when PDD_NATIVE_BIN is set', () => {
  const dir = mkdtempSync(path.join(tmpdir(), 'pdd-rollback-test-'));
  try {
    const poisonBin = path.join(dir, 'poison-pdd');
    writeFileSync(poisonBin, '#!/bin/sh\necho POISON >&2\nexit 99\n');
    chmodSync(poisonBin, 0o755);

    // Without PDD_USE_JS=1, bin/pdd.mjs executes the native binary.
    const nativeRes = spawnSync(process.execPath, [PDD_BIN, '--version'], {
      cwd: dir,
      env: { ...process.env, HOME: path.join(dir, 'home'), PDD_NATIVE_BIN: poisonBin, PDD_USE_JS: '0' },
      encoding: 'utf8',
      timeout: 10000,
    });
    assert.equal(nativeRes.status, 99);
    assert.match(nativeRes.stderr, /POISON/);

    // With PDD_USE_JS=1, bin/pdd.mjs bypasses native resolution and runs JS cleanly.
    const jsRes = spawnSync(process.execPath, [PDD_BIN, '--version'], {
      cwd: dir,
      env: { ...process.env, HOME: path.join(dir, 'home'), PDD_NATIVE_BIN: poisonBin, PDD_USE_JS: '1' },
      encoding: 'utf8',
      timeout: 10000,
    });
    assert.equal(jsRes.status, 0, jsRes.stderr);
    assert.equal(jsRes.stdout, `${PKG_VERSION}\n`);
    assert.equal(jsRes.stderr, '');
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('corrupt random bytes, truncated ELF (ENOEXEC), and non-executable binary all fall back cleanly to JS', async () => {
  const dir = mkdtempSync(path.join(tmpdir(), 'pdd-fallback-test-'));
  try {
    const cases = [
      { name: 'random-bytes', bytes: Buffer.from([0x00, 0x01, 0x02, 0x03, 0xff]), mode: 0o755 },
      { name: 'truncated-elf', bytes: Buffer.from([0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00]), mode: 0o755 },
      { name: 'no-exec-bit', bytes: Buffer.from('#!/bin/sh\nexit 99\n'), mode: 0o644 },
    ];
    for (const c of cases) {
      const badBin = path.join(dir, c.name);
      writeFileSync(badBin, c.bytes);
      chmodSync(badBin, c.mode);
      let jsCalled = false;
      const code = await runNativeOrJs('pdd', ['--version'], { ...process.env, PDD_NATIVE_BIN: badBin }, async () => {
        jsCalled = true;
        return 0;
      });
      assert.equal(code, 0, c.name);
      assert.equal(jsCalled, true, c.name);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('isShadowSafeCommand allows read-only commands and blocks mutating commands by default', () => {
  assert.equal(isShadowSafeCommand('pdd', ['--version'], {}), true);
  assert.equal(isShadowSafeCommand('pdd', ['status', '--json'], {}), true);
  assert.equal(isShadowSafeCommand('pdd', ['lint', '--local'], {}), true);
  assert.equal(isShadowSafeCommand('pdd', ['update', '--check'], {}), true);
  assert.equal(isShadowSafeCommand('pdd', ['setup', '--yes'], {}), false);
  assert.equal(isShadowSafeCommand('pdd', ['autopilot', 'start'], {}), false);
  assert.equal(isShadowSafeCommand('pdd', ['setup', '--yes'], { PDD_SHADOW_FORCE: '1' }), true);
});

test('normalizeShadowText normalizes only volatile tokens and preserves behavioral fields', () => {
  const raw = '{"version":"0.1.57","ts":"2026-12-01T08:00:00.123Z","id":"123e4567-e89b-12d3-a456-426614174000","elapsed_ms":42,"path":"/tmp/abc/x"}';
  const norm = normalizeShadowText(raw);
  assert.match(norm, /"version":"0\.1\.57"/);
  assert.match(norm, /<ISO_TS>/);
  assert.match(norm, /<UUID>/);
  assert.match(norm, /"elapsed_ms":<MS>/);
  assert.match(norm, /<TMP_PATH>/);
});

test('resolveShadowLogPath falls back to TMPDIR when HOME is read-only (#3743)', () => {
  const dir = mkdtempSync(path.join(tmpdir(), 'pdd-shadow-ro-'));
  const roHome = path.join(dir, 'ro-home');
  const roTmp = path.join(dir, 'ro-tmp');
  mkdirSync(roHome, { recursive: true });
  mkdirSync(roTmp, { recursive: true });
  chmodSync(roHome, 0o555);
  try {
    const p = resolveShadowLogPath({ HOME: roHome, TMPDIR: roTmp });
    assert.ok(p.startsWith(roTmp), `Expected fallback under ${roTmp}, got ${p}`);
  } finally {
    chmodSync(roHome, 0o755);
    rmSync(dir, { recursive: true, force: true });
  }
});


test('spawnNative forwards SIGTERM escalation after child traps SIGINT', async () => {
  if (process.platform === 'win32') return;
  const dir = mkdtempSync(path.join(tmpdir(), 'pdd-native-sig-'));
  const fakeBin = path.join(dir, 'pdd');
  writeFileSync(
    fakeBin,
    `#!${process.execPath}
process.on('SIGINT', () => {
  process.stdout.write('TRAPPED_INT\\n');
});
process.on('SIGTERM', () => {
  process.stdout.write('GOT_TERM\\n');
  process.exit(0);
});
process.stdout.write('READY\\n');
setInterval(() => {}, 1000);
`,
    { mode: 0o755 },
  );
  try {
    const out = await new Promise((resolve, reject) => {
      const binMjs = path.resolve(process.cwd(), 'bin/pdd.mjs');
      const proc = spawn(process.execPath, [binMjs, '--version'], {
        env: { ...process.env, PDD_NATIVE_BIN: fakeBin, PDD_USE_JS: '' },
        stdio: ['ignore', 'pipe', 'pipe'],
      });
      let stdout = '';
      let stderr = '';
      let sentInt = false;
      let sentTerm = false;
      const timer = setTimeout(() => {
        proc.kill('SIGKILL');
        reject(new Error(`Timed out waiting for signal escalation. stdout=${stdout} stderr=${stderr}`));
      }, 8000);
      proc.stdout.on('data', chunk => {
        stdout += chunk.toString('utf8');
        if (!sentInt && stdout.includes('READY')) {
          sentInt = true;
          proc.kill('SIGINT');
        }
        if (!sentTerm && stdout.includes('TRAPPED_INT')) {
          sentTerm = true;
          proc.kill('SIGTERM');
        }
      });
      proc.stderr.on('data', chunk => {
        stderr += chunk.toString('utf8');
      });
      proc.on('exit', (code, signal) => {
        clearTimeout(timer);
        resolve({ code, signal, stdout, stderr });
      });
      proc.on('error', err => {
        clearTimeout(timer);
        reject(err);
      });
    });
    assert.match(out.stdout, /TRAPPED_INT/, `stdout=${out.stdout}`);
    assert.match(out.stdout, /GOT_TERM/, `SIGTERM escalation was dropped! stdout=${out.stdout}`);
    assert.equal(out.code, 0, `stderr=${out.stderr}`);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
