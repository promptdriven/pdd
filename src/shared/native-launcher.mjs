// Prompt: prompts/cli/native-launcher.prompt.md
// Thin native Rust launcher with instant PDD_USE_JS=1 rollback and PDD_SHADOW_RUST=1 shadow mode.

import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import {
  accessSync,
  appendFileSync,
  closeSync,
  constants as fsConstants,
  existsSync,
  mkdirSync,
  openSync,
  readSync,
  realpathSync,
} from 'node:fs';
import { createRequire } from 'node:module';
import { constants as osConstants, homedir, tmpdir } from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { classifyInstallKind } from './install-kind.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const require = createRequire(import.meta.url);

export const PLATFORM_MAP = Object.freeze({
  'darwin-arm64': { key: 'darwin-arm64', pkg: '@promptdriven/pdd-darwin-arm64', target: 'aarch64-apple-darwin', ext: '' },
  'darwin-x64': { key: 'darwin-x64', pkg: '@promptdriven/pdd-darwin-x64', target: 'x86_64-apple-darwin', ext: '' },
  'linux-x64': { key: 'linux-x64', pkg: '@promptdriven/pdd-linux-x64', target: 'x86_64-unknown-linux-musl', ext: '' },
  'linux-arm64': { key: 'linux-arm64', pkg: '@promptdriven/pdd-linux-arm64', target: 'aarch64-unknown-linux-musl', ext: '' },
  'win32-x64': { key: 'win32-x64', pkg: '@promptdriven/pdd-win32-x64', target: 'x86_64-pc-windows-msvc', ext: '.exe' },
});

export function isTruthyEnv(value) {
  if (!value) return false;
  const v = String(value).trim().toLowerCase();
  return v === '1' || v === 'true' || v === 'yes' || v === 'on';
}

export function detectPlatform(platform = process.platform, arch = process.arch) {
  return PLATFORM_MAP[`${platform}-${arch}`] || null;
}

export function formatAgyNativeRequired(subject, {
  env = process.env, packageRoot = resolvePackageRoot(), platform = process.platform, arch = process.arch,
  nativeCommand = 'pdd',
} = {}) {
  const requirement = `${subject} needs the native pdd binary.`;
  if (isTruthyEnv(env.PDD_USE_JS)) {
    return `${requirement} PDD_USE_JS forces JS mode, which agy does not support. `
      + 'Run `unset PDD_USE_JS` in bash/zsh or `set -e PDD_USE_JS` in fish, then retry.';
  }
  const native = detectPlatform(platform, arch);
  if (!native) return `${requirement} Native PDD is unavailable on this unsupported platform (${platform}/${arch}).`;

  if (isTruthyEnv(env.PDD_SHADOW_RUST) && !isTruthyEnv(env.PDD_SHADOW_CHILD)) {
    return `${requirement} PDD_SHADOW_RUST serves the JS implementation. Disable it and retry.`;
  }
  if (nativeCommand === 'pdd' && env.PDD_NATIVE_BIN && !isExecutableFile(env.PDD_NATIVE_BIN, platform, arch)) {
    return `${requirement} PDD_NATIVE_BIN points to an unavailable executable. Correct or unset it and retry.`;
  }
  const install = classifyInstallKind(packageRoot, { env, platform });
  const reinstall = install.kind === 'volta'
    ? 'volta install @promptdriven/pdd@latest'
    : 'npm install -g @promptdriven/pdd@latest';
  return `${requirement} The native platform package ${native.pkg} is missing or unusable. Reinstall with \`${reinstall}\`.`;
}

function hasExecutableMagic(candidate, platform = process.platform, arch = process.arch) {
  let fd;
  try {
    fd = openSync(candidate, 'r');
    const buf = Buffer.alloc(64);
    const n = readSync(fd, buf, 0, 64, 0);
    if (n < 4) return false;
    // Shebang script (#!)
    if (buf[0] === 0x23 && buf[1] === 0x21) return true;
    // PE executable (MZ, minimum 64-byte DOS header)
    if (buf[0] === 0x4d && buf[1] === 0x5a) return n >= 64;
    // ELF (\x7fELF, minimum 52/64-byte ELF header + host e_machine check on Linux)
    if (buf[0] === 0x7f && buf[1] === 0x45 && buf[2] === 0x4c && buf[3] === 0x46) {
      if (n < 64) return false;
      if (platform === 'linux' && buf[5] === 1) {
        const machine = buf.readUInt16LE(18);
        if (arch === 'x64' && machine !== 0x3e) return false;
        if (arch === 'arm64' && machine !== 0xb7) return false;
      }
      return true;
    }
    // Mach-O 32/64/Universal (big & little endian, minimum 32-byte header)
    const hex = buf.subarray(0, 4).toString('hex');
    return (
      n >= 32 &&
      (hex === 'feedface' ||
        hex === 'cefaedfe' ||
        hex === 'feedfacf' ||
        hex === 'cffaedfe' ||
        hex === 'cafebabe' ||
        hex === 'bebafeca' ||
        hex === 'cafebabf' ||
        hex === 'bfbafeca')
    );
  } catch {
    return false;
  } finally {
    if (fd !== undefined) {
      try {
        closeSync(fd);
      } catch {}
    }
  }
}

function isExecutableFile(candidate, platform = process.platform, arch = process.arch) {
  if (!candidate || !existsSync(candidate)) return false;
  try {
    accessSync(candidate, platform === 'win32' ? fsConstants.F_OK : fsConstants.X_OK);
    return hasExecutableMagic(candidate, platform, arch);
  } catch {
    return false;
  }
}

export function resolvePackageRoot() {
  try {
    return realpathSync(path.join(__dirname, '..', '..'));
  } catch {
    return path.resolve(__dirname, '..', '..');
  }
}

function bundledNativeCandidates(pkgRoot, platformKey, binary) {
  return [platformKey, `${platformKey}-musl`].map(key => path.join(pkgRoot, 'bin', 'native', key, binary));
}

export function hasInstalledNativePdd(pkgRoot, { platform = process.platform, arch = process.arch } = {}) {
  const native = detectPlatform(platform, arch);
  if (!native) return false;
  const binary = `pdd${native.ext}`;
  const nested = path.join(pkgRoot, 'node_modules', native.pkg);
  const hoisted = path.join(path.dirname(pkgRoot), path.posix.basename(native.pkg));
  return [nested, hoisted].some(root =>
    existsSync(path.join(root, 'package.json')) && isExecutableFile(path.join(root, 'bin', binary), platform, arch))
    || bundledNativeCandidates(pkgRoot, native.key, binary).some(file => isExecutableFile(file, platform, arch));
}

export function resolveNativeBinary(
  command,
  { pkgRoot = resolvePackageRoot(), env = process.env, platform = process.platform, arch = process.arch } = {},
) {
  const plat = detectPlatform(platform, arch);
  const ext = plat ? plat.ext : platform === 'win32' ? '.exe' : '';
  const binName = `${command}${ext}`;

  if (command === 'pdd' && env.PDD_NATIVE_BIN) {
    if (isExecutableFile(env.PDD_NATIVE_BIN, platform, arch)) {
      return { path: env.PDD_NATIVE_BIN, source: 'env:PDD_NATIVE_BIN', platform: plat?.key ?? `${platform}-${arch}` };
    }
    return null;
  }
  if (env.PDD_NATIVE_BIN_DIR) {
    const candidate = path.join(env.PDD_NATIVE_BIN_DIR, binName);
    if (isExecutableFile(candidate, platform, arch)) {
      return { path: candidate, source: 'env:PDD_NATIVE_BIN_DIR', platform: plat?.key ?? `${platform}-${arch}` };
    }
  }

  if (!plat) return null;

  try {
    const pkgJsonPath = require.resolve(`${plat.pkg}/package.json`, { paths: [pkgRoot] });
    const candidate = path.join(path.dirname(pkgJsonPath), 'bin', binName);
    if (isExecutableFile(candidate, platform, arch)) {
      return { path: candidate, source: `npm-optional:${plat.pkg}`, platform: plat.key };
    }
  } catch {
    // Optional package not installed; try bundled native fallback next.
  }

  for (const candidate of bundledNativeCandidates(pkgRoot, plat.key, binName)) {
    if (isExecutableFile(candidate, platform, arch)) {
      return { path: candidate, source: 'bundled:bin/native', platform: plat.key };
    }
  }

  return null;
}

export function isShadowSafeCommand(command, args, env = process.env) {
  if (isTruthyEnv(env.PDD_SHADOW_FORCE) || String(env.PDD_SHADOW_RUST || '').trim().toLowerCase() === 'all') {
    return true;
  }
  if (!args || args.length === 0) return false;
  const first = args[0];
  if (first === '--version' || first === '-V' || first === '--help' || first === '-h' || first === '--pdd-help') {
    return true;
  }
  if (command !== 'pdd') return false;
  const readOnlyTop = new Set(['status', 'owner', 'files', 'doctor', 'metrics', 'graph', 'jobs']);
  if (readOnlyTop.has(first)) return true;
  if (first === 'lint') return args.includes('--local') || args.includes('--diff') || args.includes('--help');
  if (first === 'product') return args[1] === 'status' || args.includes('--help');
  if (first === 'autopilot') return args[1] === 'status' || args.includes('--help');
  if (first === 'accounts') return args[1] === 'list' || args[1] === 'status' || args.includes('--help');
  if (first === 'prove' || first === 'update' || first === 'upgrade' || first === 'setup') return args.includes('--help');
  return false;
}

export function normalizeShadowText(text) {
  return String(text || '')
    .replace(/\r\n/g, '\n')
    .replace(/\b\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z\b/g, '<ISO_TS>')
    .replace(/\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b/gi, '<UUID>')
    .replace(/("(?:elapsed_ms|duration_ms|latency_ms|wall_ms)"\s*:\s*)\d+(?:\.\d+)?/g, '$1<MS>')
    .replace(/(?:\/tmp|\/var\/folders\/[^\s"']+|\/private\/tmp)\/[^\s"')]+/g, '<TMP_PATH>');
}

export function resolveShadowLogPath(env = process.env) {
  if (env.PDD_SHADOW_LOG && env.PDD_SHADOW_LOG.trim()) {
    return env.PDD_SHADOW_LOG.trim();
  }
  const home = env.HOME || homedir();
  const primaryDir = path.join(home, '.pdd');
  try {
    mkdirSync(primaryDir, { recursive: true, mode: 0o700 });
    accessSync(primaryDir, fsConstants.W_OK);
    return path.join(primaryDir, 'shadow-mismatches.jsonl');
  } catch {
    const uid = typeof process.getuid === 'function' ? process.getuid() : 'user';
    const fallbackDir = path.join(env.TMPDIR || tmpdir(), `pdd-shadow-${uid}`);
    mkdirSync(fallbackDir, { recursive: true, mode: 0o700 });
    return path.join(fallbackDir, 'shadow-mismatches.jsonl');
  }
}

function appendShadowRecord(record, env) {
  try {
    const logPath = resolveShadowLogPath(env);
    mkdirSync(path.dirname(logPath), { recursive: true, mode: 0o700 });
    appendFileSync(logPath, `${JSON.stringify(record)}\n`, { encoding: 'utf8', mode: 0o600 });
  } catch {
    // Shadow logging must never impact the user command.
  }
}

export function shouldForwardSigint(stdio = process) {
  return !Boolean(stdio?.stdin?.isTTY || stdio?.stdout?.isTTY);
}

function spawnNative(binaryPath, args, env) {
  return new Promise(resolve => {
    let child;
    try {
      child = spawn(binaryPath, args, {
        stdio: 'inherit',
        env: {
          ...env,
          PDD_LAUNCHER: env.PDD_LAUNCHER || 'npm-native',
          PDD_PACKAGE_ROOT: env.PDD_PACKAGE_ROOT || resolvePackageRoot(),
          ...(process.execPath ? { PDD_NODE_EXEC_PATH: env.PDD_NODE_EXEC_PATH || process.execPath } : {}),
        },
      });
    } catch (err) {
      resolve({ exitCode: null, error: err });
      return;
    }

    const forwardSignal = sig => {
      try {
        if (child.exitCode === null && child.signalCode === null) child.kill(sig);
      } catch {
        // Ignore already-exited child.
      }
    };
    // When attached to a foreground TTY, interactive Ctrl+C delivers SIGINT directly to the
    // child's process group; keep the parent alive by ignoring SIGINT without sending a second one.
    const onSigint = shouldForwardSigint(process) ? () => forwardSignal('SIGINT') : () => {};
    const onSigterm = () => forwardSignal('SIGTERM');
    process.on('SIGINT', onSigint);
    process.on('SIGTERM', onSigterm);

    const cleanup = () => {
      process.off('SIGINT', onSigint);
      process.off('SIGTERM', onSigterm);
    };

    child.on('error', err => {
      cleanup();
      resolve({ exitCode: null, error: err });
    });

    child.on('exit', (code, signal) => {
      cleanup();
      if (signal) {
        const sigNum = osConstants.signals[signal] || 15;
        resolve({ exitCode: 128 + sigNum, error: null });
      } else {
        resolve({ exitCode: code ?? 1, error: null });
      }
    });
  });
}

function spawnRustShadow(binaryPath, args, env, timeoutMs) {
  let cancel = () => {};
  const promise = new Promise(resolve => {
    const started = Date.now();
    const childEnv = {
      ...env,
      PDD_SHADOW_CHILD: '1',
      PDD_SHADOW_RUST: '0',
      PDD_USE_JS: '0',
      PDD_NO_UPDATE_CHECK: '1',
      PDD_PACKAGE_ROOT: env.PDD_PACKAGE_ROOT || resolvePackageRoot(),
      PDD_PATH_DIAG_DONE: '1',
    };
    let stdout = '';
    let stderr = '';
    let timedOut = false;
    let settled = false;

    let child;
    try {
      child = spawn(binaryPath, args, {
        stdio: ['ignore', 'pipe', 'pipe'],
        env: childEnv,
      });
    } catch (err) {
      resolve({
        ok: false,
        error: err?.code || err?.message || 'spawn-error',
        exitCode: null,
        stdout: '',
        stderr: '',
        timedOut: false,
        wall_ms: Date.now() - started,
      });
      return;
    }

    const killAndUnref = () => {
      try {
        if (child.exitCode === null && child.signalCode === null) {
          child.kill('SIGKILL');
        }
      } catch {}
      try {
        child.stdout?.destroy();
        child.stderr?.destroy();
        child.unref?.();
      } catch {}
    };

    const timer = setTimeout(() => {
      timedOut = true;
      killAndUnref();
    }, timeoutMs);
    timer.unref?.();

    const finish = result => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      resolve({ ...result, wall_ms: Date.now() - started });
    };

    cancel = () => {
      timedOut = true;
      clearTimeout(timer);
      killAndUnref();
      finish({ ok: false, error: 'timeout', exitCode: null, stdout, stderr, timedOut: true });
    };

    child.stdout?.on('data', chunk => {
      if (stdout.length < 262144) stdout += chunk.toString('utf8');
    });
    child.stderr?.on('data', chunk => {
      if (stderr.length < 262144) stderr += chunk.toString('utf8');
    });
    child.on('error', err => {
      finish({ ok: false, error: err.code || err.message, exitCode: null, stdout, stderr, timedOut });
    });
    child.on('exit', (code, signal) => {
      const exitCode = signal ? 128 + (osConstants.signals[signal] || 15) : (code ?? 1);
      finish({ ok: !timedOut, error: timedOut ? 'timeout' : null, exitCode, stdout, stderr, timedOut });
    });
  });
  return { promise, cancel };
}

async function runJsWithCapture(runJs, captureOutput) {
  if (!captureOutput) {
    const exitCode = await runJs();
    return { exitCode: Number.isInteger(exitCode) ? exitCode : 0, stdout: '', stderr: '' };
  }
  let capturedOut = '';
  let capturedErr = '';
  const origOutWrite = process.stdout.write.bind(process.stdout);
  const origErrWrite = process.stderr.write.bind(process.stderr);
  process.stdout.write = (chunk, encoding, cb) => {
    if (capturedOut.length < 262144) {
      capturedOut += Buffer.isBuffer(chunk) ? chunk.toString('utf8') : String(chunk);
    }
    return origOutWrite(chunk, encoding, cb);
  };
  process.stderr.write = (chunk, encoding, cb) => {
    if (capturedErr.length < 262144) {
      capturedErr += Buffer.isBuffer(chunk) ? chunk.toString('utf8') : String(chunk);
    }
    return origErrWrite(chunk, encoding, cb);
  };
  try {
    const exitCode = await runJs();
    return { exitCode: Number.isInteger(exitCode) ? exitCode : 0, stdout: capturedOut, stderr: capturedErr };
  } finally {
    process.stdout.write = origOutWrite;
    process.stderr.write = origErrWrite;
  }
}

export async function runNativeOrJs(command, args, env, runJs) {
  const activeEnv = env || process.env;

  // Mode 1: Instant zero-downtime rollback to bundled JS CLI.
  if (isTruthyEnv(activeEnv.PDD_USE_JS)) {
    const code = await runJs();
    return Number.isInteger(code) ? code : 0;
  }

  const native = resolveNativeBinary(command, { env: activeEnv });

  // Mode 2: Live opt-in shadow mode (JS serves user; Rust shadows read-only commands).
  if (isTruthyEnv(activeEnv.PDD_SHADOW_RUST) && !isTruthyEnv(activeEnv.PDD_SHADOW_CHILD)) {
    if (native && isShadowSafeCommand(command, args, activeEnv)) {
      const timeoutMs = Number(activeEnv.PDD_SHADOW_TIMEOUT_MS || 5000);
      const waitMs = Number(activeEnv.PDD_SHADOW_WAIT_MS || 1500);
      const jsStart = Date.now();
      const shadow = spawnRustShadow(native.path, args, activeEnv, timeoutMs);
      const jsResult = await runJsWithCapture(runJs, true);
      const jsWallMs = Date.now() - jsStart;

      let waitTimer;
      const rustResult = await Promise.race([
        shadow.promise,
        new Promise(resolve => {
          waitTimer = setTimeout(() => {
            shadow.cancel();
            resolve(null);
          }, waitMs);
          waitTimer.unref?.();
        }),
      ]);
      if (waitTimer !== undefined) clearTimeout(waitTimer);

      if (rustResult) {
        const normJsOut = normalizeShadowText(jsResult.stdout);
        const normRustOut = normalizeShadowText(rustResult.stdout);
        const normJsErr = normalizeShadowText(jsResult.stderr);
        const normRustErr = normalizeShadowText(rustResult.stderr);
        const matched =
          rustResult.ok &&
          jsResult.exitCode === rustResult.exitCode &&
          normJsOut === normRustOut &&
          normJsErr === normRustErr;

        if (!matched || isTruthyEnv(activeEnv.PDD_SHADOW_LOG_ALL)) {
          const mismatchKind = !rustResult.ok
            ? rustResult.timedOut
              ? 'rust-timeout'
              : 'rust-spawn-error'
            : jsResult.exitCode !== rustResult.exitCode
              ? 'exit-code-mismatch'
              : normJsOut !== normRustOut
                ? 'stdout-mismatch'
                : normJsErr !== normRustErr
                  ? 'stderr-mismatch'
                  : 'match';
          const fingerprint = createHash('sha256')
            .update(
              JSON.stringify([
                command,
                args[0] || '',
                mismatchKind,
                jsResult.exitCode,
                rustResult.exitCode,
                normJsOut.slice(0, 512),
                normRustOut.slice(0, 512),
              ]),
            )
            .digest('hex')
            .slice(0, 16);

          appendShadowRecord(
            {
              ts: new Date().toISOString(),
              launcher: 'npm',
              command,
              args,
              cwd: process.cwd(),
              matched,
              mismatch_kind: mismatchKind,
              fingerprint,
              native_source: native.source,
              js_exit: jsResult.exitCode,
              rust_exit: rustResult.exitCode,
              js_wall_ms: jsWallMs,
              rust_wall_ms: rustResult.wall_ms,
            },
            activeEnv,
          );
        }
      }
      return jsResult.exitCode;
    }
    const code = await runJs();
    return Number.isInteger(code) ? code : 0;
  }

  // Mode 3: Default native Rust execution with zero-crash JS fallback.
  if (native) {
    const res = await spawnNative(native.path, args, activeEnv);
    if (!res.error) {
      return res.exitCode;
    }
    if (isTruthyEnv(activeEnv.PDD_REQUIRE_RUST)) {
      process.stderr.write(`Failed to execute native ${command} binary (${native.path}): ${res.error.message}\n`);
      return 1;
    }
  } else if (isTruthyEnv(activeEnv.PDD_REQUIRE_RUST)) {
    const plat = detectPlatform();
    const hint = plat
      ? `Install optional package ${plat.pkg} or set PDD_NATIVE_BIN.`
      : `Unsupported platform ${process.platform}-${process.arch}.`;
    process.stderr.write(`Native Rust binary for ${command} was not found. ${hint}\n`);
    return 1;
  }

  const code = await runJs();
  return Number.isInteger(code) ? code : 0;
}
