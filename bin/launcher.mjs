// Prompt: prompts/cli/bin-entry.prompt.md
// Run the native pdd program from the npm package. There is no JavaScript fallback.
import { spawn } from 'node:child_process';
import { existsSync } from 'node:fs';
import { createRequire } from 'node:module';
import { constants } from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

export const TARGETS = ['darwin-arm64', 'darwin-x64', 'linux-x64', 'linux-arm64', 'win32-x64'];
const PACKAGE_ROOT = path.dirname(path.dirname(fileURLToPath(import.meta.url)));

// Returns { path } or { missing: package name } or { unsupported: 'os-cpu' }.
export function findNative(command, { env = process.env, platform = process.platform, arch = process.arch, root = PACKAGE_ROOT } = {}) {
  const file = command + (platform === 'win32' ? '.exe' : '');
  if (command === 'pdd' && env.PDD_NATIVE_BIN) return { path: env.PDD_NATIVE_BIN };
  if (env.PDD_NATIVE_BIN_DIR) return { path: path.join(env.PDD_NATIVE_BIN_DIR, file) };
  const target = `${platform}-${arch}`;
  if (!TARGETS.includes(target)) return { unsupported: target };
  const pkg = `@promptdriven/pdd-${target}`;
  try {
    const manifest = createRequire(path.join(root, 'package.json')).resolve(`${pkg}/package.json`);
    const candidate = path.join(path.dirname(manifest), 'bin', file);
    if (existsSync(candidate)) return { path: candidate };
  } catch {}
  return { missing: pkg };
}

export function reinstallCommand(root = PACKAGE_ROOT) {
  const p = root.split(path.sep).join('/');
  if (p.includes('/tools/image/packages/')) return 'volta install @promptdriven/pdd@latest';
  if (/\/\.pnpm\/|\/pnpm\/global\//.test(p)) return 'pnpm add -g @promptdriven/pdd@latest';
  return 'npm install -g @promptdriven/pdd@latest --include=optional';
}

export function problemMessage(command, found, root = PACKAGE_ROOT) {
  if (found.unsupported) {
    return `${command}: there is no prebuilt ${command} for ${found.unsupported}. Prebuilt targets: ${TARGETS.join(', ')}.\n`
      + 'Build pdd from source with Rust (https://rustup.rs):\n'
      + '  cargo install --locked --git https://github.com/promptdriven/pdd pdd-cli pdd-accounts\n'
      + 'Then run pdd from ~/.cargo/bin, or set PDD_NATIVE_BIN_DIR=~/.cargo/bin for this npm command.\n';
  }
  return `${command}: the native package ${found.missing} is missing. It holds the ${command} program for this computer.\n`
    + 'npm leaves it out when optional packages are skipped (for example --omit=optional). Reinstall with:\n'
    + `  ${reinstallCommand(root)}\n`;
}

// Starts the native command and sets process.exitCode to its exit code.
export function run(command, args, extraEnv = {}) {
  // Only agy launches get the launcher pid; never pass on a parent pdd's value.
  const env = { ...process.env };
  delete env.PDD_AGY_LAUNCHER_PID;
  Object.assign(env, extraEnv);
  const found = findNative(command, { env });
  if (!found.path) {
    process.stderr.write(problemMessage(command, found));
    process.exitCode = 1;
    return;
  }
  // Always this launcher's values: a parent pdd's values may name another install.
  env.PDD_LAUNCHER = 'npm-native';
  env.PDD_PACKAGE_ROOT = PACKAGE_ROOT;
  env.PDD_NODE_EXEC_PATH = process.execPath;
  // Listen before the spawn, so a signal that comes at once is not lost.
  let child;
  const forward = signal => () => {
    if (child && child.exitCode === null && child.signalCode === null) child.kill(signal);
  };
  // On a terminal, Ctrl+C already reaches the child. Ignore it here so it arrives once.
  const onInt = process.stdin.isTTY || process.stdout.isTTY ? () => {} : forward('SIGINT');
  const onTerm = forward('SIGTERM');
  process.on('SIGINT', onInt);
  process.on('SIGTERM', onTerm);
  const failed = err => {
    process.off('SIGINT', onInt);
    process.off('SIGTERM', onTerm);
    process.stderr.write(`${command}: could not start ${found.path}: ${err.message}\n`
      + `Reinstall with: ${reinstallCommand()}\n`);
    process.exitCode = 1;
  };
  try {
    child = spawn(found.path, args, { stdio: 'inherit', env });
  } catch (err) { // For example ENOEXEC: a damaged file or one for another CPU.
    failed(err);
    return;
  }
  child.on('error', failed);
  child.on('exit', (code, signal) => {
    process.off('SIGINT', onInt);
    process.off('SIGTERM', onTerm);
    process.exitCode = signal ? 128 + (constants.signals[signal] || 1) : code;
  });
}
