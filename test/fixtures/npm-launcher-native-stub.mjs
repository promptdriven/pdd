// Preloaded with NODE_OPTIONS=--import into a native fixture that is a hardlink
// of the node executable (see npm-launcher.test.mjs). The launcher process
// inherits the same option, so only the native fixture, whose first argument is
// not a launcher module, prints and exits.
import { readFileSync, writeSync } from 'node:fs';
import { basename, dirname, isAbsolute, join } from 'node:path';

const [executable, ...args] = process.argv;

if (!args[0]?.endsWith('.mjs')) {
  // Node resolves the first argument as its entry point. Put the word back.
  if (args[0] && isAbsolute(args[0]) && dirname(args[0]) === process.cwd()) args[0] = basename(args[0]);
  const name = basename(executable).replace(/\.exe$/i, '');
  const exitCode = Number(readFileSync(join(dirname(executable), `${name}.exit`), 'utf8'));
  const env = process.env;
  writeSync(1, [
    `${name} ${args.join(' ')}`.trimEnd(),
    `launcher=${env.PDD_LAUNCHER} root=${env.PDD_PACKAGE_ROOT} agy_pid=${env.PDD_AGY_LAUNCHER_PID ?? ''} node=${env.PDD_NODE_EXEC_PATH}`,
    '',
  ].join('\n'));
  process.exit(exitCode);
}
