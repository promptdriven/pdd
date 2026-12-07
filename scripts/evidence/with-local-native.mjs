#!/usr/bin/env node
// CI evidence only: copy a root @promptdriven/pdd tarball and point its optional platform
// dependencies at local platform tarballs (`file:`), so `npm install <root.tgz>` installs the
// native program the way a published release does. The published tarball is never changed.
// Usage: with-local-native.mjs <root.tgz> <out.tgz> <platform.tgz...>
import { execFileSync } from 'node:child_process';
import { copyFileSync, mkdirSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { stampRootTarballOptionalDeps } from '../stage-native-packages.mjs';

const [root, out, ...platforms] = process.argv.slice(2);
if (!root || !out || platforms.length === 0) {
  console.error('Usage: with-local-native.mjs <root.tgz> <out.tgz> <platform.tgz...>');
  process.exit(2);
}
mkdirSync(dirname(resolve(out)), { recursive: true });
copyFileSync(root, out);
const optionalDependencies = {};
for (const tgz of platforms) {
  const { name } = JSON.parse(execFileSync('tar', ['-xzOf', tgz, 'package/package.json'], { encoding: 'utf8' }));
  optionalDependencies[name] = `file:${resolve(tgz)}`;
}
stampRootTarballOptionalDeps({ tarballPath: out, optionalDependencies });
console.log(`${out}: ${Object.keys(optionalDependencies).join(', ')} from local tarballs`);
