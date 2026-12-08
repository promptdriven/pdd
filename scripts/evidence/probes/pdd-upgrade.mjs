#!/usr/bin/env node
// Runs the installed PDD updater inside the shared sandbox, redirecting GitHub release
// metadata + npm install spec to the exact local candidate tarball. When candidate version <= old
// version (normal PR before version bump), a temp copy of the candidate and its local native
// tarballs gets version patch+1, to exercise the real update and post-update skill sync (#3645).
import { execFileSync, spawnSync } from 'node:child_process';
import { chmodSync, existsSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { installedUpdateCommand, prepareUpgradeCandidate, stageRelease } from './stage-release.mjs';

const [oldCmd, candSpec, sbx] = process.argv.slice(2);
if (!oldCmd || !candSpec || !sbx) { console.error('Usage: pdd-upgrade.mjs <old-cmd> <cand-art> <sandbox>'); process.exit(2); }

if (!/\.(?:tgz|tar\.gz)$/i.test(candSpec) || !existsSync(candSpec)) {
  console.error('not-proved: in-place npm upgrade requires a .tgz candidate artifact');
  process.exit(3);
}

const oldVerRes = spawnSync(oldCmd, ['--version'], { encoding: 'utf8', timeout: 30_000 });
const oldVersion = (oldVerRes.stdout || '').trim().split(/\r?\n/)[0] || '0.0.0';
const shimDir = join(sbx, 'upgrade-shim');
mkdirSync(shimDir, { recursive: true });

let targetVersion, targetTarball;
try {
  ({ targetVersion, tarball: targetTarball } = prepareUpgradeCandidate(candSpec, oldVersion, join(shimDir, 'repack')));
} catch (err) {
  console.error(err.message);
  process.exit(err.message.startsWith('not-proved:') ? 3 : 1);
}
writeFileSync(join(shimDir, 'target-version.txt'), `${targetVersion}\n`);

const realNpm = execFileSync('which', ['npm'], { encoding: 'utf8' }).trim();
const npmShim = join(shimDir, 'npm');
writeFileSync(npmShim, `#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
if (process.argv[2] === 'view') {
  console.log(JSON.stringify(${JSON.stringify(targetVersion)}));
  process.exit(0);
}
const args = process.argv.slice(2).map(a =>
  /^(?:github:promptdriven\\/pdd|@promptdriven\\/pdd(?:@|$))/.test(a) ? ${JSON.stringify(targetTarball)} : a
);
const r = spawnSync(${JSON.stringify(realNpm)}, args, { stdio: 'inherit' });
process.exit(r.status ?? 1);
`);
chmodSync(npmShim, 0o755);

const command = installedUpdateCommand(oldCmd);
const env = stageRelease(process.env, { shimDir, targetVersion, command });
const res = spawnSync(oldCmd, [command], { env, encoding: 'utf8', timeout: 180_000 });
if (res.stdout) process.stdout.write(res.stdout);
if (res.stderr) process.stderr.write(res.stderr);
process.exit(res.status ?? 1);
