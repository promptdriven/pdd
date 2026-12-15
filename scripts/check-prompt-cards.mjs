#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import path from 'node:path';

function run(command, args) {
  const res = spawnSync(command, args, { stdio: 'inherit' });
  if (res.error) {
    console.error(`Failed to run ${command}: ${res.error.message}`);
    process.exit(1);
  }
  if (res.status !== 0) {
    process.exit(res.status ?? 1);
  }
}

run('cargo', ['build', '--locked', '-p', 'pdd-cli', '--bin', 'pdd']);

const targetDir = (process.env.CARGO_TARGET_DIR || '').trim() || 'target';
const pddBin = path.join(targetDir, 'debug', process.platform === 'win32' ? 'pdd.exe' : 'pdd');

run(pddBin, ['draw', '--check']);
run(pddBin, ['draw', '--check', 'examples/']);
run(pddBin, ['lint']);
