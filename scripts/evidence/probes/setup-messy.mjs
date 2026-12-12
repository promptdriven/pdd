#!/usr/bin/env node
// Verifies `pdd setup --yes` on a messy HOME (0-byte mcp_config.json + retired 0.1.39 skill, #3646).
import { spawnSync } from 'node:child_process';
import { existsSync, readFileSync } from 'node:fs';
import { join } from 'node:path';

const [cmd, sbx] = process.argv.slice(2);
if (!cmd || !sbx) { console.error('Usage: setup-messy.mjs <pdd-cmd> <sandbox>'); process.exit(2); }

const home = join(sbx, 'home');
const res = spawnSync(cmd, ['setup', '--yes'], { encoding: 'utf8', timeout: 60_000 });
if (res.status !== 0) {
  console.error(`setup --yes failed (exit ${res.status}): ${(res.stderr || res.stdout || '').trim()}`);
  process.exit(res.status ?? 1);
}
const out = String(res.stdout);
if (
  !out.includes('Done!')
  && !out.includes('Step 6/6 — Setup complete')
  && !out.includes('Step 6/6 — Ready!')
  && !out.includes('Step 6/6 — Setup incomplete — still needed:')
) {
  console.error(`setup --yes missing completion marker: ${out}`);
  process.exit(1);
}
if (!existsSync(join(home, '.agents/skills/pdd/SKILL.md'))) {
  console.error('setup --yes did not install consolidated .agents/skills/pdd/SKILL.md');
  process.exit(1);
}
if (existsSync(join(home, '.agents/skills/pdd-bug'))) {
  console.error('setup --yes did not remove retired .agents/skills/pdd-bug');
  process.exit(1);
}
try {
  JSON.parse(readFileSync(join(home, '.gemini/config/mcp_config.json'), 'utf8'));
} catch (err) {
  console.error(`mcp_config.json invalid JSON after setup: ${err.message}`);
  process.exit(1);
}
const update = spawnSync(cmd, ['setup', '--update'], { encoding: 'utf8', timeout: 60_000 });
if (update.status !== 0) {
  console.error(`setup --update failed (exit ${update.status}): ${(update.stderr || update.stdout || '').trim()}`);
  process.exit(update.status ?? 1);
}
console.log('MESSY_HOME_OK');
