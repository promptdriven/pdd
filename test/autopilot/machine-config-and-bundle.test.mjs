import test from 'node:test';
import assert from 'node:assert/strict';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  MACHINE_PROFILES, defaultMachineConfig, detectInstalledClis, loadMachineConfig,
  resolveMachineConfigPath, runAutopilotDoctor, runMachineSetup, saveMachineConfig, validateMachineConfig,
} from '../../src/autopilot/machine-config.mjs';
import { createRunBundle, isNoPrMode, listRunBundles, readRunEvents } from '../../src/autopilot/run-bundle.mjs';

const makeTmp = (t, prefix) => {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
};

test('Step 0 machine.json: laptop vs server presets, zero VM jargon, and hard lock allow_reset_credits: false', t => {
  const home = makeTmp(t, 'pdd-mc-');
  const laptop = defaultMachineConfig({ profile: 'laptop', env: { HOME: home } });
  assert.equal(laptop.profile, 'laptop');
  assert.equal(laptop.test_mode, 'fast_local');
  assert.equal(laptop.max_parallel_workers, 2);
  assert.equal(laptop.check_interval_minutes, 15);
  assert.equal(laptop.os_low_priority, true);
  assert.equal(laptop.allow_reset_credits, false);

  const server = defaultMachineConfig({ profile: 'server', env: { HOME: home } });
  assert.equal(server.profile, 'server');
  assert.equal(server.test_mode, 'full_local');
  assert.equal(server.max_parallel_workers, 6);
  assert.equal(server.check_interval_minutes, 5);
  assert.equal(server.os_low_priority, false);
  assert.equal(server.allow_reset_credits, false);

  // Legacy vm alias normalizes silently to server
  const legacy = validateMachineConfig({ profile: 'vm' });
  assert.equal(legacy.profile, 'server');
  assert.equal(legacy.test_mode, 'full_local');

  // Hard lock: allow_reset_credits: true MUST fail closed
  assert.throws(() => validateMachineConfig({ profile: 'laptop', allow_reset_credits: true }), err => err.code === 'invalid_machine_config');

  // Save & load round-trip
  const env = { HOME: home, PATH: '' };
  const saved = saveMachineConfig(laptop, { env, home });
  assert.equal(saved.path, resolveMachineConfigPath({ env, home }));
  const loaded = loadMachineConfig({ env, home });
  assert.equal(loaded.exists, true);
  assert.equal(loaded.source, 'file');
  assert.deepEqual(loaded.config, laptop);
});

test('Step 0 CLI auto-detection, 3-question setup wizard (zero VM jargon), and read-only doctor', async t => {
  const root = makeTmp(t, 'pdd-setup-');
  const binDir = join(root, 'bin');
  const home = join(root, 'home');
  mkdirSync(binDir, { recursive: true });
  mkdirSync(join(home, '.claude'), { recursive: true });
  mkdirSync(join(home, '.codex'), { recursive: true });
  writeFileSync(join(home, '.claude', '.credentials.json'), '{"ok":true}\n', 'utf8');
  writeFileSync(join(home, '.codex', 'auth.json'), '{"ok":true}\n', 'utf8');
  for (const name of ['claude', 'codex']) {
    const p = join(binDir, name);
    writeFileSync(p, '#!/bin/sh\necho ok\n', 'utf8');
    chmodSync(p, 0o755);
  }
  const env = { HOME: home, PATH: binDir };
  const det = detectInstalledClis({ env, home });
  assert.deepEqual(det.detected.map(d => d.name), ['claude', 'codex']);
  assert.equal(det.byName.claude.family, 'anthropic');
  assert.equal(det.byName.codex.family, 'openai');
  assert.equal(det.byName.claude.loggedInHint, true);

  const asked = [];
  const setupRes = await runMachineSetup({
    env, home,
    askFn: async (q, fallback) => {
      asked.push(q);
      if (asked.length === 1) return 'laptop';
      if (asked.length === 2) return 'claude';
      return 'api';
    },
  });
  assert.equal(asked.length, 3);
  assert.doesNotMatch(asked.join('\n'), /\bVM\b/i, 'Laptop setup questions must never use VM jargon');
  assert.doesNotMatch(setupRes.summary, /\bVM\b/i);
  assert.equal(setupRes.config.profile, 'laptop');
  assert.equal(setupRes.config.budget.mode, 'api');
  assert.equal(setupRes.config.roles.builder.cli, 'claude');
  assert.equal(setupRes.config.roles.reviewer.cli, 'codex'); // cross-family auto default!
  assert.equal(setupRes.config.allow_reset_credits, false);
  assert.ok(existsSync(setupRes.path));

  const doc = await runAutopilotDoctor({
    cwd: root, env, home,
    readResources: async () => ({ memory: { available: 16 * 1024 ** 3 }, disk: { available: 100 * 1024 ** 3 } }),
    execFn: async () => ({ exitCode: 0, stdout: 'logged in' }),
  });
  assert.equal(doc.ok, true);
  assert.equal(doc.profile, 'laptop');
  assert.equal(doc.checks.length, 5);
  assert.equal(MACHINE_PROFILES.laptop.test_mode, 'fast_local');
});

test('Zero-spam --no-pr / dry_run / PDD_AUTOPILOT_NO_PR=1 detection and local audit run bundle', t => {
  const root = makeTmp(t, 'pdd-runs-');
  assert.equal(isNoPrMode({ flags: { '--no-pr': true }, env: {} }), true);
  assert.equal(isNoPrMode({ flags: { dry_run: true }, env: {} }), true);
  assert.equal(isNoPrMode({ flags: {}, env: { PDD_AUTOPILOT_NO_PR: '1' } }), true);
  assert.equal(isNoPrMode({ flags: {}, env: {} }), false);

  const env = { HOME: root, PDD_AUTOPILOT_RUNS_DIR: join(root, 'runs') };
  const bundle = createRunBundle({ repoFullName: 'promptdriven/pdd', runId: 'run-test-1', noPr: true, env });
  bundle.writeJson('issue.json', { number: 42, token: 'ghp_1234567890abcdef1234567890abcdef1234' });
  bundle.writeText('brief.md', 'Checked secret ghp_1234567890abcdef1234567890abcdef1234 cleanly.');
  bundle.appendEvent({ stage: 'classify', ok: true });
  bundle.recordWouldBeWrite({ type: 'open-pr', title: 'Fix #42' });
  bundle.writeJson('summary.json', { ok: true, status: 'no-pr-complete' });

  const issueText = readFileSync(join(bundle.runDir, 'issue.json'), 'utf8');
  assert.doesNotMatch(issueText, /ghp_/);
  const briefText = readFileSync(join(bundle.runDir, 'brief.md'), 'utf8');
  assert.doesNotMatch(briefText, /ghp_/);
  const writes = readFileSync(join(bundle.runDir, 'would-be-github-writes.jsonl'), 'utf8');
  assert.match(writes, /"intercepted":true/);
  assert.match(writes, /open-pr/);

  const listed = listRunBundles({ repoFullName: 'promptdriven/pdd', env });
  assert.equal(listed.length, 1);
  assert.equal(listed[0].runId, 'run-test-1');
  const events = readRunEvents({ runDir: bundle.runDir });
  assert.equal(events.length, 1);
  assert.equal(events[0].stage, 'classify');
});

test('Bug #8 regression: doctor checks real gh auth status and flags unauthenticated gh cleanly', async t => {
  const root = makeTmp(t, 'pdd-doc-auth-');
  const env = { HOME: root, PATH: '' };
  const unauth = await runAutopilotDoctor({
    cwd: root, env, home: root,
    readResources: async () => ({ memory: { available: 16 * 1024 ** 3 }, disk: { available: 100 * 1024 ** 3 } }),
    execFn: async (bin, args) => {
      assert.equal(bin, 'gh');
      assert.deepEqual(args, ['auth', 'status']);
      return { exitCode: 1, stderr: 'not logged into any GitHub hosts' };
    },
  });
  assert.equal(unauth.ok, false);
  const ghCheck = unauth.checks.find(c => c.name === 'github-cli');
  assert.equal(ghCheck.ok, false);
  assert.match(ghCheck.detail, /gh auth login/);
});

test('#154 regression: empty dirs & onboarding-only ~/.claude.json report loggedInHint=false while signed-in agy owns all 4 roles', t => {
  const root = makeTmp(t, 'pdd-auth-files-');
  const binDir = join(root, 'bin');
  const home = join(root, 'home');
  mkdirSync(binDir, { recursive: true });
  mkdirSync(join(home, '.claude'), { recursive: true }); // empty dir!
  writeFileSync(join(home, '.claude.json'), JSON.stringify({ firstStartTime: '2026-12-03T02:34:00Z', machineID: 'abc', userID: 'xyz' }), 'utf8'); // onboarding-only, NOT signed in!
  mkdirSync(join(home, '.codex'), { recursive: true });  // empty dir!
  mkdirSync(join(home, '.gemini', 'antigravity-cli'), { recursive: true });
  writeFileSync(join(home, '.gemini', 'antigravity-cli', 'antigravity-oauth-token'), 'oauth-token-present\n', 'utf8');
  for (const name of ['claude', 'codex', 'agy']) {
    const p = join(binDir, name);
    writeFileSync(p, '#!/bin/sh\necho ok\n', 'utf8');
    chmodSync(p, 0o755);
  }
  const det = detectInstalledClis({ env: { HOME: home, PATH: binDir }, home });
  assert.equal(det.byName.claude.loggedInHint, false, 'onboarding-only ~/.claude.json must NOT report signed in');
  assert.equal(det.byName.codex.loggedInHint, false, 'empty ~/.codex dir must NOT report signed in');
  assert.equal(det.byName.agy.loggedInHint, true);

  const cfg = defaultMachineConfig({ profile: 'server', detectedClis: det.detected, env: { HOME: home } });
  assert.equal(cfg.roles.intake.cli, 'agy');
  assert.equal(cfg.roles.builder.cli, 'agy');
  assert.equal(cfg.roles.reviewer.cli, 'agy');
  assert.equal(cfg.roles.fast.cli, 'agy');
});
