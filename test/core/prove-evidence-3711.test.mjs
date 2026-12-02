import '../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseVerifyConfig, matchVerifyPaths, matchVerifyEvidence, matchExternalChecks, matchPerfChecks } from '../../src/core/verify-paths.mjs';
import { EXIT_FAILED, EXIT_NOT_PROVED, EXIT_PROVED, OUTCOME_FAILED, OUTCOME_NOT_PROVED, OUTCOME_PROVED, runProve } from '../../src/core/prove.mjs';

const REPO_ROOT = resolve(fileURLToPath(new URL('../..', import.meta.url)));

function makeSink() {
  return {
    text: '',
    write(chunk) {
      this.text += String(chunk);
      return true;
    },
  };
}

function initGitRepo(t, prefix) {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: dir });
  execFileSync('git', ['config', 'user.name', 'Test User'], { cwd: dir });
  execFileSync('git', ['config', 'user.email', 'test@example.com'], { cwd: dir });
  return dir;
}

function commitAll(dir, message) {
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-q', '-m', message], { cwd: dir });
}

function writeFiles(root, files) {
  for (const [rel, body] of Object.entries(files)) {
    const full = join(root, rel);
    mkdirSync(join(full, '..'), { recursive: true });
    writeFileSync(full, body, 'utf8');
  }
}

test('#3711: parseVerifyConfig validates plain-data verify.evidence suites and verify.required_tiers fail-closed', () => {
  const ok = parseVerifyConfig({
    verify: {
      test: 'node --test',
      required_tiers: ['adversarial'],
      evidence: {
        id: 'cli-evidence',
        tier: 'adversarial',
        when: ['src/**'],
        targets: [{ id: 'fixture', from: 'fixtures/sample', gitInit: true }],
        probes: [{ id: 'check', run: ['node', '{root}/src/cli.mjs'], on: ['fixture'], judge: 'expect', expect: { exit: 0, contains: 'OK' } }],
        controls: [{ id: 'fault', patch: 'fixtures/fault.patch', probe: 'check', on: 'fixture', must: 'red' }],
      },
    },
  });
  assert.deepEqual(ok.errors, []);
  assert.deepEqual(ok.requiredTiers, ['adversarial']);
  assert.equal(ok.evidence.length, 1);
  assert.equal(ok.evidence[0].id, 'cli-evidence');
  assert.equal(ok.evidence[0].tier, 'adversarial');

  // Matched verify.evidence `when` globs cover changed production surfaces cleanly.
  const matched = matchVerifyPaths(ok, ['src/cli.mjs']);
  assert.deepEqual(matched.unmappedSurfaces, []);

  // Rejects traversal paths, invalid judge, and invalid required_tiers.
  const bad = parseVerifyConfig({
    verify: {
      required_tiers: ['unknown-tier'],
      evidence: {
        targets: [{ id: 'bad', from: '../escape' }],
        probes: [{ id: 'p', run: ['node', '-e', '0'], judge: 'magic' }],
        controls: [{ id: 'c', patch: '/etc/passwd', probe: 'p', must: 'red' }],
      },
    },
  });
  assert.ok(bad.errors.some(e => /required_tiers/i.test(e)), `expected required_tiers error: ${bad.errors.join('; ')}`);
  assert.ok(bad.errors.some(e => /from/i.test(e)), `expected target.from traversal error: ${bad.errors.join('; ')}`);
  assert.ok(bad.errors.some(e => /judge/i.test(e)), `expected probe.judge error: ${bad.errors.join('; ')}`);
  assert.ok(bad.errors.some(e => /patch/i.test(e)), `expected control.patch error: ${bad.errors.join('; ')}`);
});

test('#3711: pdd prove runs merge-base plain-data verify.evidence suite with mutation controls, enforces required_tiers, and detects control patch tampering', async t => {
  const nodeBin = process.execPath;
  const faultPatch = [
    'diff --git a/data.txt b/data.txt',
    '--- a/data.txt',
    '+++ b/data.txt',
    '@@ -1 +1 @@',
    '-VALID',
    '+CORRUPT',
    '',
  ].join('\n');
  const harmlessPatch = [
    'diff --git a/notes.txt b/notes.txt',
    '--- a/notes.txt',
    '+++ b/notes.txt',
    '@@ -1 +1 @@',
    '-note 1',
    '+note 2',
    '',
  ].join('\n');

  const seedRepo = (prefix, verifyBlock) => {
    const dir = initGitRepo(t, prefix);
    writeFiles(dir, {
      'package.json': `${JSON.stringify({ name: 'ev-demo', type: 'module', scripts: { test: `${JSON.stringify(nodeBin)} --test test/app.test.mjs` } }, null, 2)}\n`,
      'pdd.json': `${JSON.stringify({ verify: verifyBlock }, null, 2)}\n`,
      'src/checker.mjs': [
        'import { readFileSync } from "node:fs";',
        'const text = readFileSync("data.txt", "utf8").trim();',
        'if (text !== "VALID") { console.error("BAD_DATA"); process.exit(1); }',
        'console.log("CHECK_OK");',
        '',
      ].join('\n'),
      'test/app.test.mjs': 'import test from "node:test"; import assert from "node:assert/strict"; test("unit", () => assert.equal(1 + 1, 2));\n',
      'fixtures/sample/data.txt': 'VALID\n',
      'fixtures/sample/notes.txt': 'note 1\n',
      'fixtures/controls/fault.patch': faultPatch,
      'fixtures/controls/harmless.patch': harmlessPatch,
    });
    commitAll(dir, 'base');
    return dir;
  };

  // 1. Passing plain-data evidence suite with tier: "adversarial" + required_tiers: ["adversarial"] -> Proved (0)
  const goodRepo = seedRepo('pdd-3711-good-', {
    test: `${JSON.stringify(nodeBin)} --test test/app.test.mjs`,
    required_tiers: ['adversarial'],
    evidence: {
      id: 'checker-evidence',
      tier: 'adversarial',
      when: ['src/**'],
      targets: [{ id: 'sample', from: 'fixtures/sample', gitInit: true }],
      probes: [
        {
          id: 'check-data',
          run: [nodeBin, '{root}/src/checker.mjs'],
          on: ['sample'],
          judge: 'expect',
          expect: { exit: 0, contains: 'CHECK_OK' },
        },
      ],
      controls: [
        { id: 'fault-corrupt', patch: 'fixtures/controls/fault.patch', probe: 'check-data', on: 'sample', must: 'red' },
        { id: 'harmless-note', patch: 'fixtures/controls/harmless.patch', probe: 'check-data', on: 'sample', must: 'same' },
      ],
    },
  });
  execFileSync('git', ['checkout', '-q', '-b', 'feat/good'], { cwd: goodRepo });
  writeFiles(goodRepo, {
    'src/checker.mjs': [
      'import { readFileSync } from "node:fs";',
      'const text = readFileSync("data.txt", "utf8").trim();',
      'if (text !== "VALID") { console.error("BAD_DATA"); process.exit(1); }',
      'console.log("CHECK_OK v2");',
      '',
    ].join('\n'),
  });
  commitAll(goodRepo, 'update checker');

  const goodOut = makeSink();
  const goodRes = await runProve({ cwd: goodRepo, base: 'main', json: true }, { stdout: goodOut, stderr: makeSink() });
  assert.equal(goodRes.exitCode, EXIT_PROVED, `expected Proved: ${goodOut.text}`);
  assert.equal(goodRes.outcome, OUTCOME_PROVED);
  assert.equal(goodRes.receipt.evidence.length, 1);
  assert.equal(goodRes.receipt.evidence[0].id, 'checker-evidence');
  assert.equal(goodRes.receipt.evidence[0].status, 'proved');
  assert.equal(goodRes.receipt.evidence[0].counts.pass, 3);
  assert.equal(goodRes.receipt.evidence[0].counts.fail, 0);
  assert.equal(goodRes.receipt.proofTiers.adversarial.status, 'Proved');
  assert.deepEqual(goodRes.receipt.proofTiers.adversarial.runs, ['checker-evidence']);

  // 2. Blind checker (never catches fault.patch) -> control:red fails -> Failed (1)
  execFileSync('git', ['checkout', '-q', '-b', 'feat/blind', 'main'], { cwd: goodRepo });
  writeFiles(goodRepo, {
    'src/checker.mjs': 'console.log("CHECK_OK");\n',
  });
  commitAll(goodRepo, 'make checker blind');

  const blindRes = await runProve({ cwd: goodRepo, base: 'main', json: true }, { stdout: makeSink(), stderr: makeSink() });
  assert.equal(blindRes.exitCode, EXIT_FAILED);
  assert.equal(blindRes.outcome, OUTCOME_FAILED);
  assert.equal(blindRes.receipt.evidence[0].status, 'failed');
  assert.ok(blindRes.receipt.evidence[0].rows.some(r => r.id === 'ctrl:fault-corrupt' && r.status === 'fail'));
  assert.equal(blindRes.receipt.proofTiers.adversarial.status, 'Failed');

  // 3. Working-tree edit to referenced control patch -> Not proved (3) (tamper defense)
  execFileSync('git', ['checkout', '-q', 'feat/good'], { cwd: goodRepo });
  writeFiles(goodRepo, { 'fixtures/controls/fault.patch': harmlessPatch });
  const tamperRes = await runProve({ cwd: goodRepo, base: 'main', json: true }, { stdout: makeSink(), stderr: makeSink() });
  assert.equal(tamperRes.exitCode, EXIT_NOT_PROVED);
  assert.equal(tamperRes.outcome, OUTCOME_NOT_PROVED);
  assert.ok(tamperRes.receipt.notProvedReasons.some(r => r.includes('fixtures/controls/fault.patch')));

  // 4. Opt-in blocking required_tiers: ["adversarial"] with only real-host path -> Not proved (3), NOT Proved (0)!
  const reqAdvRepo = seedRepo('pdd-3711-req-adv-', {
    test: `${JSON.stringify(nodeBin)} --test test/app.test.mjs`,
    required_tiers: ['adversarial'],
    paths: [{ id: 'real-smoke', tier: 'real-host', when: ['src/**'], run: `${JSON.stringify(nodeBin)} -e "process.exit(0)"` }],
  });
  execFileSync('git', ['checkout', '-q', '-b', 'feat/no-adv'], { cwd: reqAdvRepo });
  writeFiles(reqAdvRepo, { 'src/checker.mjs': 'console.log("CHECK_OK");\n' });
  commitAll(reqAdvRepo, 'touch src without adversarial run');

  const reqAdvRes = await runProve({ cwd: reqAdvRepo, base: 'main', json: true }, { stdout: makeSink(), stderr: makeSink() });
  assert.equal(reqAdvRes.exitCode, EXIT_NOT_PROVED, `expected Not proved when required adversarial tier did not run: ${JSON.stringify(reqAdvRes.receipt)}`);
  assert.equal(reqAdvRes.outcome, OUTCOME_NOT_PROVED);
  assert.equal(reqAdvRes.receipt.proofTiers.adversarial.status, 'Not proved');
  assert.ok(reqAdvRes.receipt.notProvedReasons.some(r => r.includes('required-tier-not-proved') && r.includes('adversarial')));
});

test('#3711: scripts/evidence-run.mjs CLI wrapper stays backwards compatible via shared core engine', t => {
  const tmp = mkdtempSync(join(tmpdir(), 'pdd-3711-cli-'));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));
  const scriptsDir = join(tmp, 'scripts');
  const fixtureDir = join(tmp, 'fixtures', 'sample');
  const controlsDir = join(scriptsDir, 'controls');
  mkdirSync(fixtureDir, { recursive: true });
  mkdirSync(controlsDir, { recursive: true });

  writeFileSync(join(fixtureDir, 'value.txt'), 'GOOD\n');
  writeFileSync(
    join(controlsDir, 'bad.patch'),
    'diff --git a/value.txt b/value.txt\n--- a/value.txt\n+++ b/value.txt\n@@ -1 +1 @@\n-GOOD\n+BAD\n',
  );
  const candScript = join(tmp, 'check.mjs');
  writeFileSync(
    candScript,
    `#!/usr/bin/env node\nimport { readFileSync } from "node:fs";\nprocess.exit(readFileSync("value.txt", "utf8").trim() === "GOOD" ? 0 : 1);\n`,
    { mode: 0o755 },
  );
  const suitePath = join(scriptsDir, 'demo.suite.mjs');
  writeFileSync(
    suitePath,
    `export default {\n  targets: [{ id: 's', from: 'fixtures/sample', gitInit: true }],\n  probes: [{ id: 'p', run: [${JSON.stringify(process.execPath)}, '{cmd}'], on: ['s'], judge: 'expect', expect: { exit: 0 } }],\n  controls: [{ id: 'c', patch: 'scripts/controls/bad.patch', probe: 'p', on: 's', must: 'red' }],\n};\n`,
  );
  const outPath = join(tmp, 'report.json');
  const res = spawnSync(
    process.execPath,
    [join(REPO_ROOT, 'scripts', 'evidence-run.mjs'), '--suite', suitePath, '--cand', candScript, '--out', outPath],
    { encoding: 'utf8', timeout: 30_000 },
  );
  assert.equal(res.status, 0, `${res.stdout}\n${res.stderr}`);
  const report = JSON.parse(readFileSync(outPath, 'utf8'));
  assert.equal(report.schema, 'evidence-run.v1');
  assert.equal(report.verdict, 'pass');
  assert.equal(report.counts.pass, 2);
  assert.equal(report.counts.fail, 0);
});

test('#3711 + #3812: verify.evidence, verify.required_tiers, verify.external, and verify.perf coexist cleanly and human output reports executed evidence suites', async t => {
  const combined = parseVerifyConfig({
    verify: {
      test: 'node --test',
      required_tiers: ['adversarial'],
      evidence: {
        id: 'ev-cli',
        tier: 'adversarial',
        when: ['src/**'],
        targets: [{ id: 't1', from: 'fixtures/sample' }],
        probes: [{ id: 'p1', run: ['node', '-e', '0'], judge: 'expect', expect: { exit: 0 } }],
      },
      external: [{ id: 'e2e-cli', kind: 'cli', when: ['src/**'], run: 'node scripts/e2e.mjs' }],
      perf: [{ id: 'perf-cli', when: ['src/**'], run: 'node scripts/bench.mjs', metric: 'duration_ms', max_regression_pct: 15 }],
    },
  });
  assert.deepEqual(combined.errors, []);
  assert.equal(combined.evidence.length, 1);
  assert.equal(combined.external.length, 1);
  assert.equal(combined.perf.length, 1);
  assert.deepEqual(combined.requiredTiers, ['adversarial']);
  assert.equal(matchVerifyEvidence(combined, ['src/app.mjs']).length, 1);
  assert.equal(matchExternalChecks(combined, ['src/app.mjs']).length, 1);
  assert.equal(matchPerfChecks(combined, ['src/app.mjs']).length, 1);

  const dir = initGitRepo(t, 'pdd-3711-human-');
  const nodeBin = process.execPath;
  writeFiles(dir, {
    'package.json': `${JSON.stringify({ name: 'ev-human', type: 'module', scripts: { test: `${JSON.stringify(nodeBin)} -e "process.exit(1)"` } }, null, 2)}\n`,
    'pdd.json': `${JSON.stringify({
      verify: {
        test: `${JSON.stringify(nodeBin)} -e "process.exit(1)"`,
        evidence: {
          id: 'ev-smoke',
          tier: 'adversarial',
          when: ['src/**'],
          targets: [{ id: 'sample', from: 'fixtures/sample' }],
          probes: [{ id: 'p1', run: [nodeBin, '-e', 'console.log("OK")'], on: ['sample'], judge: 'expect', expect: { exit: 0, contains: 'OK' } }],
        },
      },
    }, null, 2)}\n`,
    'src/app.mjs': 'export const ok = true;\n',
    'fixtures/sample/readme.txt': 'hi\n',
  });
  commitAll(dir, 'base');
  execFileSync('git', ['checkout', '-q', '-b', 'feat/human'], { cwd: dir });
  writeFiles(dir, { 'src/app.mjs': 'export const ok = 2;\n' });
  commitAll(dir, 'change');

  // --focused with verify.evidence skips failing repo-wide verify.test and prints calm Evidence step line
  const textOut = makeSink();
  const res = await runProve({ cwd: dir, base: 'main', focused: true, verbose: true, json: false }, { stdout: textOut, stderr: makeSink() });
  assert.equal(res.exitCode, EXIT_PROVED, textOut.text);
  assert.match(textOut.text, /– Tests skipped \(--focused\)/);
  assert.match(textOut.text, /✓ Evidence 1 suite passed/);
  assert.match(textOut.text, /Proof tiers:.*adversarial run=Proved/);
  assert.match(textOut.text, /^Proved\.$/m);
});
