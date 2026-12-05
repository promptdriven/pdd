import '../../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { performance } from 'node:perf_hooks';
import { compileGlobMatcher } from '../../../src/shared/glob-match.mjs';
import { loadProjectLintConfig } from '../../../src/core/lint/project-config.mjs';

test('linear DP glob matcher caps >12 wildcards and runs O(P*S) with zero backtracking', () => {
  assert.equal(compileGlobMatcher('*a*a*a*a*a*a*a*a*a*a*a*a*'), null, '>12 wildcards rejected');
  assert.equal(compileGlobMatcher('a'.repeat(300)), null, '>256 chars rejected');

  const stressGlob = compileGlobMatcher('*a*a*a*a*a*a*a*a*a*a');
  assert.ok(stressGlob, '10-wildcard glob compiles');
  assert.equal(stressGlob.test('aaaaaaaaaa'), true);
  const t0 = performance.now();
  assert.equal(stressGlob.test(`${'a'.repeat(500)}!`), false);
  const ms = performance.now() - t0;
  assert.ok(ms < 50, `linear DP glob must finish in <50ms, took ${ms.toFixed(1)}ms`);

  // ** matches 0 or more path segments cleanly.
  const deep = compileGlobMatcher('src/**/*.mjs');
  assert.equal(deep.test('src/app.mjs'), true);
  assert.equal(deep.test('src/core/lint/app.mjs'), true);
  assert.equal(deep.test('test/app.mjs'), false);
});

test('project-config loads pdd.json lint.rules, lint.scenario, lint.disable compatibility, ignores removed legacy keys with a 1-line note, and rejects invalid config/JSON', t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-lint-cfg-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));

  writeFileSync(
    join(dir, 'pdd.json'),
    JSON.stringify({
      lint: {
        commands: ['echo ignored'],
        mutation_command: 'echo ignored',
        disable: ['prompt-dependency-cycle'],
        rules: {
          'prompt-missing-title': 'error',
        },
        scenario: {
          max_steps: 20,
          max_world_bytes: 32768,
        },
      },
    }),
  );

  const cfg = loadProjectLintConfig(dir);
  assert.equal(cfg.configured, true);
  assert.deepEqual(cfg.configErrors, []);
  assert.equal(cfg.ruleSeverities.get('prompt-missing-title'), 'error');
  assert.equal(cfg.disabledRules.has('prompt-dependency-cycle'), true);
  assert.equal(cfg.scenarioConfig.maxSteps, 20);
  assert.equal(cfg.scenarioConfig.maxWorldBytes, 32768);
  assert.ok(cfg.notes.some(n => n.includes('lint.commands')), JSON.stringify(cfg.notes));
  assert.ok(cfg.notes.some(n => n.includes('lint.mutation_command')), JSON.stringify(cfg.notes));

  const badSev = loadProjectLintConfig({
    lint: { rules: { 'prompt-missing-title': 'fatal' } },
  });
  assert.ok(badSev.configErrors.some(e => e.code === 'lint-config-invalid'));

  const badJsonDir = mkdtempSync(join(tmpdir(), 'pdd-lint-badjson-'));
  t.after(() => rmSync(badJsonDir, { recursive: true, force: true }));
  writeFileSync(join(badJsonDir, 'pdd.json'), '{ "lint": ');
  const badJsonCfg = loadProjectLintConfig(badJsonDir);
  assert.ok(badJsonCfg.jsonErrors.some(e => e.code === 'invalid-json'));

  const outside = join(dir, 'outside.json');
  writeFileSync(outside, '{"lint":{}}');
  const symDir = mkdtempSync(join(tmpdir(), 'pdd-lint-sym-'));
  t.after(() => rmSync(symDir, { recursive: true, force: true }));
  symlinkSync(outside, join(symDir, 'pdd.json'));
  const symCfg = loadProjectLintConfig(symDir);
  assert.ok(symCfg.configErrors.some(e => e.detail.includes('symlink')));
});
