import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createServer } from 'node:http';
import { accessSync, constants, mkdirSync, mkdtempSync, realpathSync, rmSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { renderHelp, runPdd } from '../src/pdd-cli.mjs';
import { parseArgv, CommandInputError } from '../src/argument-parser.mjs';
import { proseSha256 } from '../src/runtime-seam.mjs';
import { inspectFormalFileBinding } from '../src/core/formal-verify.mjs';
import { runProve, EXIT_PROVED, EXIT_NOT_PROVED } from '../src/core/prove.mjs';
import { matchVerifyPaths, parseVerifyConfig } from '../src/core/verify-paths.mjs';
import { exportFormalVectors } from '../src/core/lint/vector-export.mjs';

const CHROME_PATH = [
  process.env.PDD_CHROME_PATH,
  '/usr/local/bin/chromium',
  '/usr/bin/google-chrome',
  '/usr/bin/chromium',
  '/usr/bin/chromium-browser',
  '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
].find(p => {
  try { if (p) { accessSync(p, constants.X_OK); return true; } } catch { /* unavailable */ }
  return false;
});

function makeSink() {
  let text = '';
  return { write(s) { text += String(s); }, get text() { return text; } };
}

function makeTempDir(t, prefix) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), prefix)));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function initGit(dir) {
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: dir });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd: dir });
  execFileSync('git', ['config', 'user.email', 'test@example.com'], { cwd: dir });
}

function commitAll(dir, msg = 'init') {
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-q', '-m', msg], { cwd: dir });
}

// ---------------------------------------------------------------------------
// Item 1 (#3826): non-.git / air-gapped folder fallback & --no-git
// ---------------------------------------------------------------------------

test('Item 1 (#3826): pdd lint auto-falls back outside .git, honors .gitignore, and supports --no-git guards', async t => {
  const dir = makeTempDir(t, 'pdd-nogit-');
  mkdirSync(join(dir, 'prompts'), { recursive: true });
  mkdirSync(join(dir, 'user_stories'), { recursive: true });
  mkdirSync(join(dir, 'ignored_dir', 'prompts'), { recursive: true });
  mkdirSync(join(dir, 'node_modules', 'pkg', 'prompts'), { recursive: true });

  writeFileSync(join(dir, '.gitignore'), 'ignored_dir/\n');
  writeFileSync(join(dir, 'prompts', 'calc.prompt.md'), '# Calc\n\nAdds two integers.\n\n## Dependencies\nNone.\n');
  writeFileSync(
    join(dir, 'user_stories', 'calc.md'),
    '# Calc\n\nAs a user, I want to add numbers.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n',
  );
  // Broken prompts inside ignored_dir and node_modules must be skipped cleanly.
  writeFileSync(join(dir, 'ignored_dir', 'prompts', 'bad.prompt.md'), '# Bad\n\n## Dependencies\n- [missing](./nope.prompt.md)\n');
  writeFileSync(join(dir, 'node_modules', 'pkg', 'prompts', 'bad.prompt.md'), '# Bad\n\n## Dependencies\n- [missing](./nope.prompt.md)\n');

  const out1 = makeSink(), err1 = makeSink();
  const code1 = await runPdd(['lint', '--json'], { cwd: dir, env: process.env, stdout: out1, stderr: err1 });
  assert.equal(code1, 0, `expected exit 0 outside git: stdout=${out1.text} stderr=${err1.text}`);
  const report1 = JSON.parse(out1.text);
  assert.equal(report1.ok, true);
  assert.equal(report1.problems.length, 0);

  // Adding a real broken link in prompts/ must be caught outside Git.
  writeFileSync(join(dir, 'prompts', 'broken.prompt.md'), '# Broken\n\n## Dependencies\n- [missing](./missing.prompt.md)\n');
  const out2 = makeSink(), err2 = makeSink();
  const code2 = await runPdd(['lint', '--json'], { cwd: dir, env: process.env, stdout: out2, stderr: err2 });
  assert.equal(code2, 1, `expected exit 1 on broken prompt outside git: stdout=${out2.text}`);
  const report2 = JSON.parse(out2.text);
  assert.equal(report2.ok, false);
  assert.ok(report2.problems.some(p => /missing\.prompt\.md/.test(p)), `expected missing.prompt.md finding, got: ${JSON.stringify(report2.problems)}`);

  // --no-git works explicitly and rejects incompatible --diff and --remote.
  rmSync(join(dir, 'prompts', 'broken.prompt.md'));
  const out3 = makeSink(), err3 = makeSink();
  assert.equal(await runPdd(['lint', '--no-git', '--json'], { cwd: dir, env: process.env, stdout: out3, stderr: err3 }), 0);

  const outDiff = makeSink(), errDiff = makeSink();
  assert.equal(await runPdd(['lint', '--no-git', '--diff'], { cwd: dir, env: process.env, stdout: outDiff, stderr: errDiff }), 2);
  assert.match(errDiff.text, /--no-git.*--diff/i);

  const outRem = makeSink(), errRem = makeSink();
  assert.equal(await runPdd(['lint', '--remote', '--no-git'], { cwd: dir, env: process.env, stdout: outRem, stderr: errRem }), 2);
  assert.match(errRem.text, /--no-git/i);
});

// ---------------------------------------------------------------------------
// Item 2 (#3827 & #3828): verify/*.sh exclusion, unwired multi-part, Python
// multi-line imports, cross-language subprocess & declared formal_targets
// ---------------------------------------------------------------------------

test('Item 2 (#3827): pdd prove excludes verify/*.sh and honors unwired single-surface & integration_exclude_parts', async t => {
  const repo = makeTempDir(t, 'pdd-prove-3827-');
  initGit(repo);
  mkdirSync(join(repo, 'product'), { recursive: true });
  mkdirSync(join(repo, 'runtime', 'src'), { recursive: true });
  mkdirSync(join(repo, 'web', 'src'), { recursive: true });
  mkdirSync(join(repo, 'api', 'src'), { recursive: true });
  mkdirSync(join(repo, 'verify'), { recursive: true });
  mkdirSync(join(repo, 'test'), { recursive: true });

  // 3 parts: web <-> api are wired in Boundaries; runtime is an unwired standalone part.
  writeFileSync(join(repo, 'product', 'plan.md'), [
    '# Product Plan',
    '',
    '## Parts',
    '| Part | Folder |',
    '| --- | --- |',
    '| runtime | runtime |',
    '| web | web |',
    '| api | api |',
    '',
    '## Boundaries',
    '| From | To | Contract |',
    '| --- | --- | --- |',
    '| web | api | HTTP API |',
    '',
  ].join('\n'));
  writeFileSync(join(repo, 'runtime', 'src', 'engine.mjs'), 'export const answer = () => 42;\n');
  writeFileSync(join(repo, 'web', 'src', 'app.mjs'), 'export const ui = () => "ok";\n');
  writeFileSync(join(repo, 'api', 'src', 'srv.mjs'), 'export const srv = () => "ok";\n');
  writeFileSync(join(repo, 'verify', 'check.sh'), '#!/bin/sh\nexit 0\n');
  writeFileSync(join(repo, 'verify', 'helper.sh'), '#!/bin/sh\nexit 0\n');
  writeFileSync(join(repo, 'test', 'runtime.test.mjs'), 'import assert from "node:assert/strict"; import { answer } from "../runtime/src/engine.mjs"; assert.equal(answer(), 42);\n');
  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({
    verify: {
      test: 'node test/runtime.test.mjs',
      paths: [
        { id: 'runtime-unit', name: 'Runtime unit', when: ['runtime/**'], run: 'sh verify/check.sh' },
        { id: 'web-api-int', name: 'Web+API integration', scope: 'integration', when: ['web/**', 'api/**'], run: 'sh verify/check.sh' },
      ],
    },
  }, null, 2) + '\n');
  commitAll(repo, 'base');

  // Modify runtime/src/engine.mjs AND unreferenced verify/helper.sh — verify/helper.sh must NOT appear
  // as an uncovered surface, and touching only unwired part `runtime` must NOT trigger multi-part-integration-not-executed.
  writeFileSync(join(repo, 'runtime', 'src', 'engine.mjs'), 'export const answer = () => 42; // updated\n');
  writeFileSync(join(repo, 'verify', 'helper.sh'), '#!/bin/sh\n# helper script edit\nexit 0\n');

  const out = makeSink(), err = makeSink();
  const res = await runProve({ cwd: repo, base: 'main', json: true }, { stdout: out, stderr: err, env: process.env });
  assert.equal(res.exitCode, EXIT_PROVED, `expected Proved: stdout=${out.text} stderr=${err.text}`);
  const payload = JSON.parse(out.text);
  assert.ok(!payload.changedSurfaces.includes('verify/helper.sh'), `verify/helper.sh leaked into changedSurfaces: ${JSON.stringify(payload.changedSurfaces)}`);
  assert.deepEqual(payload.notProvedReasons, []);

  // Touching wired part `web` without an integration recipe covering `web` fails closed unless excluded.
  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({
    verify: {
      test: 'node test/runtime.test.mjs',
      paths: [
        { id: 'web-unit', name: 'Web unit', when: ['web/**'], run: 'sh verify/check.sh' },
      ],
    },
  }, null, 2) + '\n');
  commitAll(repo, 'no-integration');
  writeFileSync(join(repo, 'web', 'src', 'app.mjs'), 'export const ui = () => "updated";\n');

  const outWired = makeSink(), errWired = makeSink();
  const resWired = await runProve({ cwd: repo, base: 'HEAD', json: true }, { stdout: outWired, stderr: errWired, env: process.env });
  assert.equal(resWired.exitCode, EXIT_NOT_PROVED, `wired multi-part without integration must be Not proved: ${outWired.text}`);

  // Add verify.integration_exclude_parts: ["web"] to trusted base config -> exempts web cleanly.
  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({
    verify: {
      test: 'node test/runtime.test.mjs',
      integration_exclude_parts: ['web'],
      paths: [
        { id: 'web-unit', name: 'Web unit', when: ['web/**'], run: 'sh verify/check.sh' },
      ],
    },
  }, null, 2) + '\n');
  commitAll(repo, 'exclude-web');
  writeFileSync(join(repo, 'web', 'src', 'app.mjs'), 'export const ui = () => "excluded";\n');

  const outExcl = makeSink(), errExcl = makeSink();
  const resExcl = await runProve({ cwd: repo, base: 'HEAD', json: true }, { stdout: outExcl, stderr: errExcl, env: process.env });
  assert.equal(resExcl.exitCode, EXIT_PROVED, `excluded part should pass: ${outExcl.text}`);
});

test('Item 2 (#3827): verify.paths[].run never exempts production entrypoints (bin/src) and normalizes ./ in formal_targets', () => {
  const cfg = parseVerifyConfig({
    verify: {
      paths: [
        {
          id: 'smoke',
          when: ['src/**'],
          run: 'node bin/app.mjs --smoke && python3 src/cli.py --check && sh scripts/verify-smoke.sh',
        },
      ],
      formal_targets: ['./src/policy.mjs', 'src/policy.mjs'],
    },
    formal: {
      target_files: ['./lib/rules.py'],
    },
  });
  assert.deepEqual(cfg.errors, []);
  assert.deepEqual(cfg.formalTargets, ['src/policy.mjs', 'lib/rules.py']);

  const matched = matchVerifyPaths(cfg, ['bin/app.mjs', 'src/cli.py', 'scripts/verify-smoke.sh']);
  assert.ok(matched.changedSurfaces.includes('bin/app.mjs'), `bin/app.mjs must stay in changedSurfaces: ${JSON.stringify(matched)}`);
  assert.ok(matched.unmappedSurfaces.includes('bin/app.mjs'), `bin/app.mjs must remain unmapped: ${JSON.stringify(matched)}`);
  assert.ok(matched.changedSurfaces.includes('src/cli.py'), `src/cli.py must stay in changedSurfaces: ${JSON.stringify(matched)}`);
  assert.ok(!matched.changedSurfaces.includes('scripts/verify-smoke.sh'), `dedicated harness should stay excluded: ${JSON.stringify(matched)}`);

  // If a verify harness script is explicitly matched by a recipe's `when` glob, it is not stripped either.
  const explicitCfg = parseVerifyConfig({
    verify: {
      paths: [
        { id: 'scripts', when: ['scripts/**'], run: 'sh scripts/verify-smoke.sh' },
      ],
    },
  });
  const explicitMatch = matchVerifyPaths(explicitCfg, ['scripts/verify-smoke.sh']);
  assert.ok(explicitMatch.changedSurfaces.includes('scripts/verify-smoke.sh'));

  // Traversal and empty ./ paths in formal_targets still fail closed.
  const bad = parseVerifyConfig({
    verify: {
      integration_exclude_parts: 'not-an-array',
      formal_targets: ['./../escape.mjs'],
    },
  });
  assert.ok(bad.errors.some(e => e.includes('integration_exclude_parts')), JSON.stringify(bad.errors));
  assert.ok(bad.errors.some(e => e.includes('formal_targets')), JSON.stringify(bad.errors));
});

test('Item 2 (#3828): formal code-binding handles multi-line Python imports, cross-language subprocesses, and declared formal_targets', t => {
  const repo = makeTempDir(t, 'pdd-formal-3828-');
  mkdirSync(join(repo, 'src', 'calc'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });

  writeFileSync(join(repo, 'src', 'calc', '__init__.py'), '');
  writeFileSync(join(repo, 'src', 'calc', 'core.py'), 'def add(a, b):\n    return a + b\n');
  writeFileSync(join(repo, 'tests', 'test_multiline_formal.py'), [
    'from calc.core import (',
    '    add,',
    ')',
    '',
    'def test_commutative():',
    '    for a in range(5):',
    '        assert add(a, 1) == add(1, a)',
  ].join('\n'));
  writeFileSync(join(repo, 'tests', 'test_backslash_formal.py'), [
    'from calc.core import \\',
    '    add',
    'def test_id():',
    '    assert add(0, 5) == 5',
  ].join('\n'));
  writeFileSync(join(repo, 'tests', 'cross_lang.formal.test.mjs'), [
    'import { spawnSync } from "node:child_process";',
    'const r = spawnSync("python3", ["src/calc/core.py"], { encoding: "utf8" });',
    'if (r.status !== 0) throw new Error("fail");',
  ].join('\n'));
  writeFileSync(join(repo, 'tests', 'declared_only.formal.test.mjs'), [
    '// Declared target binding via pdd.json verify.formal_targets',
    'console.log("ok");',
  ].join('\n'));

  const allRepoFiles = [
    'src/calc/__init__.py',
    'src/calc/core.py',
    'tests/test_multiline_formal.py',
    'tests/test_backslash_formal.py',
    'tests/cross_lang.formal.test.mjs',
    'tests/declared_only.formal.test.mjs',
  ];

  const multi = inspectFormalFileBinding({ root: repo, filePath: 'tests/test_multiline_formal.py', allRepoFiles });
  assert.equal(multi.codeBound, true, JSON.stringify(multi));
  assert.ok(multi.importedProductionModules.includes('src/calc/core.py'), JSON.stringify(multi));

  const bslash = inspectFormalFileBinding({ root: repo, filePath: 'tests/test_backslash_formal.py', allRepoFiles });
  assert.equal(bslash.codeBound, true, JSON.stringify(bslash));
  assert.ok(bslash.importedProductionModules.includes('src/calc/core.py'), JSON.stringify(bslash));

  const subproc = inspectFormalFileBinding({ root: repo, filePath: 'tests/cross_lang.formal.test.mjs', allRepoFiles });
  assert.equal(subproc.codeBound, true, JSON.stringify(subproc));
  assert.ok(subproc.importedProductionModules.includes('src/calc/core.py'), JSON.stringify(subproc));

  const declared = inspectFormalFileBinding({ root: repo, filePath: 'tests/declared_only.formal.test.mjs', allRepoFiles, declaredTargets: ['src/calc/core.py'] });
  assert.equal(declared.codeBound, true, JSON.stringify(declared));
  assert.ok(declared.importedProductionModules.includes('src/calc/core.py'), JSON.stringify(declared));
});

// ---------------------------------------------------------------------------
// Item 3 (#3825): pdd vector export --help schema docs, visibility, $step chain
// ---------------------------------------------------------------------------

test('Item 3 (#3825): vector export is in root help, --help documents pdd.formal-vectors.v1, and --split preserves $step chains', t => {
  const rootHelp = renderHelp([]);
  assert.ok(rootHelp.includes('pdd vector export'), 'root help must expose pdd vector export');

  const vecHelp = renderHelp(['vector', 'export']);
  assert.match(vecHelp, /pdd\.formal-vectors\.v1/);
  assert.match(vecHelp, /initial_world/);
  assert.match(vecHelp, /\$step/);
  for (const line of vecHelp.split('\n')) {
    assert.ok(line.length <= 80, `vector export --help line exceeds 80 chars (${line.length}): ${line}`);
  }

  const storySource = '# Cart\n\n## Acceptance criteria\n\n1. Cart tracks items.\n';

  // 1) Stateful spec with 0 $step refs emits a non-blocking warning.
  const statelessWarnRes = exportFormalVectors({
    schema_version: 'pdd.formal-vectors.v1',
    kind: 'stateful',
    story_path: 'user_stories/cart.md',
    entry_path: 'prompts/cart.prompt.md',
    cases: [
      { id: 's1', op: 'add', input: { qty: 1 }, expect: { '/ok': true } },
      { id: 's2', op: 'add', input: { qty: 2 }, expect: { '/ok': true } },
    ],
  }, { storySource });
  assert.equal(statelessWarnRes.ok, true, JSON.stringify(statelessWarnRes));
  assert.ok(statelessWarnRes.warnings.some(w => /\$step/.test(w)), `expected $step warning, got: ${JSON.stringify(statelessWarnRes.warnings)}`);

  // 2) 18 cases where steps 15 and 16 form a $step chain -> --split keeps s15 & s16 together in the same chunk!
  const cases = [];
  for (let i = 1; i <= 18; i++) {
    const id = `s${i}`;
    const input = i === 16 ? { prev: { $step: 's15#/id' } } : { n: i };
    cases.push({ id, op: 'step_op', input, expect: { '/ok': true } });
  }
  const splitRes = exportFormalVectors({
    schema_version: 'pdd.formal-vectors.v1',
    story_path: 'user_stories/cart.md',
    entry_path: 'prompts/cart.prompt.md',
    cases,
  }, { outputBasePath: 'tests/cart.json', split: true, maxSteps: 15, storySource });
  assert.equal(splitRes.ok, true, JSON.stringify(splitRes));
  assert.equal(splitRes.files.length, 2);
  const chunkWithS16 = splitRes.files.find(f => f.doc.steps.some(s => s.id === 's16'));
  assert.ok(chunkWithS16.doc.steps.some(s => s.id === 's15'), 's15 and s16 must stay in the same chunk to preserve $step chain');

  // 3) Single $step chain longer than maxSteps fails closed with step-chain-exceeds-max-steps.
  const longChain = Array.from({ length: 5 }, (_, idx) => ({
    id: `c${idx + 1}`,
    op: 'step_op',
    input: idx === 0 ? { n: 1 } : { prev: { $step: `c${idx}#/v` } },
    expect: { '/ok': true },
  }));
  const tooLong = exportFormalVectors({
    schema_version: 'pdd.formal-vectors.v1',
    story_path: 'user_stories/cart.md',
    entry_path: 'prompts/cart.prompt.md',
    cases: longChain,
  }, { outputBasePath: 'tests/cart.json', split: true, maxSteps: 3, storySource });
  assert.equal(tooLong.ok, false);
  assert.equal(tooLong.refusal?.code, 'step-chain-exceeds-max-steps');
});

// ---------------------------------------------------------------------------
// Item 4 (#3821 & #3823): offline lint preflight parity & --screen --full-page
// ---------------------------------------------------------------------------

test('Item 4 (#3821): offline pdd lint catches interface-stale prose_sha256, invalid integer_relation AST, and nested missing story_path', async t => {
  const dir = makeTempDir(t, 'pdd-lint-3821-');
  mkdirSync(join(dir, 'prompts'), { recursive: true });
  mkdirSync(join(dir, 'user_stories'), { recursive: true });
  mkdirSync(join(dir, 'tests'), { recursive: true });
  mkdirSync(join(dir, 'runtime', 'user_stories'), { recursive: true });
  mkdirSync(join(dir, 'runtime', 'tests'), { recursive: true });

  const makePrompt = (body, sha) => [
    '# Invoice',
    '',
    body,
    '',
    '## Dependencies',
    'None.',
    '',
    '<details><summary>Runtime interface</summary>',
    '',
    '```json',
    JSON.stringify({
      status: 'draft',
      prose_sha256: sha,
      entries: [{ operation: 'calc', input_schema: { type: 'object' }, result_schema: { type: 'object' }, errors: [] }],
      calls: [],
      resources: [],
      limits: { max_steps: 1, max_model_calls: 1 },
    }, null, 2),
    '```',
    '</details>',
    '',
  ].join('\n');

  const baseBody = 'Computes exact integer totals.';
  const realSha = proseSha256(makePrompt(baseBody, '0'.repeat(64)));

  // 1) Stale prose_sha256 + bad integer_relation + nested scenario without story_path
  writeFileSync(join(dir, 'prompts', 'invoice.prompt.md'), makePrompt(baseBody, 'a'.repeat(64)));
  writeFileSync(join(dir, 'user_stories', 'invoice.md'), '# Invoice\n\n## Acceptance criteria\n\n1. Total equals subtotal + 1.\n');
  writeFileSync(join(dir, 'tests', 'invoice.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/invoice.md',
    criteria: [{ id: 'AC1', text: 'Total equals subtotal + 1.' }],
    initial_world: {},
    steps: [{
      step_id: 's1',
      entry_path: 'prompts/invoice.prompt.md',
      operation: 'calc',
      input: {},
      checks: [{
        criterion_id: 'AC1',
        target: 'result',
        path: '',
        op: 'integer_relation',
        value: {
          compare: 'eq',
          left: { sum: [{ field: 'subtotal' }, { integer: 1 }] },
          right: { field: '/total' },
        },
      }],
    }],
  }, null, 2));
  writeFileSync(join(dir, 'runtime', 'user_stories', 'nested.md'), '# Nested\n\n## Acceptance criteria\n\n1. Works.\n');
  writeFileSync(join(dir, 'runtime', 'tests', 'nested.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    criteria: [{ id: 'AC1', text: 'Works.' }],
    initial_world: {},
    steps: [{
      step_id: 's1',
      entry_path: 'prompts/invoice.prompt.md',
      operation: 'calc',
      input: {},
      checks: [{ criterion_id: 'AC1', target: 'result', path: '/ok', op: 'equals', value: true }],
    }],
  }, null, 2));
  // Nested Short JSON scenario (primary authoring format) omitting story_path must ALSO trigger pdd-no-story.
  writeFileSync(join(dir, 'runtime', 'user_stories', 'nested_short.md'), '# Nested Short\n\n## Acceptance criteria\n\n1. Short works.\n');
  writeFileSync(join(dir, 'runtime', 'tests', 'nested_short.json'), JSON.stringify({
    entry_path: 'prompts/invoice.prompt.md',
    steps: [{
      id: 's1',
      op: 'calc',
      input: {},
      checks: [['AC1', 'result', '/ok', '=', true]],
    }],
  }, null, 2));

  const outBad = makeSink(), errBad = makeSink();
  const codeBad = await runPdd(['lint', '--json'], { cwd: dir, env: process.env, stdout: outBad, stderr: errBad });
  assert.equal(codeBad, 1, `expected exit 1 on preflight parity defects: ${outBad.text}`);
  const badRep = JSON.parse(outBad.text);
  assert.ok(badRep.problems.some(p => /interface-stale/.test(p)), `missing interface-stale: ${JSON.stringify(badRep.problems)}`);
  assert.ok(badRep.problems.some(p => /integer_relation/.test(p)), `missing integer_relation: ${JSON.stringify(badRep.problems)}`);
  assert.ok(badRep.problems.some(p => /runtime\/tests\/nested\.json.*pdd-no-story/.test(p)), `missing compiled pdd-no-story: ${JSON.stringify(badRep.problems)}`);
  assert.ok(badRep.problems.some(p => /runtime\/tests\/nested_short\.json.*pdd-no-story/.test(p)), `missing Short JSON pdd-no-story: ${JSON.stringify(badRep.problems)}`);

  // 2) Fix all four -> offline pdd lint passes cleanly!
  writeFileSync(join(dir, 'prompts', 'invoice.prompt.md'), makePrompt(baseBody, realSha));
  writeFileSync(join(dir, 'tests', 'invoice.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/invoice.md',
    criteria: [{ id: 'AC1', text: 'Total equals subtotal + 1.' }],
    initial_world: {},
    steps: [{
      step_id: 's1',
      entry_path: 'prompts/invoice.prompt.md',
      operation: 'calc',
      input: {},
      checks: [{
        criterion_id: 'AC1',
        target: 'result',
        path: '',
        op: 'integer_relation',
        value: {
          compare: 'eq',
          left: { sum: [{ field: '/subtotal' }, { integer: '1' }] },
          right: { field: '/total' },
        },
      }],
    }],
  }, null, 2));
  writeFileSync(join(dir, 'runtime', 'tests', 'nested.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'runtime/user_stories/nested.md',
    criteria: [{ id: 'AC1', text: 'Works.' }],
    initial_world: {},
    steps: [{
      step_id: 's1',
      entry_path: 'prompts/invoice.prompt.md',
      operation: 'calc',
      input: {},
      checks: [{ criterion_id: 'AC1', target: 'result', path: '/ok', op: 'equals', value: true }],
    }],
  }, null, 2));
  writeFileSync(join(dir, 'runtime', 'tests', 'nested_short.json'), JSON.stringify({
    story_path: 'runtime/user_stories/nested_short.md',
    entry_path: 'prompts/invoice.prompt.md',
    steps: [{
      id: 's1',
      op: 'calc',
      input: {},
      checks: [['AC1', 'result', '/ok', '=', true]],
    }],
  }, null, 2));

  const outOk = makeSink(), errOk = makeSink();
  const codeOk = await runPdd(['lint', '--json'], { cwd: dir, env: process.env, stdout: outOk, stderr: errOk });
  assert.equal(codeOk, 0, `expected exit 0 after fixes: ${outOk.text} ${errOk.text}`);
});

test('Item 4 (#3823): pdd test --screen --full-page inspects scrollable below-fold parts and SVG <line>, and rejects --full-page without --screen', async t => {
  const dir = makeTempDir(t, 'pdd-screen-3823-');

  // --full-page without --screen must fail with exit 2 without opening Chrome.
  const outBad = makeSink(), errBad = makeSink();
  const codeBad = await runPdd(['test', '--full-page'], { cwd: dir, env: process.env, stdout: outBad, stderr: errBad });
  assert.equal(codeBad, 2);
  assert.match(errBad.text, /--screen/);

  const chrome = CHROME_PATH;
  if (!chrome) { t.diagnostic('SKIP #3823 browser checks: Chrome/Chromium unavailable (set PDD_CHROME_PATH)'); return; }

  const drawingPath = join(dir, 'tall.ui.svg');
  writeFileSync(drawingPath, [
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 1200">',
    '  <rect id="header" x="20" y="20" width="360" height="80" fill="#222"/>',
    '  <text x="40" y="65" fill="#fff">TOP</text>',
    '  <line id="divider" x1="20" y1="600" x2="380" y2="600" stroke="#111" stroke-width="4"/>',
    '  <rect id="footer" x="20" y="1080" width="360" height="80" fill="#222"/>',
    '  <text x="40" y="1125" fill="#fff">BOTTOM</text>',
    '</svg>',
  ].join('\n'));

  const html = [
    '<!doctype html><html><body style="margin:0;position:relative;width:400px;height:1200px;background:#fff">',
    '<div id="header" style="position:absolute;left:20px;top:20px;width:360px;height:80px;background:#222;color:#fff;padding:24px 20px;box-sizing:border-box">TOP</div>',
    '<svg style="position:absolute;left:0;top:0;width:400px;height:1200px;overflow:visible" viewBox="0 0 400 1200"><line id="divider" x1="20" y1="600" x2="380" y2="600" stroke="#111" stroke-width="4"/></svg>',
    '<div id="footer" style="position:absolute;left:20px;top:1080px;width:360px;height:80px;background:#222;color:#fff;padding:24px 20px;box-sizing:border-box">BOTTOM</div>',
    '</body></html>',
  ].join('');

  const fixtureDir = join(import.meta.dirname, 'fixtures/screen-compare');
  const longHtml = readFileSync(join(fixtureDir, 'long-mobile.html'));
  writeFileSync(join(dir, 'long-mobile.ui.svg'), readFileSync(join(fixtureDir, 'long-mobile.ui.svg')));
  const server = createServer((req, res) => {
    res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
    res.end(req.url === '/long' ? longHtml : html);
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  t.after(() => new Promise(done => { server.closeAllConnections(); server.close(done); }));

  const outOk = makeSink(), errOk = makeSink();
  const codeOk = await runPdd(
    ['test', '--screen', `http://127.0.0.1:${server.address().port}/`, '--drawing', 'tall.ui.svg', '--full-page', '--json'],
    { cwd: dir, env: { ...process.env, PDD_CHROME_PATH: chrome, PDD_RUNTIME_URL: 'invalid-offline', PDD_STATE_DIR: dir }, stdout: outOk, stderr: errOk },
  );
  assert.equal(codeOk, 0, `expected --full-page pass: stdout=${outOk.text} stderr=${errOk.text}`);
  const rep = JSON.parse(outOk.text);
  assert.equal(rep.passed, true);
  assert.equal(rep.rows.find(r => r.part === '#divider')?.status, 'pass');
  assert.equal(rep.rows.find(r => r.part === '#footer')?.status, 'pass');

  const outLong = makeSink(), errLong = makeSink();
  const codeLong = await runPdd(
    ['test', '--screen', `http://127.0.0.1:${server.address().port}/long`, '--drawing', 'long-mobile.ui.svg', '--full-page', '--look', '--json'],
    { cwd: dir, env: { ...process.env, PDD_CHROME_PATH: chrome, PDD_RUNTIME_URL: 'invalid-offline', PDD_STATE_DIR: dir }, stdout: outLong, stderr: errLong },
  );
  const longReport = JSON.parse(outLong.text);
  assert.equal(longReport.rows.find(r => r.part === '#header look')?.status, 'look', outLong.text);
  assert.equal(codeLong, 1, errLong.text || outLong.text);
  assert.equal(longReport.rows.find(r => r.part === '#footer')?.status, 'region', outLong.text);
});

// ---------------------------------------------------------------------------
// Item 5 (#3829): --maintenance-timeout and --fail-fast CLI parser & help
// ---------------------------------------------------------------------------

test('Item 5 (#3829): --maintenance-timeout and --fail-fast are parsed, bounded, documented, and rejected on offline lint', async t => {
  // Parser acceptance across test, remote lint, and direct Try
  assert.deepEqual(
    parseArgv(['test', '--maintenance-timeout', '30', '--fail-fast']).options,
    { '--maintenance-timeout': '30', '--fail-fast': true },
  );
  assert.deepEqual(
    parseArgv(['test', '--maintenance-timeout', '0']).options,
    { '--maintenance-timeout': '0' },
  );
  assert.deepEqual(
    parseArgv(['lint', '--remote', '--maintenance-timeout', '45', '--fail-fast']).options,
    { '--lint': true, '--remote': true, '--maintenance-timeout': '45', '--fail-fast': true },
  );
  assert.deepEqual(
    parseArgv(['.', '--maintenance-timeout', '15', '--fail-fast']).options,
    { '--maintenance-timeout': '15', '--fail-fast': true },
  );

  // Bounds and bad values fail closed in argument parser
  for (const bad of [
    ['test', '--maintenance-timeout', '-1'],
    ['test', '--maintenance-timeout', '86401'],
    ['test', '--maintenance-timeout', 'abc'],
    ['test', '--fail-fast=yes'],
  ]) {
    assert.throws(() => parseArgv(bad), CommandInputError, `expected reject for ${bad.join(' ')}`);
  }

  // Offline pdd lint rejects --maintenance-timeout and --fail-fast cleanly with exit 2
  const dir = makeTempDir(t, 'pdd-maint-3829-');
  for (const args of [['lint', '--fail-fast'], ['lint', '--maintenance-timeout', '10']]) {
    const out = makeSink(), err = makeSink();
    const code = await runPdd(args, { cwd: dir, env: process.env, stdout: out, stderr: err });
    assert.equal(code, 2, `expected exit 2 for ${args.join(' ')}`);
    assert.match(err.text, /--remote/);
  }

  // Help surface exposes both flags in --help --all
  for (const argv of [['test', '--help', '--all'], ['lint', '--help', '--all'], ['.', '--help', '--all']]) {
    const out = makeSink(), err = makeSink();
    const code = await runPdd(argv, { cwd: dir, env: process.env, stdout: out, stderr: err });
    assert.equal(code, 0, `${argv.join(' ')} stderr=${err.text}`);
    assert.match(out.text, /--maintenance-timeout/, `help ${argv.join(' ')} missing --maintenance-timeout`);
    assert.match(out.text, /--fail-fast/, `help ${argv.join(' ')} missing --fail-fast`);
  }
});
