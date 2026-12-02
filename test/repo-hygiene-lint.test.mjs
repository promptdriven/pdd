import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { runPdd } from '../src/pdd-cli.mjs';
import {
  lintPromptStructure,
  lintRepoProject,
  loadProjectLintConfig,
  stripPromptMetadata,
} from '../src/repo-hygiene-lint.mjs';
import { runCheck } from '../src/runtime-seam.mjs';
import { lintStories, lintStory } from '../src/story-lint.mjs';
import { fakeRuntime, harbor, portsFor, sink, TOKEN } from './helpers/runtime-fake.mjs';

test('3453 lintStory checks missing acceptance criteria while keeping valid Stories clean', () => {
  const noHeading = '# Export receipt\n\nAs a shop owner, I want a receipt PDF, so that I can file taxes.\n';
  const resNoHeading = lintStory(noHeading, { path: 'user_stories/no-heading.md' });
  assert.equal(resNoHeading.ok, false);
  assert.ok(resNoHeading.problems.some(p => p.line === 1 && p.code === 'story-missing-criteria'));

  const emptyCriteria = [
    '# Export receipt',
    '',
    'As a shop owner, I want a receipt PDF, so that I can file taxes.',
    '',
    '## Acceptance criteria',
    '',
    '## Rules to check',
    '',
    '- Totals match line items.',
  ].join('\n');
  const resEmpty = lintStory(emptyCriteria, { path: 'user_stories/empty-ac.md' });
  assert.equal(resEmpty.ok, false);
  assert.ok(resEmpty.problems.some(p => p.code === 'story-missing-criteria'));

  const sixBullets = [
    '# Export receipt',
    '',
    'As a shop owner, I want a receipt summary, so that I can reconcile daily sales.',
    '',
    '## Acceptance criteria',
    '',
    ...Array.from({ length: 6 }, (_, i) => `- AC${i + 1}: Summary row ${i + 1} prints "$${i + 1}.00"\n  with two decimal places.`),
  ].join('\n');
  assert.equal(lintStory(sixBullets, { path: 'user_stories/six.md' }).ok, true);
  assert.equal(lintStories([{ path: 'user_stories/six.md', text: sixBullets }]).ok, true);
  assert.equal(lintStories([{ path: 'user_stories/no-heading.md', text: noHeading }], { criteriaHygiene: true }).ok, false);
});

test('3453 pdd lint --local emits advisory structural warnings with exit code 0, honors Story scope and preserves port overrides', async t => {
  const scratch = mkdtempSync(join(tmpdir(), 'pdd-hygiene-3453-'));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));

  const repo = join(scratch, 'repo');
  const home = join(scratch, 'home');
  const state = join(scratch, 'state');
  for (const dir of [home, state, join(repo, 'prompts'), join(repo, 'src'), join(repo, 'user_stories'), join(repo, 'tests'), join(repo, 'test')]) {
    mkdirSync(dir, { recursive: true });
  }

  writeFileSync(join(repo, 'prompts/clean.prompt.md'), '# Clean order\n\nOwn `src/clean.mjs`. Compute order total in cents.\n\n## Dependencies\n\nNone.\n');
  writeFileSync(join(repo, 'src/clean.mjs'), '// Generated from prompts/clean.prompt.md\nexport const clean = () => 100;\n');
  writeFileSync(join(repo, 'user_stories/clean-order.md'), '# Clean order\n\nAs a customer, I want my order total in cents, so that I know the price.\n\n## Acceptance criteria\n\n1. Ordering 1 item returns 100 cents.\n');
  writeFileSync(
    join(repo, 'tests/clean-order.json'),
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/clean-order.md',
      criteria: [{ id: 'AC1', text: 'Ordering 1 item returns 100 cents.' }],
      initial_world: {},
      steps: [{
        step_id: 's1',
        entry_path: 'prompts/clean.prompt.md',
        operation: 'clean',
        input: {},
        checks: [{ criterion_id: 'AC1', target: 'result', path: '', op: 'equals', value: 100 }],
      }],
    }, null, 2) + '\n',
  );

  writeFileSync(join(repo, 'prompts/missing-title.prompt.md'), 'Own `src/missing-title.mjs` without a top heading.\n');
  writeFileSync(join(repo, 'src/missing-title.mjs'), '// Generated from prompts/missing-title.prompt.md\nexport const missing = () => [];\n');

  execFileSync('git', ['init', '-q'], { cwd: repo });
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', 'commit', '-q', '-m', 'init'], { cwd: repo });

  const env = { HOME: home, PDD_STATE_DIR: state, PDD_RUNTIME_URL: 'invalid' };

  const jsonOut = sink(), jsonErr = sink();
  const exitJson = await runPdd(['lint', '--local', '--json'], { cwd: repo, env, stdout: jsonOut, stderr: jsonErr });
  assert.equal(exitJson, 0, jsonErr.text);
  const parsed = JSON.parse(jsonOut.text);
  assert.equal(parsed.exit_code, 0);
  assert.deepEqual(parsed.problems, []);
  assert.ok(parsed.warnings.some(w => w.startsWith('Warning:') && w.includes('prompts/missing-title.prompt.md:1') && w.includes('[prompt-missing-title]')));

  const txtOut = sink(), txtErr = sink();
  const exitTxt = await runPdd(['lint', '--local'], { cwd: repo, env, stdout: txtOut, stderr: txtErr });
  assert.equal(exitTxt, 0, txtErr.text);
  assert.match(txtOut.text, /Warning:.*prompts\/missing-title\.prompt\.md:1/);

  const scopedOut = sink(), scopedErr = sink();
  const exitScoped = await runPdd(['lint', '--local', 'clean-order', '--json'], { cwd: repo, env, stdout: scopedOut, stderr: scopedErr });
  assert.equal(exitScoped, 0, scopedErr.text);
  const scopedParsed = JSON.parse(scopedOut.text);
  assert.equal(scopedParsed.exit_code, 0);
  assert.ok(!scopedParsed.warnings.some(w => w.includes('missing-title')));

  const directReport = lintRepoProject({ root: repo });
  assert.ok(directReport.warnings.some(w => w.includes('prompts/missing-title.prompt.md:1')));

  const overridePorts = portsFor(env, {
    gh: () => assert.fail('No auth in --local'),
    fetch: () => assert.fail('No network in --local'),
    lintSvgLayouts: () => ['Warning: custom caller override warning'],
  }).ports;
  const overrideCode = await runCheck({ cwd: repo, options: { '--lint': true, '--local': true, '--json': true } }, overridePorts);
  assert.equal(overrideCode, 0, overridePorts.stderr.text);
  assert.ok(JSON.parse(overridePorts.stdout.text).warnings.includes('Warning: custom caller override warning'));
});

test('3499 lintPromptStructure checks top-level title without nagging standalone prompts for ## Dependencies', () => {
  const missingTitle = 'Own `src/ship.mjs`. Compute shipping rates in cents.\n';
  const structWarnings = lintPromptStructure(missingTitle, {
    path: 'prompts/ship.prompt.md',
    hasOwnedCode: true,
  });
  assert.ok(structWarnings.some(w => w.includes('prompts/ship.prompt.md:1') && w.includes('[prompt-missing-title]')));
  assert.equal(structWarnings.some(w => w.includes('prompt-missing-dependencies')), false);

  assert.deepEqual(
    lintPromptStructure('# Greeting\n\nReturn a plain-English welcome greeting for the signed-in visitor.\n', {
      path: 'prompts/greeting.prompt.md',
      hasOwnedCode: true,
    }),
    [],
  );

  const manyHeadings = '## Runtime interface\n```json\n{}\n```\n## Other\nline\n'.repeat(2500);
  const tHead = performance.now();
  const strippedHeadings = stripPromptMetadata(manyHeadings);
  const msHead = performance.now() - tHead;
  assert.ok(!strippedHeadings.includes('Runtime interface'));
  assert.ok(msHead < 200, `expected linear heading scan on 15k lines, got ${msHead.toFixed(1)}ms`);
});

test('3499 pdd.json lint config supports disabling rules, promoting rules to error and invalid config reporting', async t => {
  const scratch = mkdtempSync(join(tmpdir(), 'pdd-lint-config-3499-'));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));

  const repo = join(scratch, 'repo');
  const home = join(scratch, 'home');
  const state = join(scratch, 'state');
  for (const dir of [home, state, join(repo, 'prompts'), join(repo, 'src'), join(repo, 'user_stories'), join(repo, 'tests')]) {
    mkdirSync(dir, { recursive: true });
  }

  writeFileSync(join(repo, 'prompts/calc.prompt.md'), 'Own `src/calc.mjs`. Compute tax in cents.\n\n## Dependencies\n- [Other](other.prompt.md)\n');
  writeFileSync(join(repo, 'prompts/other.prompt.md'), '# Other\n\n## Dependencies\n- [Calc](calc.prompt.md)\n');
  writeFileSync(join(repo, 'src/calc.mjs'), '// Generated from prompts/calc.prompt.md\nexport const calcTax = n => n;\n');
  writeFileSync(join(repo, 'user_stories/calc.md'), '# Tax\n\nAs a cashier, I want tax shown, so that totals match.\n\n## Acceptance criteria\n\n1. Tax for 100 is 100.\n');
  writeFileSync(
    join(repo, 'tests/calc.json'),
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/calc.md',
      criteria: [{ id: 'AC1', text: 'Tax for 100 is 100.' }],
      initial_world: {},
      steps: [{
        step_id: 's1',
        entry_path: 'prompts/calc.prompt.md',
        operation: 'calcTax',
        input: {},
        checks: [{ criterion_id: 'AC1', target: 'result', path: '', op: 'equals', value: 100 }],
      }],
    }, null, 2) + '\n',
  );
  execFileSync('git', ['init', '-q'], { cwd: repo });
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', 'commit', '-q', '-m', 'init'], { cwd: repo });

  const env = { HOME: home, PDD_STATE_DIR: state, PDD_RUNTIME_URL: 'invalid' };

  const baseProject = lintRepoProject({ root: repo });
  assert.equal(baseProject.ok, true);
  assert.equal(baseProject.configured, false);
  assert.ok(baseProject.warnings.some(w => w.includes('[prompt-missing-title]')));
  assert.ok(baseProject.warnings.some(w => w.includes('[prompt-dependency-cycle]')));

  writeFileSync(
    join(repo, 'pdd.json'),
    JSON.stringify({
      lint: {
        disable: ['prompt-dependency-cycle'],
        rules: {
          'prompt-missing-title': 'error',
        },
      },
    }, null, 2) + '\n',
  );
  execFileSync('git', ['add', 'pdd.json'], { cwd: repo });

  const configuredProject = lintRepoProject({ root: repo });
  assert.equal(configuredProject.ok, false);
  assert.equal(configuredProject.configured, true);
  assert.ok(!configuredProject.warnings.some(w => w.includes('[prompt-dependency-cycle]')));
  assert.ok(configuredProject.errors.some(e => e.startsWith('Error:') && e.includes('[prompt-missing-title]')));

  const errJsonOut = sink(), errJsonErr = sink();
  const exitErrJson = await runPdd(['lint', '--local', '--json'], { cwd: repo, env, stdout: errJsonOut, stderr: errJsonErr });
  assert.equal(exitErrJson, 1, errJsonErr.text);
  const parsedErr = JSON.parse(errJsonOut.text);
  assert.equal(parsedErr.ok, false);
  assert.equal(parsedErr.exit_code, 1);
  assert.ok(parsedErr.problems.some(p => p.includes('[prompt-missing-title]')));

  const errTxtOut = sink(), errTxtErr = sink();
  const exitErrTxt = await runPdd(['lint', '--local'], { cwd: repo, env, stdout: errTxtOut, stderr: errTxtErr });
  assert.equal(exitErrTxt, 1);
  assert.match(errTxtErr.text, /Error:.*\[prompt-missing-title\]/);

  const filesOut = sink(), filesErr = sink();
  const exitFiles = await runPdd(['test', '--files'], { cwd: repo, env, stdout: filesOut, stderr: filesErr });
  assert.equal(exitFiles, 0, filesErr.text);

  const invalidCfg = loadProjectLintConfig({
    lint: { rules: { 'prompt-missing-title': 'bogus' } },
  });
  assert.equal(invalidCfg.configured, true);
  assert.equal(invalidCfg.configErrors.length, 1);
  assert.equal(invalidCfg.configErrors[0].code, 'lint-config-invalid');
});

test('pdd test --bind-criteria binds matching Story acceptance criteria on disk while pdd lint stays 100% read-only', async t => {
  const scratch = mkdtempSync(join(tmpdir(), 'pdd-bind-criteria-'));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const repo = join(scratch, 'repo');
  const home = join(scratch, 'home');
  const state = join(scratch, 'state');
  for (const dir of [home, state, join(repo, 'prompts'), join(repo, 'user_stories'), join(repo, 'tests')]) {
    mkdirSync(dir, { recursive: true });
  }
  writeFileSync(join(repo, 'prompts/calc.prompt.md'), '# Calc\n\nAdd two integers.\n');
  writeFileSync(join(repo, 'user_stories/calc.md'), '# Calc\n\nAs a user, I want sums computed.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n');
  writeFileSync(
    join(repo, 'tests/calc.json'),
    JSON.stringify({
      schema_version: 'pdd.scenario.short.v1',
      story_path: 'user_stories/calc.md',
      entry_path: 'prompts/calc.prompt.md',
      steps: [{ op: 'add', input: { a: 2, b: 3 }, checks: [['1', 'result', '/sum', '=', 5]] }],
    }, null, 2) + '\n',
  );
  execFileSync('git', ['init', '-q'], { cwd: repo });
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', 'commit', '-q', '-m', 'init'], { cwd: repo });
  const env = { HOME: home, PDD_STATE_DIR: state, PDD_RUNTIME_URL: 'invalid' };

  assert.equal(await runPdd(['lint', '--codex'], { cwd: repo, env, stdout: sink(), stderr: sink() }), 2);
  assert.equal(await runPdd(['lint', '--emit-v1'], { cwd: repo, env, stdout: sink(), stderr: sink() }), 2);
  assert.equal(await runPdd(['lint', '--bind-criteria', 'calc'], { cwd: repo, env, stdout: sink(), stderr: sink() }), 2);

  const bindOut = sink(), bindErr = sink();
  const bindExit = await runPdd(['test', '--bind-criteria', 'calc', '--json'], { cwd: repo, env, stdout: bindOut, stderr: bindErr });
  assert.equal(bindExit, 0, bindErr.text);
  assert.equal(JSON.parse(bindOut.text).ok, true);
});

test('3574 + 3578 Round 2/3 regressions: Story-scoped sibling isolation and hosted repo-wide pdd lint errors', async t => {
  const scratch = mkdtempSync(join(tmpdir(), 'pdd-r2-p1a-'));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const repo = join(scratch, 'repo');
  const home = join(scratch, 'home');
  const state = join(scratch, 'state');
  for (const dir of [home, state, join(repo, 'prompts'), join(repo, 'user_stories'), join(repo, 'tests')]) {
    mkdirSync(dir, { recursive: true });
  }
  writeFileSync(join(repo, 'prompts/shared.prompt.md'), '# Shared pricing\n\nOwn `src/shared.mjs`. Compute totals in cents.\n\n## Dependencies\n\nNone.\n');
  writeFileSync(join(repo, 'user_stories/good.md'), '# Good story\n\nAs a shopper, I want my subtotal shown in cents, so that I know the price.\n\n## Acceptance criteria\n\n1. One item costs 100 cents.\n');
  writeFileSync(join(repo, 'tests/good.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/good.md',
    criteria: [{ id: 'AC1', text: 'One item costs 100 cents.' }],
    initial_world: {},
    steps: [{ step_id: 's1', entry_path: 'prompts/shared.prompt.md', operation: 'price', input: {}, checks: [{ criterion_id: 'AC1', target: 'result', path: '', op: 'equals', value: 100 }] }],
  }, null, 2) + '\n');
  writeFileSync(join(repo, 'user_stories/bad.md'), '# Bad story\n\nAs a shopper, I want a fence.\n\n## Acceptance criteria\n\n1. Check 1 returns 1.\n\n```json\n{"cut": true\n');
  writeFileSync(join(repo, 'tests/bad.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/bad.md',
    criteria: [{ id: 'AC1', text: 'Check 1 returns 1.' }],
    initial_world: {},
    steps: [{ step_id: 's1', entry_path: 'prompts/shared.prompt.md', operation: 'price', input: {}, checks: [{ criterion_id: 'AC1', target: 'result', path: '', op: 'equals', value: 1 }] }],
  }, null, 2) + '\n');
  execFileSync('git', ['init', '-q'], { cwd: repo });
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', 'commit', '-q', '-m', 'init'], { cwd: repo });

  const env = { HOME: home, PDD_STATE_DIR: state, PDD_RUNTIME_URL: 'invalid' };
  const goodOut = sink(), goodErr = sink();
  assert.equal(await runPdd(['lint', '--local', 'user_stories/good.md'], { cwd: repo, env, stdout: goodOut, stderr: goodErr }), 0, goodErr.text);

  const badOut = sink(), badErr = sink();
  assert.equal(await runPdd(['lint', '--local', 'user_stories/bad.md'], { cwd: repo, env, stdout: badOut, stderr: badErr }), 1);
  assert.match(badErr.text, /user_stories\/bad\.md.*\[truncated-markdown-fence\]/);

  const repoOut = sink(), repoErr = sink();
  assert.equal(await runPdd(['lint', '--local'], { cwd: repo, env, stdout: repoOut, stderr: repoErr }), 1);
  assert.match(repoErr.text, /user_stories\/bad\.md.*\[truncated-markdown-fence\]/);

  const h = harbor(t, hRepo => {
    writeFileSync(
      join(hRepo, 'prompts/adapter.prompt.md'),
      '---\nkind: native-only\nreason: Live persistence adapter.\n---\n\n# Harbor adapter\n\n```json\n{"cut": true\n',
    );
  });
  const fake = await fakeRuntime(t, entry => fake.normal(entry));
  const fakeBin = join(h.sandbox, 'bin');
  mkdirSync(fakeBin, { recursive: true });
  writeFileSync(join(fakeBin, 'gh'), `#!/bin/sh\nif [ "$1" = "auth" ]; then echo "${TOKEN}"; else echo "octo 4242"; fi\n`, { mode: 0o755 });
  const hostedEnv = { ...process.env, HOME: h.home, PDD_STATE_DIR: h.state, PDD_RUNTIME_URL: fake.origin, PATH: `${fakeBin}:${process.env.PATH ?? ''}` };
  const hostedOut = sink(), hostedErr = sink();
  const hostedCode = await runPdd(['lint', '--remote', '--json'], { cwd: h.repo, env: hostedEnv, stdout: hostedOut, stderr: hostedErr });
  assert.equal(hostedCode, 1);
  assert.ok(JSON.parse(hostedOut.text).problems.some(p => p.includes('prompts/adapter.prompt.md') && p.includes('[truncated-markdown-fence]')));
});
