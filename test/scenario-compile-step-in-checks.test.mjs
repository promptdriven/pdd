import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { runLocalLint } from '../src/core/lint/run-local-lint.mjs';
import { compileScenario } from '../src/scenario-compile.mjs';

// #3748: "$step" resolves only in step input; inside a check it compiled to a {"$step_result"} literal that always failed.
const STORY = '# Trade\n\nAs a trader, I want to sell, so that I get cash.\n\n## Acceptance criteria\n\n1. Selling keeps the portfolio on a refused order.\n';
const sell = { id: 'sell', op: 'run', input: { quantity: 1 }, checks: { '1': [['result', '/ok', '=', true]] } };
const doc = (second, extra = {}) => ({ entry_path: 'prompts/app.prompt.md', ...extra, steps: [sell, { id: 'oversell', op: 'run', input: { state: { $step: 'sell#/state' } }, ...second }] });
const compile = d => compileScenario(d, { path: 'tests/app.json', storyPath: 'user_stories/app.md', storySource: STORY });

test('3748 a "$step" reference inside a check value is refused at compile time with the check section', () => {
  const cases = {
    'criterion-keyed tuple': { checks: { '1': [['result', '/state/portfolio', '=', { $step: 'sell#/state/portfolio' }]] } },
    'nested in the expected value': { checks: { '1': [['result', '/state', '=', { portfolio: { $step: ['sell', '/state/portfolio'] } }]] } },
    'array checks tuple': { checks: [['1', 'result', '/state/portfolio', '=', { $step: 'sell#/state/portfolio' }]] },
    'check object value': { checks: [{ criterion_id: '1', target: 'result', path: '/state/portfolio', op: 'equals', value: { $step: 'sell#/state/portfolio' } }] },
    'canonical $step_result': { checks: { '1': [['result', '/state/portfolio', '=', { $step_result: { step_id: 'sell', path: '/state/portfolio' } }]] } },
  };
  for (const [name, second] of Object.entries(cases)) {
    const { refusal } = compile(doc(second));
    assert.ok(refusal, `${name}: expected a refusal`);
    assert.equal(refusal.code, 'invalid-step-ref', name);
    assert.match(refusal.section, /steps\[1\]\.checks/, name);
    assert.match(refusal.message, /only in step "input"/, name);
  }
  const viaSeed = compile(doc({ checks: { '1': [['result', '/state', '=', { $use: 'prior' }]] } }, { seeds: { prior: { portfolio: { $step: 'sell#/state/portfolio' } } } }));
  assert.equal(viaSeed.refusal?.code, 'invalid-step-ref', 'a seed that holds "$step" is refused when a check uses it');
});

test('3748 "$step" in step input still compiles, and pdd lint fails on "$step" in a check before any AI call', t => {
  const ok = compile(doc({ checks: { '1': [['result', '/state/notice', '=', 'Insufficient shares.']] } }));
  assert.equal(ok.refusal, null);
  assert.deepEqual(ok.doc.steps[1].input.state, { $step_result: { step_id: 'sell', path: '/state' } });

  const root = mkdtempSync(join(tmpdir(), 'pdd-3748-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const files = {
    'prompts/app.prompt.md': '# App\n\nSell shares from `run()`.\n\n## Dependencies\n\nNone.\n',
    'user_stories/app.md': STORY,
    'tests/app.json': JSON.stringify(doc({ checks: { '1': [['result', '/state/portfolio', '=', { $step: 'sell#/state/portfolio' }]] } }), null, 2),
  };
  for (const [rel, content] of Object.entries(files)) { mkdirSync(join(root, rel, '..'), { recursive: true }); writeFileSync(join(root, rel), content); }
  execFileSync('git', ['init', '-q'], { cwd: root }); execFileSync('git', ['add', '-A'], { cwd: root });
  const out = { text: '', write(s) { this.text += s; } }, err = { text: '', write(s) { this.text += s; } };
  assert.equal(runLocalLint({ cwd: root, json: true }, { stdout: out, stderr: err }), 1, out.text + err.text);
  assert.ok(JSON.parse(out.text).problems.some(p => p.includes('tests/app.json') && p.includes('invalid-step-ref') && p.includes('only in step "input"')), out.text);
});
