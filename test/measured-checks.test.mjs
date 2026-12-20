import assert from 'node:assert/strict';
import test from 'node:test';
import { measuredChecks, stringifyExact } from '../runtime-jit/runtime-runner.mjs';

test('measured checks keep what the interpreter reported, and nothing it did not', () => {
  const rows = [{
    test: 'tests/checkout.json',
    state: 'passed',
    all_checks: [
      { step_id: 'one', criterion_id: 'c-1', criterion_text: 'Total', target: 'result', path: '/total',
        op: 'equals', expected: 9007199254740993n, actual: 9007199254740993n, passed: true, diagnosis: { why: 'x' } },
      { step_id: 'one', criterion_id: 'c-1', target: 'result', path: '/note', expected: null, actual: undefined, passed: true },
      { step_id: 'two', criterion_id: 'c-2', target: 'world', path: '/writes', json_path: '$.n', expected: 1, actual: null, passed: false },
    ],
  }, { state: 'unknown' }];
  const text = stringifyExact(measuredChecks(rows, { 'c-1': 'AC1' }));
  assert.equal(text, JSON.stringify([{ test: 'tests/checkout.json', all_checks: [
    { step_id: 'one', criterion_id: 'AC1', target: 'result', path: '/total', op: 'equals', expected: '@1', actual: '@1', passed: true },
    { step_id: 'one', criterion_id: 'AC1', target: 'result', path: '/note', expected: null, passed: true },
    { step_id: 'two', criterion_id: 'c-2', target: 'world', path: '/writes', json_path: '$.n', expected: 1, actual: null, passed: false },
  ] }]).replaceAll('"@1"', '9007199254740993'));
  assert.ok(!text.includes('\n'));
});

test('exact JSON writes BigInt digits and leaves look-alike strings alone', () => {
  assert.equal(stringifyExact({ a: 12345678901234567890n, b: 'bigint0', c: [1n] }), '{"a":12345678901234567890,"b":"bigint0","c":[1]}');
  assert.equal(stringifyExact({ s: '\u0000bigint0\u0000', n: 2n }), '{"s":"\\u0000bigint0\\u0000","n":2}');
});
