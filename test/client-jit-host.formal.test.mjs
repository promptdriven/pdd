// Seeded PRNG property checks against the real Client JIT host code (Tier 1, zero installs).
import assert from 'node:assert/strict';
import test from 'node:test';
import { blindInputs, createPddModuleHost, SIM_AST_ABI } from '../runtime-jit/module-host.mjs';

function mulberry32(seed) {
  return () => {
    seed = (seed + 0x6D2B79F5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const ALLOWED = ['project_id', 'compiler_id', 'toolchain_id', 'execution_abi', 'platform', 'sources', 'interfaces', 'declared_ports'];
const FORBIDDEN = ['vectors', 'expected', 'expected_error', 'expected_world', 'checks', 'scenario', 'grade', 'validation_diff', 'evidence'];

test('rule: the generator never receives validation data (300 seeded worlds)', () => {
  const random = mulberry32(20261207);
  const pick = list => list[Math.floor(random() * list.length)];
  for (let world = 0; world < 300; world++) {
    const inputs = { target: { path: 'p.prompt.md', operation: 'op', semantic_digest: 'a'.repeat(64) }, prompt: 'Prompt ' + world };
    for (const field of ALLOWED) if (random() < 0.5) inputs[field] = field === 'sources' ? [{ path: 'x.md', text: 't' }] : 'v' + world;
    const leak = random() < 0.5 ? pick(FORBIDDEN) : null;
    if (leak) inputs[leak] = random() < 0.5 ? [{ input: { value: world }, expected: world + 1 }] : world;
    if (leak) {
      assert.throws(() => blindInputs(inputs), /allowlisted/, 'world ' + world + ' leaked ' + leak);
    } else {
      const blind = blindInputs(inputs);
      assert.deepEqual(blind, inputs);
      assert(Object.keys(blind).every(key => !FORBIDDEN.includes(key)));
      assert(Object.isFrozen(blind));
    }
  }
});

test('rule: a local result is returned only after a confirmed host outcome (200 seeded worlds)', async () => {
  const host = createPddModuleHost();
  const random = mulberry32(7);
  const bytes = Buffer.from(JSON.stringify({
    schema_version: SIM_AST_ABI, vm_version: '1', classification: 'compilable',
    operations: { op: { mode: 'ast', entry_fn: 'op' } },
    python_source: 'def op(inp):\n    first = port("a.b", inp)\n    return {"first": first, "n": inp["n"]}\n',
  }));
  const replies = [
    ['confirmed', () => ({ status: 'returned', result: 'ok' })],
    ['domain', () => ({ status: 'domain-error', error: { code: 'no' } })],
    ['unknown', () => ({ status: 'unknown', error: { code: 'lost', reason: 'lost' } })],
    ['refused', () => ({ status: 'refused', error: { code: 'deny', reason: 'deny' } })],
    ['unavailable', () => ({ status: 'unavailable', error: { code: 'off', reason: 'off' } })],
    ['raw', () => 'ok'],
    ['no-result', () => ({ status: 'returned' })],
    ['no-code', () => ({ status: 'unknown', error: {} })],
    ['junk-status', () => ({ status: 'done', result: 1 })],
    ['throws', () => { throw new Error('boom'); }],
    ['rejects', () => Promise.reject(new Error('boom'))],
    ['hangs', () => new Promise(() => {})],
  ];
  // Hanging hosts cost a full deadline, so most of them are rerolled as confirmed replies.
  const worlds = Array.from({ length: 200 }, (_, n) => {
    let [kind, reply] = replies[Math.floor(random() * replies.length)];
    if (kind === 'hangs' && random() < 0.7) [kind, reply] = replies[0];
    return { n, kind, reply };
  });
  for (let index = 0; index < worlds.length; index += 10) {
    await Promise.all(worlds.slice(index, index + 10).map(async world => {
      const outcome = await host.execute({
        bytes, target: { path: 'p', operation: 'op', semantic_digest: 'a'.repeat(64) }, input: { n: world.n },
        capabilities: { invokeEffect: world.reply }, limits: { timeMs: world.kind === 'hangs' ? 300 : 5000 },
      });
      if (world.kind === 'confirmed') {
        assert.deepEqual(outcome, { status: 'returned', result: { first: 'ok', n: world.n } }, 'world ' + world.n);
      } else {
        assert.notEqual(outcome.status, 'returned', 'world ' + world.n + ' ' + world.kind);
        if (!['domain', 'refused', 'unavailable'].includes(world.kind)) assert.equal(outcome.status, 'unknown', 'world ' + world.n + ' ' + world.kind);
      }
    }));
  }
  assert(worlds.some(world => world.kind === 'hangs') && worlds.some(world => world.kind === 'confirmed'));
});
