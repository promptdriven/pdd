import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { runPdd } from '../src/pdd-cli.mjs';

const sink = () => { const chunks = []; return { write: chunk => { chunks.push(String(chunk)); return true; }, text: () => chunks.join('') }; };

// #3895: the graph is built only by the native (Rust) pdd. The frozen JS fallback refuses --graph
// instead of quietly running plain lint.
test('JS fallback refuses pdd lint --graph and points at the native pdd', async () => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-graph-js-'));
  const stdout = sink();
  const stderr = sink();
  const code = await runPdd(['lint', '--graph', '--no-git'], { cwd, env: { ...process.env }, stdout, stderr });
  assert.equal(code, 2);
  assert.equal(stdout.text(), '');
  assert.match(stderr.text(), /pdd lint --graph needs the native pdd\. Run it again without PDD_USE_JS=1\./);
});
