import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { PUBLIC_COMMAND_ROUTES } from '../src/command-catalog.mjs';

const bin = fileURLToPath(new URL('../bin/pdd-agy.mjs', import.meta.url));

test('pdd-agy fallback requires the native binary', () => {
  const missing = mkdtempSync(join(tmpdir(), 'pdd-agy-native-'));
  try {
    for (const mode of ['0', '1']) {
      const result = spawnSync(process.execPath, [bin, '--pdd-help'], {
        env: { ...process.env, PDD_USE_JS: mode, PDD_NATIVE_BIN_DIR: missing, PDD_CLI_IGNORE_CHECKOUT: '1' },
        encoding: 'utf8',
      });
      assert.equal(result.status, 1);
      assert.match(result.stderr, /needs the native pdd binary/);
      assert.equal(result.stdout, '');
    }
  } finally {
    rmSync(missing, { recursive: true });
  }
});

test('account enrollment and import expose agy in the provider choices', () => {
  for (const id of ['accounts.add', 'accounts.import']) {
    const provider = PUBLIC_COMMAND_ROUTES.find(route => route.id === id)
      .options.find(option => option.name === '--provider');
    assert.ok(provider.choices.includes('agy'));
  }
});

test('agy enrollment leaves automatic lint provider selection on supported providers', async () => {
  const { isCloudPoolEnrolled, resolveAiProvider } = await import('../src/shared/provider-resolve.mjs');
  const ports = {
    isCloudAccountsActive: ({ provider }) => provider === 'agy',
    hasExecutable: command => command === 'agy' || command === 'claude',
  };
  assert.equal(isCloudPoolEnrolled('agy', {}, ports), true);
  assert.equal(resolveAiProvider({ env: {} }, ports).command, 'claude');
});
