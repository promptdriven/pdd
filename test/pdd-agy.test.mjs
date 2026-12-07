import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { PUBLIC_COMMAND_ROUTES } from '../src/command-catalog.mjs';
import { formatAgyNativeRequired } from '../src/shared/native-launcher.mjs';

test('an agy diagnostic detects Volta from the installed package path', t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-agy-volta-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const packageRoot = join(dir, 'tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd');
  mkdirSync(packageRoot, { recursive: true });
  const message = formatAgyNativeRequired('pdd agy', { packageRoot, env: {}, platform: 'darwin', arch: 'arm64' });
  assert.match(message, /@promptdriven\/pdd-darwin-arm64/);
  assert.match(message, /volta install @promptdriven\/pdd@latest/);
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
