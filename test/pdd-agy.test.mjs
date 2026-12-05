import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { PUBLIC_COMMAND_ROUTES } from '../src/command-catalog.mjs';
import { formatAgyNativeRequired } from '../src/shared/native-launcher.mjs';

const bin = fileURLToPath(new URL('../bin/', import.meta.url));
const surfaces = [
  ['pdd-agy.mjs', '--pdd-help'],
  ['pdd.mjs', 'agy', '--pdd-help'],
  ['pdd.mjs', 'accounts', 'add', '--provider', 'agy'],
  ['pdd.mjs', 'accounts', 'import', '--provider', 'agy'],
];

for (const entry of [
  { name: 'JS rollback', mode: 'yes', platform: 'linux', arch: 'x64',
    guidance: [/PDD_USE_JS.*forc.*JS/i, /unset PDD_USE_JS/, /set -e PDD_USE_JS/, /fish/i] },
  { name: 'missing package', mode: '0', platform: 'linux', arch: 'arm64',
    guidance: [/@promptdriven\/pdd-linux-arm64/, /npm install -g @promptdriven\/pdd@latest/] },
  { name: 'unsupported platform', mode: '0', platform: 'freebsd', arch: 'x64',
    guidance: [/unsupported platform/i, /freebsd.*x64/] },
]) {
  test(`agy launch and enrollment explain ${entry.name}`, t => {
    const missing = mkdtempSync(join(tmpdir(), 'pdd-agy-native-'));
    t.after(() => rmSync(missing, { recursive: true, force: true }));
    const platform = `Object.defineProperties(process, { platform: { value: "${entry.platform}" }, arch: { value: "${entry.arch}" } });`;
    for (const [file, ...args] of surfaces) {
      const result = spawnSync(process.execPath, ['--import', `data:text/javascript,${encodeURIComponent(platform)}`, join(bin, file), ...args], {
        env: {
          PATH: process.env.PATH, HOME: missing, PDD_STATE_DIR: join(missing, 'state'),
          PDD_USE_JS: entry.mode, PDD_NATIVE_BIN_DIR: missing,
          PDD_CLI_IGNORE_CHECKOUT: '1', PDD_NO_UPDATE_CHECK: '1',
        },
        encoding: 'utf8',
      });
      assert.equal(result.status, 1, result.stderr);
      assert.equal(result.stdout, '');
      for (const pattern of entry.guidance) assert.match(result.stderr, pattern);
    }
  });
}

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
