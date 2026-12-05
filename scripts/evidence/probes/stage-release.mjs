import { spawnSync } from 'node:child_process';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

// The release workflow uses this same probe at the 0.1.60 compatibility boundary.
export function installedUpdateCommand(pddBin, env = process.env) {
  const help = spawnSync(pddBin, ['update', '--help'], { env, stdio: 'ignore', timeout: 30_000 });
  return help.status === 0 ? 'update' : 'upgrade';
}

// Stage the same GitHub release list for the JS fetch and the Rust gh fallback.
export function stageRelease(baseEnv, { shimDir, targetVersion, command }) {
  mkdirSync(shimDir, { recursive: true });
  const releaseList = JSON.stringify([{
    tag_name: `alpha-v${targetVersion}`,
    draft: false,
    prerelease: false,
  }]);
  const preload = join(shimDir, 'update-preload.mjs');
  writeFileSync(preload, `
if (process.argv[2] === ${JSON.stringify(command)}) {
  const origFetch = globalThis.fetch;
  globalThis.fetch = async (url, init) => {
    if (String(url).includes('api.github.com/repos/promptdriven/pdd/releases')) {
      return new Response(${JSON.stringify(releaseList)}, { status: 200, headers: { 'content-type': 'application/json' } });
    }
    return origFetch(url, init);
  };
} else {
  // npm, gh, and the installed CLI's setup run with the original environment.
  for (const [key, value] of Object.entries(JSON.parse(process.env.PDD_EVIDENCE_UPDATE_ENV))) {
    if (value === null) delete process.env[key];
    else process.env[key] = value;
  }
  delete process.env.PDD_EVIDENCE_UPDATE_ENV;
}
`);

  // Rust does its own HTTPS request. Fail that request so it uses its gh API fallback.
  const ghShim = join(shimDir, 'gh');
  writeFileSync(ghShim, `#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
const args = process.argv.slice(2);
if (args[0] === 'api' && args[1] === 'repos/promptdriven/pdd/releases?per_page=10') {
  console.log(${JSON.stringify(releaseList)});
} else {
  process.exit(spawnSync('gh', args, { stdio: 'inherit' }).status ?? 1);
}
`, { mode: 0o755 });

  const proxy = 'http://127.0.0.1:1';
  const overrides = {
    PATH: `${shimDir}:${baseEnv.PATH}`,
    NODE_OPTIONS: [baseEnv.NODE_OPTIONS, `--import=${pathToFileURL(preload)}`].filter(Boolean).join(' '),
    HTTPS_PROXY: proxy,
    https_proxy: proxy,
    NO_PROXY: '',
    no_proxy: '',
  };
  const original = Object.fromEntries(Object.keys(overrides).map(key => [key, baseEnv[key] ?? null]));
  const env = { ...baseEnv, ...overrides, PDD_EVIDENCE_UPDATE_ENV: JSON.stringify(original) };
  delete env.PDD_NO_UPDATE_CHECK;
  return env;
}
