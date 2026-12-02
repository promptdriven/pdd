import '../../helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { runPdd } from '../../../src/pdd-cli.mjs';
import { resolveAiProvider } from '../../../src/shared/provider-resolve.mjs';
import {
  MAX_HIGH_FINDINGS,
  buildVerifierPrompt,
  rankAndCapFindings,
  resolveAiLintCacheDir,
  runAdaptiveAiLint,
  shouldRunSecondEyesVerifier,
  verifyCandidateFindings,
  verifyQuoteOnDisk,
} from '../../../src/cli/ai-lint-engine.mjs';

const REPO_ROOT = resolve(import.meta.dirname, '../../..');
const PDD_BIN = join(REPO_ROOT, 'bin', 'pdd.mjs');

function makeSandbox(t, prefix) {
  const scratch = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const repo = join(scratch, 'repo');
  const home = join(scratch, 'home');
  const state = join(scratch, 'state');
  mkdirSync(repo, { recursive: true });
  mkdirSync(home, { recursive: true });
  mkdirSync(state, { recursive: true });
  const env = { ...process.env, HOME: home, PDD_STATE_DIR: state, PDD_RUNTIME_URL: 'invalid' };
  return { scratch, repo, home, state, env };
}

function writeFiles(root, map) {
  for (const [rel, body] of Object.entries(map)) {
    const abs = join(root, rel);
    mkdirSync(dirname(abs), { recursive: true });
    if (Buffer.isBuffer(body)) writeFileSync(abs, body);
    else writeFileSync(abs, typeof body === 'string' ? body : `${JSON.stringify(body, null, 2)}\n`);
  }
}

function gitInitCommit(repo, branch = 'main', { commit = true } = {}) {
  execFileSync('git', ['init', '-q', '-b', branch], { cwd: repo });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd: repo });
  execFileSync('git', ['config', 'user.email', 'test@example.com'], { cwd: repo });
  if (commit) {
    execFileSync('git', ['add', '-A'], { cwd: repo });
    execFileSync('git', ['commit', '-q', '-m', 'init'], { cwd: repo });
  }
}

function runCli(repo, env, args) {
  return spawnSync(process.execPath, [PDD_BIN, ...args], {
    cwd: repo,
    env,
    encoding: 'utf8',
    timeout: 15_000,
  });
}

function sink() {
  let text = '';
  return { write(s) { text += String(s); return true; }, get text() { return text; } };
}

test('Matrix 1: polyglot JS/TS, Python (.venv + pyproject.toml), Rust (#[ignore]), Go (t.Skip), Ruby RSpec, C/Assembly/Haskell/SQL', t => {
  const { repo, env } = makeSandbox(t, 'pdd-matrix-polyglot-');
  writeFiles(repo, {
    // JS/TS prompt with freeform prose ("None (pure)") and standalone structure (no ## Dependencies)
    'prompts/pricing.prompt.md': [
      '# Pricing',
      '',
      '| Operation | Input | Output | Calls |',
      '|---|---|---|---|',
      '| `quote` | `items` | `cents` | None (pure) |',
    ].join('\n') + '\n',
    'prompts/calc.prompt.md': '# Calc\n\nCompute arithmetic.\n',
    'prompts/engine.prompt.md': '# Engine\n\nRun Rust engine.\n',
    'prompts/kernel.prompt.md': '# Kernel\n\nLow-level C kernel.\n',
    'prompts/boot.prompt.md': '# Boot\n\nAssembly boot stub.\n',
    'prompts/query.prompt.md': '# Query\n\nSQL and Haskell query.\n',
    'src/pricing.ts': '// Prompt: prompts/pricing.prompt.md\nexport const quote = (n: number) => n * 100;\n',
    'app/calc.py': '# Prompt: prompts/calc.prompt.md\ndef add(a, b):\n    return a + b\n',
    'src/lib.rs': '// Prompt: prompts/engine.prompt.md\npub fn run() -> i32 { 1 }\n',
    'pkg/calc.go': '// Prompt: prompts/calc.prompt.md\npackage calc\nfunc Add(a, b int) int { return a + b }\n',
    'src/kernel.c': '/* Prompt: prompts/kernel.prompt.md */\nint main(void) { return 0; }\n',
    'arch/boot.asm': '; Prompt: prompts/boot.prompt.md\nsection .text\n',
    'arch/boot.s': '; Prompt: prompts/boot.prompt.md\n.globl _start\n',
    'src/Main.hs': '-- Prompt: prompts/query.prompt.md\nmain = putStrLn "ok"\n',
    'db/query.sql': '-- Prompt: prompts/query.prompt.md\nSELECT 1;\n',
    'pyproject.toml': '[project]\nname = "demo"\nversion = "0.1.0"\n',
    'test/model.test.js': 'const fit = (x, y) => x + y;\nconst m = fit(1, 2);\n',
    'tests/test_app.py': 'def test_add():\n    assert 1 + 1 == 2\n',
    'tests/integration_test.rs': '#[test]\n#[ignore]\nfn slow_case() { assert_eq!(1, 1); }\n',
    'pkg/calc_test.go': 'package calc\nimport "testing"\nfunc TestSkip(t *testing.T) { t.Skip("pending") }\n',
    'spec/calc_spec.rb': "RSpec.describe 'calc' do\n  it 'adds' do\n    expect(1 + 1).to eq(2)\n  end\nend\n",
  });
  gitInitCommit(repo);

  // Unignored local .venv + pyproject.toml edit -> everyday `pdd lint --diff` MUST PASS with 0 errors!
  writeFiles(repo, {
    '.venv/bin/python': '#!/bin/sh\nexit 0\n',
    '.venv/bin/pytest': '#!/bin/sh\nexit 0\n',
    'pyproject.toml': '[project]\nname = "demo"\nversion = "0.2.0"\n',
  });
  const cleanFull = runCli(repo, env, ['lint', '--json']);
  assert.equal(cleanFull.status, 0, cleanFull.stderr);
  assert.equal(JSON.parse(cleanFull.stdout).ok, true);
  assert.deepEqual(JSON.parse(cleanFull.stdout).problems, []);

  const cleanDiff = runCli(repo, env, ['lint', '--diff', 'main', '--json']);
  assert.equal(cleanDiff.status, 0, cleanDiff.stderr);
  assert.equal(JSON.parse(cleanDiff.stdout).ok, true);

  // Fault controls: JS statement-start fit('x'), Python @pytest.mark.only, Ruby focus: true / fit 'x' -> diff-focus-only
  writeFiles(repo, {
    'test/model.test.js': "fit('focused test', () => {});\n",
    'tests/test_app.py': '@pytest.mark.only\ndef test_focused():\n    assert True\n',
    'spec/calc_spec.rb': "RSpec.describe 'calc' do\n  it 'focused', focus: true do\n  end\n  fit 'focused2' do\n  end\nend\n",
  });
  const focusDiff = runCli(repo, env, ['lint', '--diff', 'main', '--json']);
  assert.equal(focusDiff.status, 1);
  const focusCodes = JSON.parse(focusDiff.stdout).findings.filter(f => f.code === 'diff-focus-only').map(f => f.path);
  assert.ok(focusCodes.includes('test/model.test.js'), JSON.stringify(focusCodes));
  assert.ok(focusCodes.includes('tests/test_app.py'), JSON.stringify(focusCodes));
  assert.ok(focusCodes.includes('spec/calc_spec.rb'), JSON.stringify(focusCodes));

  // Fault control: broken polyglot prompt headers in .asm & .sql caught by git grep -I polyglot discovery!
  writeFiles(repo, {
    'arch/boot.asm': '; Prompt: prompts/deleted-boot.prompt.md\nsection .text\n',
    'db/query.sql': '-- Prompt: prompts/deleted-query.prompt.md\nSELECT 1;\n',
  });
  const headerRes = runCli(repo, env, ['lint', '--json']);
  assert.equal(headerRes.status, 1);
  const brokenHeaders = JSON.parse(headerRes.stdout).findings.filter(f => f.code === 'broken-prompt-header').map(f => f.path);
  assert.ok(brokenHeaders.includes('arch/boot.asm'), JSON.stringify(brokenHeaders));
  assert.ok(brokenHeaders.includes('db/query.sql'), JSON.stringify(brokenHeaders));
});

test('Matrix 2: monorepo nested prompts, multi-view .ui.svg (no app-map.json), Inkscape DOCTYPE, base64 data URI, unsafe SVG & hairline viewBox', t => {
  const { repo, env } = makeSandbox(t, 'pdd-matrix-mono-svg-');
  const validSvg = [
    '<!DOCTYPE svg PUBLIC "-//W3C//DTD SVG 1.1//EN" "http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd">',
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 600">',
    '  <image href="data:image/png;base64,iVBORw0KGgo=" width="24" height="24"/>',
    '  <rect width="800" height="600" fill="#fff"/>',
    '</svg>',
  ].join('\n') + '\n';
  writeFiles(repo, {
    'packages/api/prompts/orders.prompt.md': '# Orders API\n\nOwn `packages/api/src/orders.ts`.\n',
    'packages/api/src/orders.ts': '// Prompt: packages/api/prompts/orders.prompt.md\nexport const listOrders = () => [];\n',
    'apps/web/prompts/home.prompt.md': '# Home Screen\n\n![Home desktop](../views/home.ui.svg)\n![Home mobile](../views/home-mobile.ui.svg)\n',
    'apps/web/views/home.ui.svg': validSvg,
    'apps/web/views/home-mobile.ui.svg': validSvg,
  });
  gitInitCommit(repo);

  const okRes = runCli(repo, env, ['lint', '--json']);
  assert.equal(okRes.status, 0, okRes.stderr);
  const okDoc = JSON.parse(okRes.stdout);
  assert.equal(okDoc.ok, true);
  assert.equal(okDoc.counts.prompts, 2);
  assert.equal(okDoc.counts.drawings, 2);

  // --ai-emit-pack discovers nested monorepo owned code & drawings
  const packRes = runCli(repo, env, ['lint', '--ai', '--ai-emit-pack', 'packages/api/prompts/orders.prompt.md']);
  assert.equal(packRes.status, 0, packRes.stderr);
  const pack = JSON.parse(packRes.stdout);
  assert.ok(pack.manifest.owned_code.includes('packages/api/src/orders.ts'), JSON.stringify(pack.manifest));

  // Hairline viewBox -> warning (exit 0)
  writeFiles(repo, {
    'apps/web/views/home-mobile.ui.svg': '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 0.0001 0.0001"><rect width="1" height="1"/></svg>\n',
  });
  const warnRes = runCli(repo, env, ['lint', '--json']);
  assert.equal(warnRes.status, 0, warnRes.stderr);
  assert.ok(JSON.parse(warnRes.stdout).findings.some(f => f.code === 'svg-invalid-viewbox' && f.severity === 'warn'));

  // Unsafe SVG (<script>, <!ENTITY>, data:image/svg+xml) -> error (exit 1)
  for (const badSvg of [
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100"><script>alert(1)</script></svg>\n',
    '<!DOCTYPE svg [<!ENTITY x "y">]><svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100"><text>&x;</text></svg>\n',
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100"><image href="data:image/svg+xml;base64,PHN2Zz4="/></svg>\n',
  ]) {
    writeFiles(repo, { 'apps/web/views/home.ui.svg': badSvg });
    const badRes = runCli(repo, env, ['lint', '--json']);
    assert.equal(badRes.status, 1, `expected exit 1 for unsafe SVG: ${badSvg}`);
    assert.ok(JSON.parse(badRes.stdout).findings.some(f => f.code === 'svg-unsafe-content' && f.severity === 'error'));
  }
});

test('Matrix 3: Unicode, spaces (<...>), CRLF, UTF-16 file-not-utf8, GitHub links, .rst underlines, prompt conflict markers, NOTES.md vs paired Story, EOF table', t => {
  const { repo, env } = makeSandbox(t, 'pdd-matrix-unicode-');
  writeFiles(repo, {
    'prompts/café.prompt.md': '# Café\r\n\r\nSee [Guide](<my guide.prompt.md>) and [PR](../../pull/12) and [Issue](../../issues/5).\r\n\r\n```diff\r\n<<<<<<< HEAD\r\na\r\n=======\r\nb\r\n>>>>>>> main\r\n```\r\n',
    'prompts/my guide.prompt.md': '# My Guide\r\n\r\nPlain rules.\r\n',
    'docs/guide.rst': 'Installation Guide\n==================\n\nRun pdd lint.\n',
    'user_stories/NOTES.md': '# Reviewer Notes\n\nBackground context only.\n',
  });
  gitInitCommit(repo);

  // Clean unicode + spaces + CRLF + GitHub shorthand + fenced diff + .rst + unpaired NOTES.md -> exit 0 (1 warning for NOTES.md)
  const baseRes = runCli(repo, env, ['lint', '--json']);
  assert.equal(baseRes.status, 0, baseRes.stderr);
  const baseDoc = JSON.parse(baseRes.stdout);
  assert.equal(baseDoc.ok, true);
  assert.deepEqual(baseDoc.problems, []);
  assert.ok(baseDoc.findings.some(f => f.path === 'user_stories/NOTES.md' && f.code === 'story-no-criteria' && f.severity === 'warn'));

  // Edit café.prompt.md + docs/guide.rst -> --diff passes cleanly (git -z preserves café!)
  writeFiles(repo, {
    'prompts/café.prompt.md': '# Café\r\n\r\nUpdated café prose with [Guide](<my guide.prompt.md>).\r\n',
    'docs/guide.rst': 'Installation Guide\n==================\n\nUpdated guide.\n',
  });
  const diffUnicode = runCli(repo, env, ['lint', '--diff', 'main', '--json']);
  assert.equal(diffUnicode.status, 0, diffUnicode.stderr);
  assert.equal(JSON.parse(diffUnicode.stdout).ok, true);

  // Mid-file unclosed table row stays quiet; EOF unclosed table row warns (exit 0)
  writeFiles(repo, {
    'prompts/my guide.prompt.md': '# My Guide\n\n| A | B |\n|---|---|\n| 1 | cut\n',
  });
  const eofTable = runCli(repo, env, ['lint', '--json']);
  assert.equal(eofTable.status, 0, eofTable.stderr);
  assert.ok(JSON.parse(eofTable.stdout).findings.some(f => f.code === 'truncated-markdown-table' && f.severity === 'warn'));
  writeFiles(repo, { 'prompts/my guide.prompt.md': '# My Guide\n\nClean.\n' });

  // Full conflict marker block in .prompt.md fails plain `pdd lint` (conflict-marker)
  writeFiles(repo, {
    'prompts/café.prompt.md': '# Café\n\n<<<<<<< HEAD\nRule A\n=======\nRule B\n>>>>>>> main\n',
  });
  const conflictRes = runCli(repo, env, ['lint', '--json']);
  assert.equal(conflictRes.status, 1);
  assert.ok(JSON.parse(conflictRes.stdout).findings.some(f => f.code === 'conflict-marker' && f.path === 'prompts/café.prompt.md'));
  writeFiles(repo, { 'prompts/café.prompt.md': '# Café\n\nClean.\n' });

  // UTF-16LE prompt fails with file-not-utf8 error (exit 1)
  const utf16Buf = Buffer.concat([Buffer.from([0xff, 0xfe]), Buffer.from('# UTF16 prompt\n', 'utf16le')]);
  writeFiles(repo, { 'prompts/utf16.prompt.md': utf16Buf });
  const utf16Res = runCli(repo, env, ['lint', '--json']);
  assert.equal(utf16Res.status, 1);
  assert.ok(JSON.parse(utf16Res.stdout).findings.some(f => f.code === 'file-not-utf8' && f.path === 'prompts/utf16.prompt.md'));
});

test('Matrix 4: --diff base resolution across 0-commit repo, 1-commit custom branch trunk, detached HEAD, and exit 2 on invalid explicit ref', t => {
  // 1. 0-commit repo
  const s0 = makeSandbox(t, 'pdd-diff-0commit-');
  writeFiles(s0.repo, { 'prompts/a.prompt.md': '# A\n\nRule A.\n' });
  gitInitCommit(s0.repo, 'main', { commit: false });
  const r0 = runCli(s0.repo, s0.env, ['lint', '--diff', '--json']);
  assert.equal(r0.status, 0, r0.stderr);
  const d0 = JSON.parse(r0.stdout);
  assert.equal(d0.ok, true);
  assert.ok(Array.isArray(d0.notes) && d0.notes.length >= 1, '0-commit repo should emit fallback note');

  // 2. 1-commit local repo on custom branch `trunk`
  const s1 = makeSandbox(t, 'pdd-diff-trunk-');
  writeFiles(s1.repo, { 'prompts/a.prompt.md': '# A\n\nRule A.\n' });
  gitInitCommit(s1.repo, 'trunk', { commit: true });
  writeFiles(s1.repo, { 'prompts/a.prompt.md': '# A\n\nRule A updated.\n' });
  const r1 = runCli(s1.repo, s1.env, ['lint', '--diff', '--json']);
  assert.equal(r1.status, 0, r1.stderr);
  assert.equal(JSON.parse(r1.stdout).ok, true);

  // 3. Detached HEAD
  execFileSync('git', ['checkout', '-q', '--detach', 'HEAD'], { cwd: s1.repo });
  const rDetached = runCli(s1.repo, s1.env, ['lint', '--diff', '--json']);
  assert.equal(rDetached.status, 0, rDetached.stderr);
  assert.equal(JSON.parse(rDetached.stdout).ok, true);

  // 4. Invalid explicit --diff nope -> exit 2!
  const rBad = runCli(s1.repo, s1.env, ['lint', '--diff', 'nope']);
  assert.equal(rBad.status, 2);
});

test('Matrix 5: zero-repo-writes & external cache precedence (PDD_CACHE_DIR > XDG_CACHE_HOME > PDD_STATE_DIR > ~/.cache/pdd/lint)', async t => {
  const { repo, scratch, home, env } = makeSandbox(t, 'pdd-matrix-cache-');
  writeFiles(repo, { 'prompts/a.prompt.md': '# A\n\nReturn ok.\n' });
  gitInitCommit(repo);

  assert.equal(resolveAiLintCacheDir({ PDD_CACHE_DIR: '/tmp/c1', XDG_CACHE_HOME: '/tmp/x', PDD_STATE_DIR: '/tmp/s', HOME: '/tmp/h' }), '/tmp/c1/lint');
  assert.equal(resolveAiLintCacheDir({ XDG_CACHE_HOME: '/tmp/x', PDD_STATE_DIR: '/tmp/s', HOME: '/tmp/h' }), '/tmp/x/pdd/lint');
  assert.equal(resolveAiLintCacheDir({ PDD_STATE_DIR: '/tmp/s', HOME: '/tmp/h' }), '/tmp/s/cache/lint');
  assert.equal(resolveAiLintCacheDir({ HOME: '/tmp/h' }), '/tmp/h/.cache/pdd/lint');

  const statusBefore = execFileSync('git', ['status', '--porcelain', '--ignored'], { cwd: repo, encoding: 'utf8' });
  assert.equal(runCli(repo, env, ['lint']).status, 0);
  const customCache = join(scratch, 'ext-cache');
  const aiOut = sink(), aiErr = sink();
  const aiCode = await runAdaptiveAiLint(
    { cwd: repo, provider: 'claude', json: true, env: { ...env, PDD_CACHE_DIR: customCache } },
    {
      stdout: aiOut,
      stderr: aiErr,
      runAgentProcess: async () => ({ code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: [] }) }), stderr: '' }),
    },
  );
  assert.equal(aiCode, 0, aiErr.text);
  assert.equal(existsSync(join(repo, '.pdd')), false, 'zero .pdd/ created inside repo');
  const statusAfter = execFileSync('git', ['status', '--porcelain', '--ignored'], { cwd: repo, encoding: 'utf8' });
  assert.equal(statusAfter, statusBefore, 'git status --porcelain --ignored must be byte-identical');
  const cacheKey = JSON.parse(aiOut.text).cache_key;
  assert.equal(existsSync(join(customCache, 'lint', `${cacheKey}.json`)), true);
  assert.equal(existsSync(join(home, '.cache', 'pdd', 'lint', `${cacheKey}.json`)), false);
});

test('Matrix 6: provider auto-detect, personal-vs-Cloud isolation, custom agents.json, API-key retention, zero-CLI advisory exit 0, and last stderr line', async t => {
  const { repo, scratch, home, state, env } = makeSandbox(t, 'pdd-matrix-provider-');
  writeFiles(repo, { 'prompts/a.prompt.md': '# A\n\nReturn ok.\n' });
  gitInitCommit(repo);

  const bins = new Set(['codex', 'claude', 'gemini']);
  const hasExecutable = cmd => bins.has(cmd);

  // 1. Host session env detection (CLAUDECODE -> claude personal)
  const hostClaude = resolveAiProvider({ env: { HOME: home, PDD_STATE_DIR: state, CLAUDECODE: '1' } }, { hasExecutable });
  assert.equal(hostClaude.ok, true);
  assert.equal(hostClaude.provider, 'claude');
  assert.equal(hostClaude.mode, 'personal');

  // 2. Enrolled PDD Cloud pool auto-detected when no host session & no explicit override
  writeFiles(state, { 'accounts-state.json': { enrolled: true, providers: ['codex'] } });
  const autoCloud = resolveAiProvider({ env: { HOME: home, PDD_STATE_DIR: state } }, { hasExecutable });
  assert.equal(autoCloud.ok, true);
  assert.equal(autoCloud.provider, 'codex');
  assert.equal(autoCloud.mode, 'cloud');
  assert.equal(autoCloud.label, 'pdd-codex');

  // 3. Explicit personal `--provider codex` with Cloud enrolled MUST stay personal (PDD_CLOUD_STEP_ISOLATED=1, zero Cloud lease!)
  let leasedCloud = false;
  let seenChildEnv = null;
  const personalOut = sink(), personalErr = sink();
  const personalCode = await runAdaptiveAiLint(
    {
      cwd: repo,
      provider: 'codex',
      json: true,
      env: {
        ...env,
        OPENAI_API_KEY: 'sk-personal-openai-secret',
        GH_TOKEN: 'ghs_should_strip',
        PDD_AI_LINT_NO_CACHE: '1',
      },
    },
    {
      stdout: personalOut,
      stderr: personalErr,
      hasExecutable,
      runManagedStep: async () => { leasedCloud = true; throw new Error('Cloud lease must not be called for personal codex'); },
      runAgentProcess: async (_cmd, args, opts) => {
        seenChildEnv = opts.env;
        const outIdx = args.indexOf('--output-last-message');
        if (outIdx >= 0) writeFileSync(args[outIdx + 1], JSON.stringify({ findings: [] }));
        return { code: 0, stdout: '', stderr: '' };
      },
    },
  );
  assert.equal(personalCode, 0, personalErr.text);
  assert.equal(leasedCloud, false, 'personal --provider codex must NEVER call PDD Cloud lease');
  assert.equal(seenChildEnv.PDD_CLOUD_STEP_ISOLATED, '1');
  assert.equal(seenChildEnv.OPENAI_API_KEY, 'sk-personal-openai-secret');
  assert.equal(seenChildEnv.GH_TOKEN, undefined);
  assert.equal(JSON.parse(personalOut.text).provider_mode, 'personal');

  // 4. Custom ~/.config/pdd/agents.json entry
  writeFiles(home, {
    '.config/pdd/agents.json': {
      agents: [
        { name: 'my-claude', kind: 'claude', command: 'claude', env: { CUSTOM_FLAG: 'yes' } },
      ],
    },
  });
  const customResolved = resolveAiProvider({ requested: 'my-claude', env: { HOME: home, PDD_STATE_DIR: state } }, { hasExecutable });
  assert.equal(customResolved.ok, true);
  assert.equal(customResolved.provider, 'claude');
  assert.equal(customResolved.label, 'my-claude');

  // 5. Zero AI CLIs installed -> friendly unavailable message + exit 0 when offline checks pass!
  const noCliOut = sink(), noCliErr = sink();
  const noCliCode = await runAdaptiveAiLint(
    { cwd: repo, env: { HOME: home, PDD_STATE_DIR: join(scratch, 'empty-state'), PATH: '' } },
    { stdout: noCliOut, stderr: noCliErr, hasExecutable: () => false },
  );
  assert.equal(noCliCode, 0, 'unavailable AI must exit 0 when offline checks pass');
  assert.match(noCliErr.text, /unavailable|no AI provider/i);
  assert.doesNotMatch(noCliErr.text, /ENOENT/);

  // 6. Failure reports LAST stderr line (not CLI version banner) and redacts personal API key
  const errBanner = sink();
  const failCode = await runAdaptiveAiLint(
    { cwd: repo, provider: 'claude', env: { ...env, ANTHROPIC_API_KEY: 'sk-ant-topsecret-12345', PDD_AI_LINT_NO_CACHE: '1' } },
    {
      stdout: sink(),
      stderr: errBanner,
      hasExecutable,
      runAgentProcess: async () => ({
        code: 1,
        stdout: '',
        stderr: 'Claude Code v1.2.3\nInitializing...\nError: authentication failed for sk-ant-topsecret-12345\n',
      }),
    },
  );
  assert.equal(failCode, 0);
  assert.match(errBanner.text, /authentication failed/);
  assert.doesNotMatch(errBanner.text, /Claude Code v1\.2\.3/);
  assert.doesNotMatch(errBanner.text, /sk-ant-topsecret-12345/);
});

test('Matrix 7: Step 4 quote checks (NFC, <8 guard, line prefix, ellipsis, abuse test_idea), Step 5 Adaptive Gate & slim Pass-2 prompt, Step 6 tiered cap', t => {
  const { repo } = makeSandbox(t, 'pdd-matrix-steps-');
  const caféLine = 'Café policy: return HTTP 400 when customer name is blank and log audit code E400.';
  writeFiles(repo, {
    'prompts/policy.prompt.md': `# Policy\n\n${caféLine}\nshort\n`,
  });

  // NFC vs NFD match
  const nfdQuote = caféLine.normalize('NFD');
  assert.equal(verifyQuoteOnDisk({ realRoot: repo, relPath: 'prompts/policy.prompt.md', quote: nfdQuote, hintLine: 3 }).verified, true);

  // < 8 char substring rejected inside longer line, exact full normalized line accepted
  assert.equal(verifyQuoteOnDisk({ realRoot: repo, relPath: 'prompts/policy.prompt.md', quote: 'HTTP', hintLine: 3 }).verified, false);
  assert.equal(verifyQuoteOnDisk({ realRoot: repo, relPath: 'prompts/policy.prompt.md', quote: 'short', hintLine: 4 }).verified, true);

  // Accidental `3: ` line-number prefix stripped cleanly
  assert.equal(verifyQuoteOnDisk({ realRoot: repo, relPath: 'prompts/policy.prompt.md', quote: `3: ${caféLine}`, hintLine: 3 }).verified, true);

  // Ellipsis `…` split (>= 12 chars per part) accepted; short ellipsis part rejected
  const ellipsisGood = 'Café policy: return HTTP 400 … log audit code E400.';
  assert.equal(verifyQuoteOnDisk({ realRoot: repo, relPath: 'prompts/policy.prompt.md', quote: ellipsisGood, hintLine: 3 }).verified, true);
  assert.equal(verifyQuoteOnDisk({ realRoot: repo, relPath: 'prompts/policy.prompt.md', quote: 'Café … E400.', hintLine: 3 }).verified, false);

  // Step 4 deterministic abuse test_idea enforcement
  const abuseCheck = verifyCandidateFindings({
    realRoot: repo,
    candidates: [
      { checklist: 'abuse', severity: 'high', file: 'prompts/policy.prompt.md', line: 3, quote: caféLine, message: 'Missing rate limit.', suggestion: 'Add limit.', test_idea: '' },
      { checklist: 'abuse', severity: 'high', file: 'prompts/policy.prompt.md', line: 3, quote: caféLine, message: 'Missing rate limit.', suggestion: 'Add limit.', test_idea: 'Send 100 rapid blank-name calls; expect HTTP 429.' },
    ],
  });
  assert.equal(abuseCheck.verified.length, 1);
  assert.equal(abuseCheck.dropped.length, 1);

  // Step 5 Adaptive Gate: single high non-design skips Pass 2; single medium/design runs Pass 2
  assert.equal(shouldRunSecondEyesVerifier([{ severity: 'high', checklist: 'contract' }]), false);
  assert.equal(shouldRunSecondEyesVerifier([{ severity: 'high', checklist: 'design' }]), true);
  assert.equal(shouldRunSecondEyesVerifier([{ severity: 'medium', checklist: 'contract' }]), true);
  assert.equal(shouldRunSecondEyesVerifier([{ severity: 'high', checklist: 'contract' }, { severity: 'high', checklist: 'abuse' }]), true);

  // Slim Pass-2 verifier prompt does NOT dump full target file bodies
  const slimPrompt = buildVerifierPrompt({
    candidates: [{ id: 'C1', checklist: 'contract', file: 'prompts/policy.prompt.md', line: 3, quote: caféLine, message: 'm' }],
    targets: [{ path: 'prompts/policy.prompt.md', kind: 'prompt', lines: 4, text: 'SECRET_BODY_DO_NOT_DUMP' }],
    manifest: {},
  });
  assert.equal(slimPrompt.includes('SECRET_BODY_DO_NOT_DUMP'), false, 'Pass 2 must not dump full target file bodies');

  // Step 6 severity-tiered cap: NEVER hide high findings (up to MAX_HIGH_FINDINGS=15), omit lower-priority findings past cap 7
  const tenHighTwoLow = [
    ...Array.from({ length: 10 }, (_, i) => ({ severity: 'high', checklist: 'contract', file: 'a', line: i + 1, quote: `q${i}`, message: `h${i}` })),
    { severity: 'low', checklist: 'contract', file: 'a', line: 20, quote: 'ql1', message: 'l1' },
    { severity: 'low', checklist: 'contract', file: 'a', line: 21, quote: 'ql2', message: 'l2' },
  ];
  const tiered = rankAndCapFindings(tenHighTwoLow, 7);
  assert.equal(MAX_HIGH_FINDINGS, 15);
  assert.equal(tiered.findings.length, 10, 'all 10 high findings must stay visible in text');
  assert.equal(tiered.all_findings.length, 12, 'JSON keeps all 12 findings');
  assert.equal(tiered.cap7_dropped, 2);
});

test('Matrix 8: harmless-edit metamorphic invariance & paired fault controls + --help --all compatibility', async t => {
  const { repo, env } = makeSandbox(t, 'pdd-matrix-meta-');
  writeFiles(repo, {
    'prompts/app.prompt.md': '# App\n\nReturn greeting.\n',
    'src/app.mjs': '// Prompt: prompts/app.prompt.md\nexport const greet = () => "hi";\n',
  });
  gitInitCommit(repo);

  const before = JSON.parse(runCli(repo, env, ['lint', '--json']).stdout);
  assert.equal(before.ok, true);

  // Harmless prose/comment edit leaves lint exit code & finding counts invariant
  writeFiles(repo, {
    'prompts/app.prompt.md': '# App\n\nReturn a friendly greeting.\n',
    'src/app.mjs': '// Prompt: prompts/app.prompt.md\n// Harmless comment.\nexport const greet = () => "hi";\n',
  });
  const afterHarmless = JSON.parse(runCli(repo, env, ['lint', '--json']).stdout);
  assert.equal(afterHarmless.ok, before.ok);
  assert.equal(afterHarmless.findings.length, before.findings.length);

  // Paired fault control: corrupt header -> deterministically flips ok: false (exit 1)
  writeFiles(repo, {
    'src/app.mjs': '// Prompt: prompts/nonexistent.prompt.md\nexport const greet = () => "hi";\n',
  });
  const afterFault = runCli(repo, env, ['lint', '--json']);
  assert.equal(afterFault.status, 1);
  assert.equal(JSON.parse(afterFault.stdout).ok, false);

  // Public `pdd lint --help` shows ONLY 2 forms and hides --remote; `pdd lint --help --all` reveals --remote
  const hOut = sink();
  assert.equal(await runPdd(['lint', '--help'], { stdout: hOut, stderr: sink() }), 0);
  assert.match(hOut.text, /pdd lint \[TARGET\.\.\.\]/);
  assert.match(hOut.text, /pdd lint --ai \[TARGET\.\.\.\]/);
  assert.match(hOut.text, /Recommended/i);
  assert.doesNotMatch(hOut.text, /--remote|--codex|--emit-v1|--bind-criteria/);

  const hAllOut = sink();
  assert.equal(await runPdd(['lint', '--help', '--all'], { stdout: hAllOut, stderr: sink() }), 0);
  assert.match(hAllOut.text, /pdd lint --remote/);
});
