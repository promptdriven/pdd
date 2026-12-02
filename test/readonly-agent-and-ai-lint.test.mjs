import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  CODEX_DISABLED_FEATURES,
  CODEX_TOOL_LOCKOUT_FEATURES,
  READONLY_PROVIDERS,
  buildReadonlyAgentArgs,
  extractJsonObject,
  lastCauseText,
  redactReadonlyOutput,
  runReadonlyAgent,
  scrubReadonlyEnv,
  validateJsonAgainstSchema,
} from '../src/shared/readonly-agent.mjs';

test('readonly-agent builds OS read-only sandbox flags for codex/claude/gemini (dropping standalone agy), zero hardcoded models, configurable Gemini sandbox (#13), and strict provider/model validation (#12)', async () => {
  assert.deepEqual(READONLY_PROVIDERS, ['codex', 'claude', 'gemini']);

  const codex = buildReadonlyAgentArgs({ provider: 'codex', outputFile: '/tmp/out.json' });
  assert.equal(codex.command, 'codex');
  assert.equal(codex.args[0], 'exec');
  assert.equal(codex.args[codex.args.indexOf('--sandbox') + 1], 'read-only');
  assert.ok(codex.args.includes('--ignore-rules'));
  for (const feat of CODEX_DISABLED_FEATURES) assert.ok(codex.args.includes(`features.${feat}=false`));
  assert.deepEqual(CODEX_TOOL_LOCKOUT_FEATURES, ['shell_tool', 'unified_exec', 'code_mode', 'code_mode_host']);
  for (const feat of CODEX_TOOL_LOCKOUT_FEATURES) assert.equal(codex.args.includes(`features.${feat}=false`), false, 'disableTools=false allows read-only sandbox file inspection');
  const codexLocked = buildReadonlyAgentArgs({ provider: 'codex', disableTools: true });
  for (const feat of CODEX_TOOL_LOCKOUT_FEATURES) assert.ok(codexLocked.args.includes(`features.${feat}=false`), 'disableTools=true locks out shell_tool, unified_exec, code_mode, and code_mode_host');
  assert.deepEqual(codex.args.slice(-2), ['--', '-']);
  assert.equal(codex.args.includes('--model'), false);

  const schema = { type: 'object', required: ['ok'], properties: { ok: { type: 'boolean' } } };
  const claude = buildReadonlyAgentArgs({ provider: 'claude', model: 'caller-chosen-model', jsonSchema: schema });
  assert.equal(claude.args[claude.args.indexOf('--permission-mode') + 1], 'plan');
  assert.equal(claude.args[claude.args.indexOf('--tools') + 1], 'Read,Glob,Grep');
  assert.equal(claude.args[claude.args.indexOf('--json-schema') + 1], JSON.stringify(schema));
  assert.equal(claude.args[claude.args.indexOf('--model') + 1], 'caller-chosen-model');

  const claudeNoTools = buildReadonlyAgentArgs({ provider: 'claude', disableTools: true });
  assert.equal(claudeNoTools.args[claudeNoTools.args.indexOf('--tools') + 1], '');

  const gemini = buildReadonlyAgentArgs({ provider: 'gemini', adminPolicy: '/tmp/policy.toml' });
  assert.ok(gemini.args.includes('--sandbox'));
  assert.equal(gemini.args[gemini.args.indexOf('--approval-mode') + 1], 'plan');
  assert.equal(gemini.args[gemini.args.indexOf('--admin-policy') + 1], '/tmp/policy.toml');
  const geminiNoSandbox = buildReadonlyAgentArgs({ provider: 'gemini', sandbox: false });
  assert.equal(geminiNoSandbox.args.includes('--sandbox'), false, 'Gemini --sandbox is configurable (#13)');

  assert.throws(() => buildReadonlyAgentArgs({ provider: 'agy' }), /Unsupported read-only agent provider/);
  assert.throws(() => buildReadonlyAgentArgs({ provider: 'unknown-cli' }), /Unsupported read-only agent provider/);
  assert.throws(() => buildReadonlyAgentArgs({ provider: 'codex', model: '--injected' }), /Invalid model name/);

  // #12: runReadonlyAgent returns structured error reply on invalid provider/model (never throws or leaks temp dirs)
  const badModelRes = await runReadonlyAgent({ provider: 'codex', model: '--bad' });
  assert.equal(badModelRes.ok, false);
  assert.match(badModelRes.error, /Invalid model name/);
  const badProvRes = await runReadonlyAgent({ provider: 'bogus' });
  assert.equal(badProvRes.ok, false);
  assert.match(badProvRes.error, /Unsupported read-only agent provider/);
});

test('readonly-agent scrubs env (#6/#13), preserves raw parsed JSON before redaction (#8), fixes JSON extraction (#11), validates pattern/const/maxLength/anyOf (#23), and cleans up process groups', async t => {
  const dirtyEnv = {
    PATH: process.env.PATH, HOME: '/tmp/safe-home', LANG: 'C.UTF-8',
    GH_TOKEN: 'ghs_secret_1', GITHUB_TOKEN: 'ghp_secret_2', GH_HOST: 'enterprise.internal',
    PDD_CLOUD_TOKEN: 'pddg_cloud_secret_123456', NPM_TOKEN: 'npm_secret_token',
    AWS_SECRET_ACCESS_KEY: 'aws_secret_val', AWS_ACCESS_KEY_ID: 'AKIA123',
    ANTHROPIC_AUTH_TOKEN: 'anth-secret', CODEX_API_KEY: 'codex-secret',
    NODE_AUTH_TOKEN: 'node-secret', HF_TOKEN: 'hf-secret', SSH_AUTH_SOCK: '/tmp/ssh.sock',
    DATABASE_PASSWORD: 'dbpw', SLACK_BOT_TOKEN: 'xoxb-1',
    GEMINI_API_KEY: 'gem-key-123', GOOGLE_API_KEY: 'goog-key-456',
    PDD_AUTOPILOT_CONTEXT: 'ctx-1', HERDR_SESSION: 'pdd', CLAUDECODE: '1',
    CODEX_THREAD_ID: 'thread-99', BASH_ENV: '/tmp/hook.sh',
    MY_TOKEN: 'fail', TOKENIZERS_PARALLELISM: 'false',
    CUSTOM_API_SECRET: 'my_custom_opaque_secret_xyz',
  };

  const codexEnv = scrubReadonlyEnv(dirtyEnv, { provider: 'codex' });
  assert.equal(codexEnv.GEMINI_API_KEY, undefined, 'GEMINI_API_KEY stripped for non-gemini');
  assert.equal(codexEnv.ANTHROPIC_AUTH_TOKEN, undefined);
  assert.equal(codexEnv.SSH_AUTH_SOCK, undefined);
  const geminiEnv = scrubReadonlyEnv(dirtyEnv, { provider: 'gemini' });
  assert.equal(geminiEnv.GEMINI_API_KEY, 'gem-key-123', 'GEMINI_API_KEY preserved for gemini (#13)');
  assert.equal(geminiEnv.GOOGLE_API_KEY, 'goog-key-456', 'GOOGLE_API_KEY preserved for gemini (#13)');
  assert.equal(geminiEnv.GH_TOKEN, undefined);

  // #11: extractJsonObject without accept does NOT clobber real top-level { result: {...}, ok: true }; WITH accept tries ALL candidates!
  const realOuter = extractJsonObject(JSON.stringify({ result: { nested: 1 }, status: 'ok' }));
  assert.deepEqual(realOuter, { result: { nested: 1 }, status: 'ok' });
  const multiCand = 'Example: ```json\n{"note":"ignore"}\n```\nActual: {"files":[{"path":"a.md"}]}';
  const picked = extractJsonObject(multiCand, { accept: doc => Array.isArray(doc?.files) });
  assert.deepEqual(picked, { files: [{ path: 'a.md' }] });

  // #23: Schema validation supports const, pattern, maxLength, anyOf
  const richSchema = {
    type: 'object',
    required: ['version', 'verdict', 'code', 'tag'],
    additionalProperties: false,
    properties: {
      version: { const: 1 },
      verdict: { enum: ['pass', 'fail'] },
      code: { type: 'string', pattern: '^[a-z-]+$', maxLength: 10 },
      tag: { anyOf: [{ type: 'string', minLength: 1 }, { type: 'null' }] },
    },
  };
  assert.equal(validateJsonAgainstSchema({ version: 1, verdict: 'fail', code: 'ok-rule', tag: null }, richSchema).ok, true);
  assert.equal(validateJsonAgainstSchema({ version: 2, verdict: 'fail', code: 'ok-rule', tag: null }, richSchema).ok, false);
  assert.equal(validateJsonAgainstSchema({ version: 1, verdict: 'fail', code: 'BAD_CASE', tag: null }, richSchema).ok, false);
  assert.equal(validateJsonAgainstSchema({ version: 1, verdict: 'fail', code: 'too-long-code', tag: null }, richSchema).ok, false);
  assert.equal(validateJsonAgainstSchema({ version: 1, verdict: 'fail', code: 'ok', tag: 42 }, richSchema).ok, false);

  // #8: Ambient MY_TOKEN=fail MUST NOT corrupt parsed verdict before schema validation; stdout/stderr ARE still redacted!
  const claudeRun = await runReadonlyAgent({
    provider: 'claude', prompt: 'check', env: dirtyEnv, jsonSchema: richSchema,
  }, {
    run: async (_cmd, _args, opts) => {
      assert.equal(opts.env.GH_TOKEN, undefined);
      assert.equal(opts.env.CLAUDECODE, undefined);
      return {
        code: 0,
        stdout: JSON.stringify({ result: JSON.stringify({ version: 1, verdict: 'fail', code: 'ok-rule', tag: 'x' }) }),
        stderr: 'Bearer topsecretbearer999 my_custom_opaque_secret_xyz',
      };
    },
  });
  assert.equal(claudeRun.ok, true, `MY_TOKEN=fail must not corrupt schema validation (#8): ${claudeRun.error}`);
  assert.equal(claudeRun.parsed.verdict, 'fail');
  assert.ok(!claudeRun.stderr.includes('topsecretbearer999'));
  assert.ok(!claudeRun.stderr.includes('my_custom_opaque_secret_xyz'));
  assert.ok(!redactReadonlyOutput('https://user:pw@example.test/?token=abc').includes('pw'));

  // Real subprocess timeout enforces process-group cleanup
  const scratch = mkdtempSync(join(tmpdir(), 'pdd-readonly-timeout-'));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const started = join(scratch, 'started'), escaped = join(scratch, 'escaped'), hangScript = join(scratch, 'hang.cjs');
  writeFileSync(
    hangScript,
    "const { spawn } = require('node:child_process');\nspawn(process.execPath, ['-e', 'const fs = require(\"node:fs\"); fs.writeFileSync(process.env.TEST_STARTED, \"1\"); setTimeout(() => fs.writeFileSync(process.env.TEST_ESCAPED, \"1\"), 1200);'], { stdio: 'ignore' });\nsetInterval(() => {}, 1000);\n",
  );
  const fakeCli = join(scratch, 'fake-cli.sh');
  writeFileSync(fakeCli, '#!/bin/sh\nexec "$TEST_NODE" "$TEST_HANG_SCRIPT"\n', { mode: 0o755 });
  const timedOut = await runReadonlyAgent({
    provider: 'claude',
    command: fakeCli,
    cwd: scratch,
    env: { PATH: process.env.PATH, HOME: scratch, TEST_NODE: process.execPath, TEST_HANG_SCRIPT: hangScript, TEST_STARTED: started, TEST_ESCAPED: escaped },
    timeoutMs: 350,
  });
  assert.equal(timedOut.ok, false);
  assert.match(timedOut.error, /timeout/i);
  await new Promise(r => setTimeout(r, 1400));
  assert.equal(existsSync(started), true);
  assert.equal(existsSync(escaped), false);
});

test('readonly-agent retains chosen personal tool API keys while scrubbing cross-provider & cloud secrets, stays Layer-0, and reports lastCauseText on failure', async () => {
  const root = new URL('..', import.meta.url);
  const readonlySrc = readFileSync(new URL('src/shared/readonly-agent.mjs', root), 'utf8');
  const stripComments = src => src.replace(/\/\*[\s\S]*?\*\//g, '').replace(/\/\/[^\n]*/g, '');
  assert.doesNotMatch(stripComments(readonlySrc), /runtime-seam|autopilot\/|core\/|accounts\/|workflow-/);

  const envWithKeys = {
    PATH: process.env.PATH,
    HOME: '/tmp/home',
    OPENAI_API_KEY: 'sk-openai-personal-secret',
    CODEX_API_KEY: 'codex-personal-secret',
    ANTHROPIC_API_KEY: 'sk-ant-personal-secret',
    ANTHROPIC_AUTH_TOKEN: 'anth-auth-secret',
    CLAUDE_CODE_OAUTH_TOKEN: 'claude-oauth-personal-secret',
    CLAUDE_CODE_USE_BEDROCK: '1',
    AWS_ACCESS_KEY_ID: 'AKIA123456',
    AWS_SECRET_ACCESS_KEY: 'aws-secret-123',
    GEMINI_API_KEY: 'gem-personal-secret',
    GOOGLE_API_KEY: 'goog-personal-secret',
    PDD_CODEX_GATEWAY_GRANT: 'pddg_gateway_grant_secret',
    CODEX_ACCESS_TOKEN: 'codex_access_secret',
    PDD_STATE_DIR: '/tmp/pdd-state',
    CODEX_HOME: '/tmp/pdd-state/codex-overlay',
    GH_TOKEN: 'ghs_must_scrub',
    NPM_TOKEN: 'npm_must_scrub',
  };

  // Personal mode retains ONLY the selected provider's auth keys and scrubs all others (including PDD-managed CODEX_HOME & gateway grants).
  const personalCodex = scrubReadonlyEnv(envWithKeys, { provider: 'codex', cloudMode: false });
  assert.equal(personalCodex.OPENAI_API_KEY, 'sk-openai-personal-secret');
  assert.equal(personalCodex.CODEX_API_KEY, 'codex-personal-secret');
  assert.equal(personalCodex.PDD_CODEX_GATEWAY_GRANT, undefined);
  assert.equal(personalCodex.CODEX_ACCESS_TOKEN, undefined);
  assert.equal(personalCodex.CODEX_HOME, undefined);
  assert.equal(personalCodex.ANTHROPIC_API_KEY, undefined);
  assert.equal(personalCodex.GEMINI_API_KEY, undefined);
  assert.equal(personalCodex.GH_TOKEN, undefined);

  const personalClaude = scrubReadonlyEnv(envWithKeys, { provider: 'claude', cloudMode: false });
  assert.equal(personalClaude.ANTHROPIC_API_KEY, 'sk-ant-personal-secret');
  assert.equal(personalClaude.ANTHROPIC_AUTH_TOKEN, 'anth-auth-secret');
  assert.equal(personalClaude.CLAUDE_CODE_OAUTH_TOKEN, 'claude-oauth-personal-secret');
  assert.equal(personalClaude.CLAUDE_CODE_USE_BEDROCK, '1');
  assert.equal(personalClaude.AWS_ACCESS_KEY_ID, 'AKIA123456');
  assert.equal(personalClaude.OPENAI_API_KEY, undefined);
  assert.equal(personalClaude.PDD_CODEX_GATEWAY_GRANT, undefined);
  assert.equal(personalClaude.GH_TOKEN, undefined);

  // Cloud mode strips ALL provider API keys so leased Cloud credentials are never overridden.
  const cloudCodex = scrubReadonlyEnv(envWithKeys, { provider: 'codex', cloudMode: true });
  assert.equal(cloudCodex.OPENAI_API_KEY, undefined);
  assert.equal(cloudCodex.CODEX_API_KEY, undefined);
  assert.equal(cloudCodex.ANTHROPIC_API_KEY, undefined);
  assert.equal(cloudCodex.GH_TOKEN, undefined);

  // lastCauseText reports the final actionable error line rather than CLI version banners.
  assert.equal(lastCauseText('OpenAI Codex v0.117.0\nConnecting...\nError: 401 invalid API key\n'), 'Error: 401 invalid API key');
  const failRun = await runReadonlyAgent({
    provider: 'codex',
    prompt: 'check',
    env: envWithKeys,
  }, {
    run: async () => ({ code: 1, stdout: '', stderr: 'OpenAI Codex v0.117.0\nError: quota exhausted sk-openai-personal-secret\n' }),
  });
  assert.equal(failRun.ok, false);
  assert.match(failRun.error, /quota exhausted/);
  assert.doesNotMatch(failRun.error, /OpenAI Codex v0\.117/);
  assert.doesNotMatch(failRun.error, /sk-openai-personal-secret/);
});
